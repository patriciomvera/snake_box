import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s23635 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1008908578629353530) (lf 155655) (lf 155655)) (node (lf 4362543157) (lf 8781343811501069385742) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 8781587036667273412678) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889525345)) (node (node (lf 1243022086335823890) (lf 1062947927477813256) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 17114325151) (lf 9445804900524521013262) (lf 17114325151) (lf 17114325151)) (lf 131407277777095) (lf 3424567)) (node (node (lf 52228882915343) (lf 135803645329450) (lf 52228882915343) (lf 52228882915343)) (node (lf 6376005711) (lf 1071960072789655584) (lf 6376005711) (lf 6376005711)) (lf 110621361574202983892762670) (lf 1008889888743620632)) (node (node (lf 8560118005452542083208) (lf 74769609523208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8120868889) (lf 8781695104366632828964) (lf 8120868889) (lf 8120868889)) (lf 1153058410315284712) (lf 1008889886931681304))) (node (node (node (lf 11074084997) (lf 9298276011418640646208) (lf 11074084997) (lf 11074084997)) (node (lf 16711622809) (lf 8117306060842591354894) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 8707863116264642429008) (lf 8657838173) (lf 8657838173)) (lf 3162371)) (node (node (lf 2214797321) (lf 999897533097164814) (lf 2214797321) (lf 2214797321)) (node (lf 125358554317000) (lf 936833390257455130) (lf 125358554317000) (lf 125358554317000)) (lf 66527500754985) (lf 3342667)) (node (node (lf 35736342732825) (lf 1062958375723958342) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040845519) (lf 1071977664975962144) (lf 16040845519) (lf 16040845519)) (lf 70926084186193) (lf 6641530511643681980440)) (node (node (lf 11142328850567594852390) (lf 8560027915313891016712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14967070931) (lf 1062958370958917674) (lf 14967070931) (lf 14967070931)) (lf 9372081034554964132026) (lf 9150341751067296202780))) (node (node (node (lf 7305658333200028598407) (lf 9150593983432754987092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8389107771) (lf 8191201123528620867598) (lf 8389107771) (lf 8389107771)) (node (lf 140752589652176) (lf 9445795936206219739228) (lf 140752589652176) (lf 140752589652176)) (lf 3326221)) (node (node (lf 8043618172539944263818) (lf 135800692178976) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14027399367) (lf 8191345245313766752282) (lf 14027399367) (lf 14027399367)) (lf 1049465172316979368) (lf 3211615)) (node (node (lf 810740302977712260) (lf 1071977669606621276) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430150867) (lf 1062939679261016100) (lf 14430150867) (lf 14430150867)) (lf 1859763) (lf 900815593186639896)) (node (node (lf 417811) (lf 8707709954294892953608) (lf 417811) (lf 417811)) (node (lf 121510733455517) (lf 1153049056546455594) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527037) (lf 1116978477548830748))) (node (node (node (lf 1216014783430770703) (lf 1144050653250650224) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9298023808194401697948) (lf 8781587005880947834894) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 134706081112293) (lf 3178785)) (node (node (lf 51131384602653) (lf 130849266098208) (lf 51131384602653) (lf 51131384602653)) (node (lf 1679499) (lf 1071946878649925664) (lf 1679499) (lf 1679499)) (lf 13429788193594314408036) (lf 3482023)) (node (node (lf 57728185999369) (lf 8190993954647226564616) (lf 57728185999369) (lf 57728185999369)) (node (lf 52232641470535) (lf 8117504231320823922724) (lf 52232641470535) (lf 52232641470535)) (lf 16443547861) (lf 1117002668952191000)) (node (node (lf 93696104730989123072213014) (lf 8707854069482969071624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 8781641074365243818044) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106302) (lf 1035920280788975656)))) (node (node (node (node (lf 1161964990027153414) (lf 1117002671636545600) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 4362543129) (lf 891790796242812942) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8781641079862801956934) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 2080579607) (lf 1112519958971924488) (lf 2080579607) (lf 2080579607)) (node (lf 12953575613) (lf 891797393312579610) (lf 12953575613) (lf 12953575613)) (lf 131407143297191) (lf 3408193)) (node (node (lf 105014032031887) (lf 936852088599216188) (lf 105014032031887) (lf 105014032031887)) (node (lf 7449731143) (lf 1044943972181000224) (lf 7449731143) (lf 7449731143)) (lf 1144045712696983726) (lf 1116976279800709144)) (node (node (lf 4093992997) (lf 990866690986475528) (lf 4093992997) (lf 4093992997)) (node (lf 1549304248956272664) (lf 9445804912619148918820) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1153058410315186360) (lf 1035911484695953432))) (node (node (node (lf 1006706695) (lf 1008923977697722454) (lf 1006706695) (lf 1006706695)) (node (lf 94905178124558541550665770) (lf 8781388847497343172622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8657838161) (lf 8781695128555888640080) (lf 8657838161) (lf 8657838161)) (lf 3383707)) (node (node (lf 3825410057) (lf 1062947927880466446) (lf 3825410057) (lf 3825410057)) (node (lf 125358554316932) (lf 8117414153830718210074) (lf 125358554316932) (lf 125358554316932)) (lf 66528037642281) (lf 3260753)) (node (node (lf 10625756967207516209176) (lf 1112510068198965328) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1712209) (lf 1071978764487606304) (lf 1712209) (lf 1712209)) (lf 13577380161132188991568) (lf 702645112269930520)) (node (node (lf 16040583343) (lf 846751500763217928) (lf 16040583343) (lf 16040583343)) (node (lf 16846119067) (lf 1044949469739221034) (lf 16846119067) (lf 16846119067)) (lf 68726792364093) (lf 9371756723147742019612))) (node (node (node (lf 145138219294726) (lf 9298194964217533874272) (lf 145138219294726) (lf 145138219294726)) (node (lf 8389140541) (lf 9445579720543152078862) (lf 8389140541) (lf 8389140541)) (node (lf 15772475619) (lf 9445804944504986124382) (lf 15772475619) (lf 15772475619)) (lf 3260687)) (node (node (lf 2214830107) (lf 108863664209952) (lf 2214830107) (lf 2214830107)) (node (lf 114912455614601) (lf 8707863086577828479002) (lf 114912455614601) (lf 114912455614601)) (lf 1925227) (lf 3514795)) (node (node (lf 1026919682161262724) (lf 1071978769118249054) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430134419) (lf 8117414159328276348964) (lf 14430134419) (lf 14430134419)) (lf 8121131061) (lf 8264979098121896673304)) (node (node (lf 1466515) (lf 8191246156226359771144) (lf 1466515) (lf 1466515)) (node (lf 139103322218701) (lf 8191246184813662093372) (lf 139103322218701) (lf 139103322218701)) (lf 9445872513900345131196) (lf 9371954882630858309662))) (node (node (node (lf 1171593) (lf 98415417753608) (lf 1171593) (lf 1171593)) (node (lf 4362592303) (lf 8707854072781503954958) (lf 4362592303) (lf 4362592303)) (lf 134705812644005) (lf 3375401)) (node (node (lf 6241624093) (lf 98417296883748) (lf 6241624093) (lf 6241624093)) (node (lf 1925339) (lf 114354578341920) (lf 1925339) (lf 1925339)) (lf 138554371817700) (lf 3408249)) (node (node (lf 128104447402149) (lf 9445372551661757775880) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108007568553951430) (lf 8781587017975575740452) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040503) (lf 8265096191712208519192)) (node (node (lf 1515671) (lf 8781650052977196253192) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 8781650081564498575420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2105473) (lf 9150593962542034059310)))) (node (node (node (node (lf 1335429) (lf 8412724209487914467392) (lf 1335429) (lf 1335429)) (node (lf 12953526453) (lf 1044913185855111182) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 8781695123058330501190) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002337)) (node (node (lf 14429659287) (lf 98415820406798) (lf 14429659287) (lf 14429659287)) (node (lf 17248559289) (lf 1062934181702795290) (lf 17248559289) (lf 17248559289)) (lf 9076870068535266164902) (lf 3211591)) (node (node (lf 855771350710796430) (lf 1112511166368432188) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7449731087) (lf 999913472794427424) (lf 7449731087) (lf 7449731087)) (lf 62129856946281) (lf 1008892087766876188)) (node (node (lf 7315365931) (lf 1071931485487104008) (lf 7315365931) (lf 7315365931)) (node (lf 6241869907) (lf 1044938474622779434) (lf 6241869907) (lf 6241869907)) (lf 16980599019) (lf 9298275989428408090648))) (node (node (node (lf 1543626759) (lf 125357748256868) (lf 1543626759) (lf 1543626759)) (node (lf 1126004373065261234) (lf 936826793187688462) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212113) (lf 9445804936808404729936) (lf 123710025212113) (lf 123710025212113)) (lf 3260681)) (node (node (lf 101165338640520) (lf 135800021057562) (lf 101165338640520) (lf 101165338640520)) (node (lf 12027736546106338197510) (lf 7674737332057157451802) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136904835916005) (lf 3227993)) (node (node (lf 15235063971) (lf 1112516665268830288) (lf 15235063971) (lf 15235063971)) (node (lf 1513271053890756686) (lf 1071986461069115424) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007251) (lf 8264852997332330070040)) (node (node (lf 1071961176664227982) (lf 999873890375516168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861204) (lf 999920069864292394) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180253) (lf 109961632677916))) (node (node (node (lf 13490135177) (lf 9298276029010826690656) (lf 13490135177) (lf 13490135177)) (node (lf 139101174472891) (lf 8560181040999756775438) (lf 139101174472891) (lf 139101174472891)) (lf 1876069) (lf 3227925)) (node (node (lf 6241361947) (lf 114357195898912) (lf 6241361947) (lf 6241361947)) (node (lf 15638012041) (lf 90162772344864) (lf 15638012041) (lf 15638012041)) (lf 15906726115) (lf 3195245)) (node (node (lf 15503532199) (lf 1112519965414375528) (lf 15503532199) (lf 15503532199)) (node (lf 7852499029) (lf 8781496945983028166692) (lf 7852499029) (lf 7852499029)) (lf 7852433461) (lf 8265006119719660945432)) (node (node (lf 93091568025198314593337380) (lf 8117504215927661133832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053717661) (lf 8117504244514963456060) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985951) (lf 109962437984296))) (node (node (node (lf 13959807112) (lf 891811141637423112) (lf 13959807112) (lf 13959807112)) (node (lf 12953575611) (lf 8707863079980758712334) (lf 12953575611) (lf 12953575611)) (lf 16443547813) (lf 3408175)) (node (node (lf 120958896808090) (lf 1112503468176310308) (lf 120958896808090) (lf 120958896808090)) (node (lf 1712333) (lf 129749620178976) (lf 1712333) (lf 1712333)) (lf 138554371768524) (lf 3219847)) (node (node (lf 11342749833) (lf 7305604282303086018568) (lf 11342749833) (lf 11342749833)) (node (lf 6510272597) (lf 8707854084876131860516) (lf 6510272597) (lf 6510272597)) (lf 2089207) (lf 9298113859841822457880)) (node (node (lf 1466519) (lf 9445795890026731372552) (lf 1466519) (lf 1466519)) (node (lf 140202833862875) (lf 9445777904215524180028) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808625) (lf 8265006135112823734324)))) (node (node (node (node (lf 1204363) (lf 9371954901322555981888) (lf 1204363) (lf 1204363)) (node (lf 12953526425) (lf 738668407033200654) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329681) (lf 8707854109065387671632) (lf 70925010329681) (lf 70925010329681)) (lf 1157564759124410560)) (node (node (lf 14429642887) (lf 891811142040076302) (lf 14429642887) (lf 14429642887)) (node (lf 15369674953) (lf 7674584209669826576410) (lf 15369674953) (lf 15369674953)) (lf 66527500755045) (lf 3342663)) (node (node (lf 999903581552427150) (lf 1153057306910392380) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 14027448463) (lf 1153035862406725664) (lf 14027448463) (lf 14027448463)) (lf 62129856913489) (lf 136352864755832)) (node (node (lf 892989) (lf 7305649318299359805448) (lf 892989) (lf 892989)) (node (lf 14967087323) (lf 936857579513495594) (lf 14967087323) (lf 14967087323)) (lf 17114816731) (lf 9297870667660967264284))) (node (node (node (lf 11208351879) (lf 136352864600176) (lf 11208351879) (lf 11208351879)) (node (lf 35738222026805) (lf 1071934784022069262) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709958095056) (lf 9445732885811436437596) (lf 123709958095056) (lf 123709958095056)) (lf 3195149)) (node (node (lf 10404368998033204142098) (lf 999897533902471194) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 963883583378350214) (lf 8191291202118238208026) (lf 963883583378350214) (lf 963883583378350214)) (lf 136904835899561) (lf 3244381)) (node (node (lf 6778331173) (lf 1112519963803762768) (lf 6778331173) (lf 6778331173)) (node (lf 15101206735) (lf 891802890870800420) (lf 15101206735) (lf 15101206735)) (lf 2056419) (lf 8264898033328603856920)) (node (node (lf 12886327464) (lf 1152996279987814408) (lf 12886327464) (lf 12886327464)) (node (lf 12839492374438441811996) (lf 1044957166320730154) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653533) (lf 9150593952646429409308))) (node (node (node (lf 2195484) (lf 9150621013826612281444) (lf 2195484) (lf 2195484)) (node (lf 139101174472861) (lf 8117504219226196017166) (lf 139101174472861) (lf 139101174472861)) (lf 15638241507) (lf 3195163)) (node (node (lf 4093911069) (lf 127550328561696) (lf 4093911069) (lf 4093911069)) (node (lf 1486246157188972610) (lf 990882084149297184) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1126030764565946594) (lf 3309935)) (node (node (lf 8486285992611741450374) (lf 6936615357632695353352) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134155184283858) (lf 8560181053094384680996) (lf 134155184283858) (lf 134155184283858)) (lf 16712114357) (lf 1008916277895102488)) (node (node (lf 1098981675520925874) (lf 8781587002582412951560) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9298167940976811278492) (lf 8781587031169715273788) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 140204578824415) (lf 9298167911833444024360))) (node (node (node (lf 10403111059) (lf 999897532694511624) (lf 10403111059) (lf 10403111059)) (node (lf 12819325087) (lf 8781695092272004923406) (lf 12819325087) (lf 12819325087)) (lf 61029942616135) (lf 3391797)) (node (node (lf 52229017165851) (lf 1112516662316040228) (lf 52229017165851) (lf 52229017165851)) (node (lf 1941709) (lf 936852081955274784) (lf 1941709) (lf 1941709)) (lf 110621361578709332567834702) (lf 702645114081869848)) (node (node (lf 128104447385737) (lf 8707556831907562078216) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510272537) (lf 8707863092075386617892) (lf 6510272537) (lf 6510272537)) (lf 8658034793) (lf 9298122867041077215256)) (node (node (lf 1368215) (lf 7674539167076483022862) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 8117504250012521594950) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041) (lf 1008905280094470196))))) (node (node (node (node (node (lf 548871) (lf 9371954898024021098554) (lf 548871) (lf 548871)) (node (lf 3825639465) (lf 738668406630514702) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 9445669823322025230406) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889525313)) (node (node (lf 1243039678521868306) (lf 1062924286836965384) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1581121) (lf 738675003700281370) (lf 1581121) (lf 1581121)) (lf 131407277777063) (lf 3391803)) (node (node (lf 52228882882575) (lf 129754385449002) (lf 52228882882575) (lf 52228882882575)) (node (lf 7449747535) (lf 1153024867290284064) (lf 7449747535) (lf 7449747535)) (lf 131407411994799) (lf 1008889885857701912)) (node (node (lf 3959808043) (lf 846751500763136008) (lf 3959808043) (lf 3959808043)) (node (lf 8120967193) (lf 9445777891021384646692) (lf 8120967193) (lf 8120967193)) (lf 9445854497302812360888) (lf 9150593950447406153752))) (node (node (node (lf 1122437) (lf 9372062987713613070400) (lf 1122437) (lf 1122437)) (node (lf 9150449853405299277976) (lf 8191093037137563779086) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321697) (lf 8781650092559614853200) (lf 6510321697) (lf 6510321697)) (lf 3195139)) (node (node (lf 270361) (lf 1112511163281424398) (lf 270361) (lf 270361)) (node (lf 116561924391044) (lf 990876586591207450) (lf 116561924391044) (lf 116561924391044)) (lf 66528037642341) (lf 3178833)) (node (node (lf 10625612834976808796184) (lf 1071965574978715718) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 14966972559) (lf 1153042459476590624) (lf 14966972559) (lf 14966972559)) (lf 70926084153425) (lf 6862891440528599253016)) (node (node (lf 11142328850567594819598) (lf 8707601867903835865096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16846151899) (lf 1153030364848504874) (lf 16846151899) (lf 16846151899)) (lf 2072701) (lf 6862999529118679597084))) (node (node (node (lf 1122313) (lf 9150593984532266614870) (lf 1122313) (lf 1122313)) (node (lf 4362575925) (lf 8560136005003482988558) (lf 4362575925) (lf 4362575925)) (node (lf 15504023779) (lf 8707908159957497610334) (lf 15504023779) (lf 15504023779)) (lf 3162383)) (node (node (lf 8043618171440365453450) (lf 3422896160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638012103) (lf 8560280126788628873242) (lf 15638012103) (lf 15638012103)) (lf 9150634525732254580904) (lf 3277151)) (node (node (lf 1026919682362613922) (lf 1044957171353976926) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14698586323) (lf 1071946878649974820) (lf 14698586323) (lf 14698586323)) (lf 1728691) (lf 8264925054926368129048)) (node (node (lf 1482931) (lf 9445579717244617195528) (lf 1482931) (lf 1482931)) (node (lf 123709890928845) (lf 1153051255569743914) (lf 123709890928845) (lf 123709890928845)) (lf 139104664395965) (lf 9372062967922403770396))) (node (node (node (lf 11745222791) (lf 1144052852273938544) (lf 11745222791) (lf 11745222791)) (node (lf 1135012671898730652) (lf 9445669792535699652622) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 15906709733) (lf 3211553)) (node (node (lf 499741) (lf 130853897093152) (lf 499741) (lf 499741)) (node (lf 1794255) (lf 1153011673150554144) (lf 1794255) (lf 1794255)) (lf 139104127639781) (lf 3539313)) (node (node (lf 10920940896786378440740) (lf 8559928836122088685576) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 122609976631495) (lf 8191291207615796346916) (lf 122609976631495) (lf 122609976631495)) (lf 16443547829) (lf 1135017067461705752)) (node (node (lf 1515699) (lf 8781641045777941495816) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 9445723861019995635772) (lf 69825364451359) (lf 69825364451359)) (lf 9445881521099733975230) (lf 9150620980841263448104)))) (node (node (node (node (lf 1106053) (lf 1144024269400817728) (lf 1106053) (lf 1106053)) (node (lf 8120705081) (lf 936826793187606542) (lf 8120705081) (lf 8120705081)) (node (lf 6510338141) (lf 9445723866517553774662) (lf 6510338141) (lf 6510338141)) (lf 70926084087873)) (node (node (lf 5838725143) (lf 1153019920025387016) (lf 5838725143) (lf 5838725143)) (node (lf 17248559295) (lf 936833390257373210) (lf 17248559295) (lf 17248559295)) (lf 9076870068535266394310) (lf 3473729)) (node (node (lf 122606218076303) (lf 936852084572684348) (lf 122606218076303) (lf 122606218076303)) (node (lf 5302181903) (lf 1062958370958917664) (lf 5302181903) (lf 5302181903)) (lf 1076488969238724782) (lf 109961632899100)) (node (node (lf 352293) (lf 999873890375434248) (lf 352293) (lf 352293)) (node (lf 1549304248956256280) (lf 891816085010481194) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8389615723) (lf 1116976278525575192))) (node (node (node (lf 1543577607) (lf 117661166862422) (lf 1543577607) (lf 1543577607)) (node (lf 105016045559963) (lf 9445471634152094990350) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510223393) (lf 9445777915210640457808) (lf 6510223393) (lf 6510223393)) (lf 3178761)) (node (node (lf 101165338640520) (lf 1112519959374577678) (lf 101165338640520) (lf 101165338640520)) (node (lf 1630279) (lf 8191201130125690634266) (lf 1630279) (lf 1630279)) (lf 13282196226605860044900) (lf 3293521)) (node (node (lf 1335331) (lf 999913478498795600) (lf 1335331) (lf 1335331)) (node (lf 1513271053890756686) (lf 1153043558988234784) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 111830139851395718072385586) (lf 9150287705672744402968)) (node (node (lf 16040452239) (lf 891787497708011528) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029675162) (lf 1062963868517138474) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224768237) (lf 7084387479601361141788))) (node (node (node (lf 1188972293469052934) (lf 1117015860944175200) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4094074909) (lf 7674737325460087685134) (lf 4094074909) (lf 4094074909)) (node (lf 15504007331) (lf 8781713156148537688168) (lf 15504007331) (lf 15504007331)) (lf 3326223)) (node (node (lf 2214830107) (lf 135802974158880) (lf 2214830107) (lf 2214830107)) (node (lf 128106595147913) (lf 8781650062872800903194) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939) (lf 3391845)) (node (node (lf 1026919682362613892) (lf 1112519964743286878) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 981902380739747986) (lf 8191201135623248773156) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389566549) (lf 9150422813661565763608)) (node (node (lf 1482805) (lf 8560181037701221892104) (lf 1482805) (lf 1482805)) (node (lf 123709890863261) (lf 8707755018878469062716) (lf 123709890863261) (lf 123709890863261)) (lf 9445872513900345000124) (lf 9150422822457658785832))) (node (node (node (lf 14026924169) (lf 135798813097992) (lf 14026924169) (lf 14026924169)) (node (lf 4362592287) (lf 8781641049076476379150) (lf 4362592287) (lf 4362592287)) (lf 15638241445) (lf 3408169)) (node (node (lf 121508719730843) (lf 891811143516471332) (lf 121508719730843) (lf 121508719730843)) (node (lf 1794187) (lf 120952453414944) (lf 1794187) (lf 1794187)) (lf 130307833233612) (lf 3424633)) (node (node (lf 11342766217) (lf 693629111553441800) (lf 11342766217) (lf 11342766217)) (node (lf 1108007568553951382) (lf 9445669804630327558180) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974951) (lf 8486457120597125791768)) (node (node (lf 2023609) (lf 8707908112678497615880) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 9445732868219250393148) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841401) (lf 9298167915131978907694)))) (node (node (node (node (lf 1138823) (lf 1008911877164236864) (lf 1138823) (lf 1138823)) (node (lf 12416622761) (lf 1062927584633028622) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 8781713137456840015942) (lf 6510338129) (lf 6510338129)) (lf 141304224751841)) (node (node (lf 10671546515) (lf 135799215751182) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231151800) (lf 1071941381091754010) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9076870067985174806694) (lf 3227975)) (node (node (lf 999886538786652302) (lf 1062952878165819452) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14027448519) (lf 1044949469739221024) (lf 14027448519) (lf 14027448519)) (lf 70926084202605) (lf 1116978478823964700)) (node (node (lf 892971) (lf 1152996279987732488) (lf 892971) (lf 892971)) (node (lf 8255152219) (lf 1062952873400696874) (lf 8255152219) (lf 8255152219)) (lf 16980599003) (lf 9372062965723380514840))) (node (node (node (lf 4764852231) (lf 1117018065336205412) (lf 4764852231) (lf 4764852231)) (node (lf 1126003273486450842) (lf 990869989521440782) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345490653) (lf 8560289170271767347292) (lf 141302345490653) (lf 141302345490653)) (lf 3293449)) (node (node (lf 101165338640520) (lf 806234503587856410) (lf 101165338640520) (lf 101165338640520)) (node (lf 127008023060679) (lf 8707755000186771390490) (lf 127008023060679) (lf 127008023060679)) (lf 128108608659657) (lf 3277145)) (node (node (lf 1017911383462019235) (lf 1062963869255565392) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1513271053890756686) (lf 1153051255569743904) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007219) (lf 711652311524687896)) (node (node (lf 1433769) (lf 1044909887320309768) (lf 1433769) (lf 1433769)) (node (lf 12839366271999406669852) (lf 1044956066809085994) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180221) (lf 1117002669220626460))) (node (node (node (lf 7379454317793297612932) (lf 9372063005305799114848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 139100906021045) (lf 8707754993589701623822) (lf 139100906021045) (lf 139100906021045)) (lf 59930430971941) (lf 3277077)) (node (node (lf 4093878299) (lf 135803645329440) (lf 4093878299) (lf 4093878299)) (node (lf 1044949476249747592) (lf 846766893925957664) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16846266603) (lf 3309933)) (node (node (lf 11745419427) (lf 639585916024897544) (lf 11745419427) (lf 11745419427)) (node (lf 761941) (lf 9445579732637779984420) (lf 761941) (lf 761941)) (lf 16980582645) (lf 864774698855563288)) (node (node (lf 103916265447589) (lf 8191291192222633558024) (lf 103916265447589) (lf 103916265447589)) (node (lf 9298167940976811344076) (lf 8191291220809935880252) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358887647) (lf 1117002670025932840))) (node (node (node (lf 1204243) (lf 936847137911209992) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 8781650056275731136526) (lf 12953575583) (lf 12953575583)) (lf 9003074085041039229092) (lf 3440943)) (node (node (lf 14765490333) (lf 990890335318802468) (lf 14765490333) (lf 14765490333)) (node (lf 14832771277) (lf 130849266024480) (lf 14832771277) (lf 14832771277)) (lf 1957999) (lf 3416479)) (node (node (lf 15637749925) (lf 7674539163777948139528) (lf 15637749925) (lf 15637749925)) (node (lf 8120885333) (lf 8781641061171104284708) (lf 8120885333) (lf 8120885333)) (lf 2023655) (lf 9371900836136794882072)) (node (node (lf 1564839) (lf 9445804897225986129928) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 8781713131959281877052) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808609) (lf 9298023803242437673012)))) (node (node (node (node (lf 1335435) (lf 1116998268758130752) (lf 1335435) (lf 1335435)) (node (lf 16711688377) (lf 6936714440123032567822) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 8781641085360360095824) (lf 53332689952801) (lf 53332689952801)) (lf 1157564759124213952)) (node (node (lf 7895918115861830975622) (lf 1112497969141694478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14295834757) (lf 8117306067439661121562) (lf 14295834757) (lf 14295834757)) (lf 57731273498665) (lf 3162443)) (node (node (lf 53328528793629) (lf 1112503470458011718) (lf 53328528793629) (lf 53328528793629)) (node (lf 14966972615) (lf 999920069864292384) (lf 14966972615) (lf 14966972615)) (lf 70926084202577) (lf 123152819290179)) (node (node (lf 1433647) (lf 7674584199774221926408) (lf 1433647) (lf 1433647)) (node (lf 14832853203) (lf 990900775847247914) (lf 14832853203) (lf 14832853203)) (lf 17114816699) (lf 900812294920142876))) (node (node (node (lf 13355835527) (lf 1144050658216755320) (lf 13355835527) (lf 13355835527)) (node (lf 4362575931) (lf 1152999578522697742) (lf 4362575931) (lf 4362575931)) (node (lf 140752589668572) (lf 8707908158857985982556) (lf 140752589668572) (lf 140752589668572)) (lf 3244301)) (node (node (lf 102815008792731) (lf 1044933530176258074) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035941177416278150) (lf 8707800036183045177370) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 136904835670185) (lf 3277149)) (node (node (lf 55528894308389) (lf 1153057308252569680) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101206729) (lf 936838887815594020) (lf 15101206729) (lf 15101206729)) (lf 2056403) (lf 8412471985918548705304)) (node (node (lf 434227) (lf 7674692286165279014920) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 1071978764487606314) (lf 123709890978005) (lf 123709890978005)) (lf 141304224653501) (lf 9371954881531346681884))) (node (node (node (lf 1171471) (lf 1117018059967430756) (lf 1171471) (lf 1171471)) (node (lf 139100905971869) (lf 8191291195521168441358) (lf 139100905971869) (lf 139100905971869)) (lf 128108474425509) (lf 3277083)) (node (node (lf 6241394717) (lf 127555362160672) (lf 6241394717) (lf 6241394717)) (node (lf 1695949) (lf 999889283538255904) (lf 1695949) (lf 1695949)) (lf 1941613) (lf 3375473)) (node (node (lf 1384489) (lf 7305550239107557474312) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 8707755005684329529380) (lf 1761367) (lf 1761367)) (lf 16980549861) (lf 1026930676404617240)) (node (node (lf 1098979476296319140) (lf 9445669789237164769288) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298154428528259072156) (lf 9445669817824467091516) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140204578824383) (lf 8486529186987256873000))) (node (node (node (lf 14161240211) (lf 1112511162878771208) (lf 14161240211) (lf 14161240211)) (node (lf 17114325179) (lf 9445777878926756741134) (lf 17114325179) (lf 17114325179)) (lf 57731273252903) (lf 3473717)) (node (node (lf 18144022421519) (lf 1062947929356861476) (lf 18144022421519) (lf 18144022421519)) (node (lf 15906611405) (lf 990895278289027104) (lf 15906611405) (lf 15906611405)) (lf 110620845065368920025317422) (lf 702645109250031640)) (node (node (lf 12416524425) (lf 8781343808202534502408) (lf 12416524425) (lf 12416524425)) (node (lf 8120885273) (lf 8781650068370359042084) (lf 8120885273) (lf 8120885273)) (lf 8121032761) (lf 9371909843336049639448)) (node (node (lf 2023575) (lf 8191048001141289992206) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 8191291226307494019142) (lf 122610245099679) (lf 122610245099679)) (lf 70927023611969) (lf 9150593965840568942644))))) (node (node (node (node (node (lf 286739) (lf 954873085050912832) (lf 286739) (lf 286739)) (node (lf 8120639541) (lf 78068144406542) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 8560280150977884684358) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926621089889)) (node (node (lf 1243039680132481042) (lf 1112518859460280328) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 70922862567457) (lf 84665214173210) (lf 70922862567457) (lf 70922862567457)) (lf 128108608413863) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 891816092325429308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5436465167) (lf 936857579513495584) (lf 5436465167) (lf 5436465167)) (lf 140203773485231) (lf 1035911486507892760)) (node (node (lf 7181033515) (lf 891787497707929608) (lf 7181033515) (lf 7181033515)) (node (lf 1549291054145634328) (lf 8781713118765142343716) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153058410315284664) (lf 9298167903037351002136))) (node (node (node (lf 1351813) (lf 9372081002112122585152) (lf 1351813) (lf 1351813)) (node (lf 1531963) (lf 8560027918612425900046) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 9445732879214366670928) (lf 53332555735073) (lf 53332555735073)) (lf 3318163)) (node (node (lf 204809) (lf 1044933529370951694) (lf 204809) (lf 204809)) (node (lf 125358017413252) (lf 1044919782924959770) (lf 125358017413252) (lf 125358017413252)) (lf 62129454227497) (lf 3211601)) (node (node (lf 10625756950164884652056) (lf 1112519963132674118) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16040714383) (lf 1044957166320730144) (lf 16040714383) (lf 16040714383)) (lf 13577380161132323242064) (lf 900805697581842456)) (node (node (lf 11745419407) (lf 8781388844198808289288) (lf 11745419407) (lf 11745419407)) (node (lf 14967070875) (lf 990906273405468714) (lf 14967070875) (lf 14967070875)) (lf 70926889492573) (lf 7084360458003596869660))) (node (node (node (lf 1188972293469052934) (lf 9371972933313251541088) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 68723839311925) (lf 8707709957593427836942) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772459235) (lf 8781695136252470034526) (lf 15772459235) (lf 15772459235)) (lf 3211535)) (node (node (lf 8043618172539877081226) (lf 12012830752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13490512009) (lf 8707854079378573721626) (lf 13490512009) (lf 13490512009)) (lf 1117020816129196200) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 1062971569863491678) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14295916691) (lf 7305757420083579682852) (lf 14295916691) (lf 14295916691)) (lf 9224480056518695862450) (lf 900818891721572376)) (node (node (lf 1532083) (lf 7674737322161552801800) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 7674737350748855124028) (lf 139103322218709) (lf 139103322218709)) (lf 139104127525053) (lf 8265006123018195828766))) (node (node (node (lf 11745353871) (lf 9372081032898448162936) (lf 11745353871) (lf 11745353871)) (node (lf 1135011022429913244) (lf 8191345238716696985614) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 130307766132901) (lf 3244321)) (node (node (lf 761885) (lf 135805658841120) (lf 761885) (lf 761885)) (node (lf 1925327) (lf 103358119886880) (lf 1925327) (lf 1925327)) (lf 139104127590605) (lf 3391859)) (node (node (lf 11342766245) (lf 8707502788712033533960) (lf 11342766245) (lf 11342766245)) (node (lf 118211661586583) (lf 8560226089090658467876) (lf 118211661586583) (lf 118211661586583)) (lf 16443416757) (lf 1144024266716463128)) (node (node (lf 1564857) (lf 9445723832432693313544) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 8560289152679581302844) (lf 69825364418591) (lf 69825364418591)) (lf 9445881518900173848766) (lf 1116985074618597416)))) (node (node (node (node (lf 1138821) (lf 8265096213702441074752) (lf 1138821) (lf 1138821)) (node (lf 3825541145) (lf 990869989521358862) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 8707863110767084290118) (lf 53332690051153) (lf 53332690051153)) (lf 116061638510497148659695712)) (node (node (lf 10268893331) (lf 1153057303420731400) (lf 10268893331) (lf 10268893331)) (node (lf 12953559225) (lf 990876586591125530) (lf 12953559225) (lf 12953559225)) (lf 9076870068535266394278) (lf 3522881)) (node (node (lf 122606218043535) (lf 1112503469786923068) (lf 122606218043535) (lf 122606218043535)) (node (lf 7449862223) (lf 1071965570347876384) (lf 7449862223) (lf 7449862223)) (lf 1144045712696787118) (lf 954848892238331932)) (node (node (lf 7315218469) (lf 1044909887320227848) (lf 7315218469) (lf 7315218469)) (node (lf 1794139) (lf 936852081955274794) (lf 1794139) (lf 1794139)) (lf 8389615675) (lf 1134990677303492632))) (node (node (node (lf 2617319431) (lf 123158725001312) (lf 2617319431) (lf 2617319431)) (node (lf 138001394393243) (lf 846754799298101262) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838113) (lf 8781713142954398154832) (lf 8657838113) (lf 8657838113)) (lf 3211529)) (node (node (lf 10268885128) (lf 1153019920428040206) (lf 10268885128) (lf 10268885128)) (node (lf 12027736550504854511682) (lf 8707709964190497603610) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13282196226605860044840) (lf 3342673)) (node (node (lf 2885984291) (lf 1112511167710609488) (lf 2885984291) (lf 2885984291)) (node (lf 184724396580942) (lf 1062977062656868384) (lf 184724396580942) (lf 184724396580942)) (lf 2056437) (lf 9371648634557661675544)) (node (node (lf 131403384938639) (lf 936823494652805128) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 1071971067906097194) (lf 1810525) (lf 1810525)) (lf 141304224768221) (lf 8265006121918684200988))) (node (node (node (lf 145138219417609) (lf 1135030259722092640) (lf 145138219417609) (lf 145138219417609)) (node (lf 8389107765) (lf 8117459183229922230286) (lf 8389107765) (lf 8389107765)) (node (lf 15772442787) (lf 9445804950002544263272) (lf 15772442787) (lf 15772442787)) (lf 3178773)) (node (node (lf 51129505521691) (lf 114354578415648) (lf 51129505521691) (lf 51129505521691)) (node (lf 15638077641) (lf 8781695098869074690074) (lf 15638077641) (lf 15638077641)) (lf 7449960491) (lf 3457381)) (node (node (lf 3154452519) (lf 1062977067421630568) (lf 3154452519) (lf 3154452519)) (node (lf 1744981) (lf 8560136017098110894116) (lf 1744981) (lf 1744981)) (lf 8389566517) (lf 900825488791437336)) (node (node (lf 4094107701) (lf 8707754990291166740488) (lf 4094107701) (lf 4094107701)) (node (lf 139103322218653) (lf 8781541995173441486908) (lf 139103322218653) (lf 139103322218653)) (lf 2089087) (lf 1026930677478359080))) (node (node (node (lf 1712271) (lf 806234502379896840) (lf 1712271) (lf 1712271)) (node (lf 4228341791) (lf 9445723835731228196878) (lf 4228341791) (lf 4228341791)) (lf 16443613413) (lf 3309867)) (node (node (lf 12617752730) (lf 936847139790258212) (lf 12617752730) (lf 12617752730)) (node (lf 1925259) (lf 122052099260448) (lf 1925259) (lf 1925259)) (lf 138554371817676) (lf 3449251)) (node (node (lf 15637749927) (lf 6051225685288554807304) (lf 15637749927) (lf 15637749927)) (node (lf 1108003719927611542) (lf 8191345250811324891172) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974935) (lf 954846691403137048)) (node (node (lf 1564851) (lf 8781695088973470040072) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424395685918) (lf 8707908141265799938108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841393) (lf 7084387492795500675124)))) (node (node (node (node (lf 1204359) (lf 9150593972437638709312) (lf 1204359) (lf 1204359)) (node (lf 12416622745) (lf 1071934784021987342) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 8191345275000580702288) (lf 8657838175) (lf 8657838175)) (lf 141304224751809)) (node (node (lf 14429642899) (lf 806234502782550030) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1153006175592382490) (lf 581699) (lf 581699)) (lf 1908841) (lf 3260743)) (node (node (lf 999903581552459926) (lf 1112518862949941308) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14966989007) (lf 1062963868517138464) (lf 14966989007) (lf 14966989007)) (lf 62129856946257) (lf 126457260105830)) (node (node (lf 499749) (lf 738665108498317320) (lf 499749) (lf 499749)) (node (lf 6241869851) (lf 1071960072789655594) (lf 6241869851) (lf 6241869851)) (lf 16980598971) (lf 900806797361922076))) (node (node (node (lf 13355786375) (lf 126457259884646) (lf 13355786375) (lf 13355786375)) (node (lf 1126004372998078618) (lf 999877188910399502) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490641) (lf 8707863122861712195676) (lf 141302345490641) (lf 141302345490641)) (lf 3326217)) (node (node (lf 12349284488) (lf 936847139119169562) (lf 12349284488) (lf 12349284488)) (node (lf 127008023044231) (lf 8781541976481743814682) (lf 127008023044231) (lf 127008023044231)) (lf 128108608659625) (lf 3178845)) (node (node (lf 1351717) (lf 1112518864292118608) (lf 1351717) (lf 1351717)) (node (lf 184725470445649) (lf 1153052355081388064) (lf 184725470445649) (lf 184725470445649)) (lf 2023651) (lf 6641584554839210524696)) (node (node (lf 1581231) (lf 1062924286098227208) (lf 1581231) (lf 1581231)) (node (lf 12839492374438441861148) (lf 1062970465587003434) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067049149) (lf 9150539909450900865052))) (node (node (node (lf 1171595) (lf 9372081019704308629600) (lf 1171595) (lf 1171595)) (node (lf 139100906021021) (lf 8781541969884674048014) (lf 139100906021021) (lf 139100906021021)) (lf 13134604257418583777316) (lf 3326229)) (node (node (lf 6241361947) (lf 120958292295712) (lf 6241361947) (lf 6241361947)) (node (lf 745551) (lf 891802890870751264) (lf 745551) (lf 745551)) (lf 16040943843) (lf 3211631)) (node (node (lf 15503515811) (lf 6051171642093026263048) (lf 15503515811) (lf 15503515811)) (node (lf 14832804051) (lf 7674737337554715590692) (lf 14832804051) (lf 14832804051)) (lf 16712114405) (lf 9150449835259330035736)) (node (node (lf 134702859460773) (lf 8560226073697495678984) (lf 134702859460773) (lf 134702859460773)) (node (lf 8265136760400524181660) (lf 8560226102284798001212) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887615) (lf 1008898683024703528))) (node (node (node (lf 221203) (lf 1112503466297262088) (lf 221203) (lf 221203)) (node (lf 17114341567) (lf 9445732842930482954254) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3506479)) (node (node (lf 1302559) (lf 999897534573559844) (lf 1302559) (lf 1302559)) (node (lf 15906513101) (lf 140746078634016) (lf 15906513101) (lf 15906513101)) (lf 69826572574823) (lf 3383707)) (node (node (lf 101716168319113) (lf 8117261021547782684680) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167513) (lf 9445723847825856102436) (lf 5839167513) (lf 5839167513)) (lf 2023639) (lf 8265105198911463276568)) (node (node (lf 1564823) (lf 693632410088325134) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 9445795918614033694780) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808577) (lf 1008916279774150708)))) (node (node (node (node (lf 1335443) (lf 1135012667536048192) (lf 1335443) (lf 1335443)) (node (lf 12416524441) (lf 7305649321597894688782) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329633) (lf 9445723872015111913552) (lf 70925010329633) (lf 70925010329633)) (lf 1157564758855778496)) (node (node (lf 1253401) (lf 1112503466699915278) (lf 1253401) (lf 1253401)) (node (lf 15369576581) (lf 8560027925209495666714) (lf 15369576581) (lf 15369576581)) (lf 66528037642343) (lf 3195211)) (node (node (lf 35736342749209) (lf 990900781685899334) (lf 35736342749209) (lf 35736342749209)) (node (lf 16040714439) (lf 1044956066809085984) (lf 16040714439) (lf 16040714439)) (lf 70926084186217) (lf 1144037459110920259)) (node (node (lf 25841409253391) (lf 8117306057544056471560) (lf 25841409253391) (lf 25841409253391)) (node (lf 16846135515) (lf 999907975236206634) (lf 16846135515) (lf 16846135515)) (lf 16846250171) (lf 8486258964412544385052))) (node (node (node (lf 13355901063) (lf 8265105231896812109908) (lf 13355901063) (lf 13355901063)) (node (lf 4094124085) (lf 7305757407988951777294) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564942032) (lf 8781695135152958406748) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260685)) (node (node (lf 6862900449933387776138) (lf 1062947928685772826) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035945575462789254) (lf 8781587012478017601562) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1117020816129425608) (lf 3342685)) (node (node (lf 6778429477) (lf 999920075568562268) (lf 6778429477) (lf 6778429477)) (node (lf 1008921229322191048) (lf 990882084149346340) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056371) (lf 756688307798474776)) (node (node (lf 483379) (lf 8117414143935113560072) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 1062977062656868394) (lf 139103322218715) (lf 139103322218715)) (lf 141304224522429) (lf 1035913683719208988))) (node (node (node (lf 1216014782356905990) (lf 1117019159479058534) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 864795044787683484) (lf 8560226076996030562318) (lf 864795044787683484) (lf 864795044787683484)) (lf 15906676963) (lf 3326235)) (node (node (lf 4093911069) (lf 135805256138784) (lf 4093911069) (lf 4093911069)) (node (lf 1794253) (lf 1044925280483049504) (lf 1794253) (lf 1794253)) (lf 68727060930667) (lf 3441009)) (node (node (lf 57727112241161) (lf 7674485120582419595272) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376054855) (lf 8781541981979301953572) (lf 6376054855) (lf 6376054855)) (lf 16980549845) (lf 1035937875659374616)) (node (node (lf 1098981675319574692) (lf 8191345235418162102280) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9298167940976408625308) (lf 8191345264005464424508) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140203773386943) (lf 1026913081534218280))) (node (node (node (lf 945853788618670227) (lf 1044933528968298504) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819226783) (lf 8781713106670514438158) (lf 12819226783) (lf 12819226783)) (lf 131407277777123) (lf 3359031)) (node (node (lf 34636831121423) (lf 1071955128611618852) (lf 34636831121423) (lf 34636831121423)) (node (lf 1695823) (lf 999902477677985824) (lf 1695823) (lf 1695823)) (lf 110621361578709332567638062) (lf 711652313336627224)) (node (node (lf 15637881001) (lf 9445426594857286320136) (lf 15637881001) (lf 15637881001)) (node (lf 8120967253) (lf 9445732855025110859812) (lf 8120967253) (lf 8120967253)) (lf 113643749955258445950943288) (lf 8412724187497681911832)) (node (node (lf 9076653869361316282518) (lf 8559982882616152113166) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 8560226107782356140102) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590897) (lf 9371954894725486215220))))) (node (node (node (node (node (lf 548883) (lf 1008916280579457088) (lf 548883) (lf 548883)) (node (lf 4362543145) (lf 846754799298019342) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 8707854103567829532742) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926621089857)) (node (node (lf 1243039680132513816) (lf 1071955126732570632) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 11806492703664705601592) (lf 846761396367786010) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 131407143526599) (lf 3375425)) (node (node (lf 87421577519247) (lf 936852081955274803) (lf 87421577519247) (lf 87421577519247)) (node (lf 6375989319) (lf 990900775847247904) (lf 6375989319) (lf 6375989319)) (lf 1144045712696983758) (lf 83572212760600)) (node (node (lf 10994736881380318601250) (lf 936823494652723208) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12691900407449786155032) (lf 9445795905419894161444) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1121531563521933496) (lf 9371954879332323426328))) (node (node (node (lf 1105927) (lf 116561655234644) (lf 1105927) (lf 1105927)) (node (lf 33539064422427) (lf 8707601871202370748430) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010313249) (lf 8707908152260916215888) (lf 70925010313249) (lf 70925010313249)) (lf 3547567)) (node (node (lf 2214797321) (lf 1112516660839645198) (lf 2214797321) (lf 2214797321)) (node (lf 125358554284164) (lf 7674692296060883664922) (lf 125358554284164) (lf 125358554284164)) (lf 66527500738601) (lf 3244369)) (node (node (lf 10625756967207516225564) (lf 990906279244038224) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8781650092566125265038) (lf 1062971565098647584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13577380161132323209296) (lf 8264843990133075312664)) (node (node (lf 12819226767) (lf 9445471630853560107016) (lf 12819226767) (lf 12819226767)) (node (lf 14698569883) (lf 999913472794427434) (lf 14698569883) (lf 14698569883)) (lf 68727329366109) (lf 9150395794262824747036))) (node (node (node (lf 145137145552902) (lf 9150621011627589025888) (lf 145137145552902) (lf 145137145552902)) (node (lf 4362575901) (lf 8781496933888400261134) (lf 4362575901) (lf 4362575901)) (node (lf 15369789603) (lf 8781713150650979549278) (lf 15369789603) (lf 15369789603)) (lf 3244303)) (node (node (lf 1286173) (lf 103366105989152) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 8781641055673546145818) (lf 128107132035271) (lf 128107132035271)) (lf 1117020815994978472) (lf 3342687)) (node (node (lf 8412526037914533249156) (lf 1112518865231642718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698602707) (lf 7674692301558441803812) (lf 14698602707) (lf 14698602707)) (lf 2007157) (lf 8264952076524132401176)) (node (node (lf 1466531) (lf 8117459179931387346952) (lf 1466531) (lf 1466531)) (node (lf 123709890928797) (lf 8117459208518689669180) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513900345131228) (lf 109961766895646))) (node (node (node (lf 7600842271574514024582) (lf 806222407751811080) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1135012671898681500) (lf 8560280120191559106574) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 16443580645) (lf 3277089)) (node (node (lf 6241624093) (lf 140754065293344) (lf 6241624093) (lf 6241624093)) (node (lf 1695883) (lf 108856349114400) (lf 1695883) (lf 1695883)) (lf 1135037413930598604) (lf 3252619)) (node (node (lf 92919941079177) (lf 8781289765007005958152) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609976533143) (lf 8707800041680603316260) (lf 122609976533143) (lf 122609976533143)) (lf 991351) (lf 7896161310237346398232)) (node (node (lf 1515687) (lf 8707863076682223829000) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 8707863105269526151228) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9408965512754617893054) (lf 1008901981559586862)))) (node (node (node (node (lf 1204357) (lf 9150539929242110165056) (lf 1204357) (lf 1204357)) (node (lf 8120639513) (lf 999877188910317582) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 8781650087062056714310) (lf 70925010329693) (lf 70925010329693)) (lf 116061638510494949099438144)) (node (node (lf 10268893319) (lf 806229005224329230) (lf 10268893319) (lf 10268893319)) (node (lf 17248559293) (lf 1044919782924877850) (lf 17248559293) (lf 17248559293)) (lf 9076843046387410583718) (lf 3162439)) (node (node (lf 122608365592719) (lf 999902483382517820) (lf 122608365592719) (lf 122608365592719)) (node (lf 6375989263) (lf 990906273405468704) (lf 6375989263) (lf 6375989263)) (lf 1144045712428351662) (lf 963856091493089308)) (node (node (lf 499755) (lf 1062924286098145288) (lf 499755) (lf 499755)) (node (lf 6376104027) (lf 999902477677985834) (lf 6376104027) (lf 6376104027)) (lf 17114833147) (lf 1143997876692451352))) (node (node (node (lf 4764803079) (lf 1117015866312949856) (lf 4764803079) (lf 4764803079)) (node (lf 855787295844221082) (lf 891790796242894862) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010214945) (lf 9445795929609149972560) (lf 70925010214945) (lf 70925010214945)) (lf 3227913)) (node (node (lf 12349284502) (lf 98416625713178) (lf 12349284502) (lf 12349284502)) (node (lf 12027664488512300269574) (lf 9445579727140221845530) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13282196226605860028456) (lf 3342675)) (node (node (lf 11208532131) (lf 1044949474772582480) (lf 11208532131) (lf 11208532131)) (node (lf 184725470322766) (lf 1071984262045827104) (lf 184725470322766) (lf 184725470322766)) (lf 2007267) (lf 900806797093486616)) (node (node (lf 131404458745999) (lf 990866690986557448) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332555817045) (lf 1153035862406725674) (lf 53332555817045) (lf 53332555817045)) (lf 141304224768189) (lf 963880281889751068))) (node (node (node (lf 11342651529) (lf 1144037459111051360) (lf 11342651529) (lf 11342651529)) (node (lf 106115557187741) (lf 8191246159524894654478) (lf 106115557187741) (lf 106115557187741)) (node (lf 1053968771944571042) (lf 9445804952201567518828) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195157)) (node (node (lf 237595) (lf 114361222430752) (lf 237595) (lf 237595)) (node (lf 14027399305) (lf 8781713113267584204826) (lf 14027399305) (lf 14027399305)) (lf 16040960235) (lf 3309929)) (node (node (lf 6912598055) (lf 1071984266676387944) (lf 6912598055) (lf 6912598055)) (node (lf 6241820755) (lf 8707709969688055742500) (lf 6241820755) (lf 6241820755)) (lf 7852564533) (lf 7822284261949826400280)) (node (node (lf 4094074917) (lf 8781541966586139164680) (lf 4094074917) (lf 4094074917)) (node (lf 121510330736797) (lf 9445624781828193304636) (lf 121510330736797) (lf 121510330736797)) (lf 70927023726687) (lf 1035937876733116456))) (node (node (node (lf 1712265) (lf 98415417835528) (lf 1712265) (lf 1712265)) (node (lf 4228243487) (lf 8560289127390813863950) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 3359023)) (node (node (lf 14765236378) (lf 936838890433151012) (lf 14765236378) (lf 14765236378)) (node (lf 1053962173398220938) (lf 127550328487968) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 1135037413930598604) (lf 3187075)) (node (node (lf 12416524453) (lf 693629112224530440) (lf 12416524453) (lf 12416524453)) (node (lf 1108007568553853078) (lf 8560280132286187012132) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2040055) (lf 9150539907251877609496)) (node (node (lf 1466535) (lf 8781713103371979554824) (lf 1466535) (lf 1466535)) (node (lf 123710025195735) (lf 8781695117560772362300) (lf 123710025195735) (lf 123710025195735)) (lf 70927023841345) (lf 9297996781644673400884)))) (node (node (node (node (lf 1335431) (lf 9298167925027583557696) (lf 1335431) (lf 1335431)) (node (lf 16711622837) (lf 1152999578522615822) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 8560280156475442823248) (lf 6510338081) (lf 6510338081)) (lf 1157564759124410592)) (node (node (lf 14429708439) (lf 98415820488718) (lf 14429708439) (lf 14429708439)) (node (lf 15369609417) (lf 7305649328194964455450) (lf 15369609417) (lf 15369609417)) (lf 62129454243941) (lf 3293511)) (node (node (lf 999903581552459918) (lf 1153024870713393212) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16040730831) (lf 1071971067906097184) (lf 16040730831) (lf 16040730831)) (lf 70926084202601) (lf 13422911600)) (node (node (lf 892965) (lf 6936714436824497684488) (lf 892965) (lf 892965)) (node (lf 6376087579) (lf 1153024867290284074) (lf 6376087579) (lf 6376087579)) (lf 17114816747) (lf 9150296715071022415900))) (node (node (node (lf 10134610055) (lf 1117019164847833190) (lf 10134610055) (lf 10134610055)) (node (lf 1548349) (lf 1044913185855193102) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 8781650099156684619868) (lf 141302345474257) (lf 141302345474257)) (lf 3178765)) (node (node (lf 1269787) (lf 990890334647713818) (lf 1269787) (lf 1269787)) (node (lf 1035945575865450695) (lf 8117504225823265783834) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 136904835915945) (lf 3195229)) (node (node (lf 3557105701) (lf 1071971072536854608) (lf 3557105701) (lf 3557105701)) (node (lf 14027448521) (lf 846766893926006820) (lf 14027448521) (lf 14027448521)) (lf 2023603) (lf 900812294651707416)) (node (node (lf 1581225) (lf 1071931485487185928) (lf 1581225) (lf 1581225)) (node (lf 12839492372788973043740) (lf 1071977664975962154) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719069) (lf 9371900838335818137628))) (node (node (node (lf 1269899) (lf 1035953266137808996) (lf 1269899) (lf 1269899)) (node (lf 139101174472885) (lf 9445624756539425865742) (lf 139101174472885) (lf 139101174472885)) (lf 130307766132963) (lf 3162395)) (node (node (lf 270365) (lf 122057803939872) (lf 270365) (lf 270365)) (node (lf 876635) (lf 936838887815544864) (lf 876635) (lf 876635)) (lf 16846282987) (lf 3285391)) (node (node (lf 15503581351) (lf 639585916695986184) (lf 15503581351) (lf 15503581351)) (node (lf 16443482325) (lf 8117459195324550135844) (lf 16443482325) (lf 16443482325)) (lf 16712114389) (lf 963880281621315608)) (node (node (lf 9002857885867424759972) (lf 8707800026287440527368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9298167940976811344028) (lf 8707800054874742849596) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358756543) (lf 9150593959243499175976))) (node (node (node (lf 679955) (lf 990890333439754248) (lf 679955) (lf 679955)) (node (lf 12819325103) (lf 8707908115977032499214) (lf 12819325103) (lf 12819325103)) (lf 57731273482311) (lf 3375413)) (node (node (lf 18144022454287) (lf 1044933530847346724) (lf 18144022454287) (lf 18144022454287)) (node (lf 1810637) (lf 891816085010481184) (lf 1810637) (lf 1810637)) (lf 69826572574767) (lf 3309953)) (node (node (lf 128105521160357) (lf 8191047997842755108872) (lf 128105521160357) (lf 128105521160357)) (node (lf 8120967255) (lf 8560289139485441769508) (lf 8120967255) (lf 8120967255)) (lf 8121131113) (lf 9150548914451132366872)) (node (node (lf 2023615) (lf 7305604285601620901902) (lf 2023615) (lf 2023615)) (node (lf 140202833862863) (lf 9445804925813288452156) (lf 140202833862863) (lf 140202833862863)) (lf 70927023743073) (lf 8265096207105371308084)))) (node (node (node (node (lf 729663413244969092) (lf 1144019866925006912) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 16711622825) (lf 7674584203072756809742) (lf 16711622825) (lf 16711622825)) (node (lf 6510321745) (lf 8560289163674697580624) (lf 6510321745) (lf 6510321745)) (lf 1157563659344150720)) (node (node (lf 1677910025) (lf 990890333842407438) (lf 1677910025) (lf 1677910025)) (node (lf 15369674885) (lf 8781388854094412939290) (lf 15369674885) (lf 15369674885)) (lf 62129454243881) (lf 3244363)) (node (node (lf 53330676293663) (lf 1044943977214443590) (lf 53330676293663) (lf 53330676293663)) (node (lf 13893165199) (lf 1062970465587003424) (lf 13893165199) (lf 13893165199)) (lf 62129722695761) (lf 5829873772398985314328)) (node (node (lf 61026049810447) (lf 8191093033839028895752) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832853147) (lf 1044943972181000234) (lf 14832853147) (lf 14832853147)) (lf 16846119099) (lf 756690506821730332))) (node (node (node (lf 13356032135) (lf 9150548947436481200212) (lf 13356032135) (lf 13356032135)) (node (lf 4094124061) (lf 7674692289463813898254) (lf 4094124061) (lf 4094124061)) (node (lf 140752589668560) (lf 8781713149551467921500) (lf 140752589668560) (lf 140752589668560)) (lf 3293453)) (node (node (lf 8043492070650799079562) (lf 98417296834592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1035945575865442438) (lf 9445669799132769419290) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1117020816129425576) (lf 3162463)) (node (node (lf 125906229469349) (lf 1044956071842349148) (lf 125906229469349) (lf 125906229469349)) (node (lf 102157552558725185994768402) (lf 1044925280483098660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1859795) (lf 9150341748868272947224)) (node (node (lf 417827) (lf 8191201120230085984264) (lf 417827) (lf 417827)) (node (lf 139103053766869) (lf 1071984262045827114) (lf 139103053766869) (lf 139103053766869)) (lf 139104664527069) (lf 9150620974244193681436))) (node (node (node (lf 1216014783430647814) (lf 1135043453861691504) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1135012671898730676) (lf 8707800029585975410702) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 15369789605) (lf 3490079)) (node (node (lf 6241394717) (lf 129754385448992) (lf 6241394717) (lf 6241394717)) (node (lf 1925325) (lf 1062939679260966944) (lf 1925325) (lf 1925325)) (lf 8389501035) (lf 3457393)) (node (node (lf 57727112224777) (lf 8117206978352254140424) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839052823) (lf 9445624768634053771300) (lf 5839052823) (lf 5839052823)) (lf 16980549813) (lf 109961364242456)) (node (node (lf 466983) (lf 8560280116893024223240) (lf 466983) (lf 466983)) (node (lf 1826911) (lf 8707854098070271393852) (lf 1826911) (lf 1826911)) (lf 9445881521099734106334) (lf 9150611973642008690728))) (node (node (node (lf 5704687641) (lf 1112516660436992008) (lf 5704687641) (lf 5704687641)) (node (lf 17114325167) (lf 9445795893325266255886) (lf 17114325167) (lf 17114325167)) (lf 128108608643271) (lf 3408183)) (node (node (lf 52229017165839) (lf 114361222430762) (lf 52229017165839) (lf 52229017165839)) (node (lf 5436465223) (lf 1062952873400696864) (lf 5436465223) (lf 5436465223)) (lf 110621361578709332299202606) (lf 109961364463640)) (node (node (lf 15637749897) (lf 738665108095631368) (lf 15637749897) (lf 15637749897)) (node (lf 6510256153) (lf 8707908128071660404772) (lf 6510256153) (lf 6510256153)) (lf 141303956185273) (lf 8486511163792654336024)) (node (node (lf 1515577) (lf 8707556835206096961550) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 8707800060372300988486) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849) (lf 9298023806540972556346))))))
set_option maxRecDepth 524288 in
private def p23635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33520f0c6ed03c11976342865c8cab1a1432a464b8d0a192a340c6f10d01002637880088d7f1b8436646b38de61b92358c6f30d951a0e37986828cdf1bd433746af8d8a1bda34fc6d70d651a7637386b08d271b9c349467f8dde19fa310c6ef0c411a6e37786be867f1abc19f42d98d3e0b62340c69d05b119fe34d82d883c31a040f046238cfe0782004c6230011188631080089993015c02a811298b70c2c62d4cb380460a92652c56f194932461a48cb2990715c46414c87843e324263fc573190d31de02b8c7e87ff15c41ff4c758ade31d22c4c56f0b11314e2b98c7682a315cc0a840c180ae030205ec0570179030e02b80c2818b015c06247e580aa1f92033c05500cd177e2b885de846b071411a4233838a08ca2f3c5710bcd17862b885e0817f015c05f45878ade161a2c1c56f0b0516062b785808bcb15c42f2407d839201f20ecc1c303b1123e2b9848e8fc715cc3f144938ae6124a245c5730915203e2a7880e8edf15cc629448d8ae61232248c573092104ce0e3813286d315d41b4436b8aea0daa1b7c57506dd14de29b8cc8897312e43b746c38dae1b0a69ccd2517ad34de01282f706ae11c41544d35863a0bba681c39d1a0534ce02c8d31805218e2328c6e70ca2020a697c1a502b11b6636286d888cf116423385449a5b0bdc16982a49a57173c27e4d29864a06ac285420d829a0832693c62b1a3d08360248047041a19a2692c1931719348e05286ad008e18d634286349a430164320c6410d0a1ab419746398c721bc43168d1f814a011a59bc19703262cda631c55b0b9114ae05384230251052e0178d08828707842958c630cfd00460a580110285347608381fc9a070e6c2a246598de21962333cd030ccd346e01081790295346617882a29553346406580df1551346657d80d5150d345e3168d158de218e2689c025054934461cc83d49a1f16642f14d0d8baa06bc2864d0b8c721bc43168d09814e011a32bc0dd01d2034c546464d8cae020c377864c9a0f0d042a24d058afe07f2372c6e50a551b2600b81448cbf1b2432f4d038dae18c2680c0a7009933fe07c8cfd882e317267dc6b70d4933ce17b8cf28c9f1bc43274cf985e20b3419e4cf399e60f4a67bc35706aa339a67ac63d19b604a2679c35706aa33a264dc575193533c6051808299df1b9c3284ced814a0132118c1c5046133ae32b86ef0cc133a667382ee993315d464c4ce789ae13542a24ce58ba61432671c5950461338620783b499bf1a143204cdd85aa327266dc6d70ccd1ade37886b686db15d41b64cd98732101266ac3990ba6335266bc39919ab10cc2024cd3885e0cd2668c55d0b91333e2148334999b15d42b88406999715d42b88400999307bc2a0848c993f032c64f8cb88cb71b5c32d4cc78046014a662c035058a0aea661c1c9038e007a660c41f08562c6a65fc48105860aea65ec6ad0d7a0cb416a83b2997732ec65e8413083e30e265eccbb183a102c6124cbb882a10a42108c149973035c02c46d38d8a1b4a65bc025054d087610e80b2996b0b941748402996702541b5467d8ae209ec33e45e38ae2178a658c1c3042a0762321c0470c861bbc3154caf8c721bc431680468d431a8416c4cad865a32ae32086850d5916162b78584897715bc25d4ca98c760124317c6e70c5d329e1a683d28da31bc43684c658ade3192652c22118c9328e02b805503d2079408846898d120a1a650c397020202e264fc6370dde195c64ec07501711dee62a8636897712ec3bd4c9b812e32661a0836c992f1a4c3738646992b081c1434c938d7e1bbc3514c858ade087c6424c918ade12e42c14c8f8ade3212646c53b0b95317e13f850a8cd3058c0f08c5f0cd1322e2b8858f0bbd1bae0e182570422157c0ec46e983162a0a346c6ed0dd507760e181dc8cf3070c10881d8822f19e43744113822607d408b46278c4e1a32561cac301962c72644c56f0ab2085c2c14c878886123a344c6890cf31bcc33c467d8b36178a314c6290cfa0782642c5530b051b7e37086de8b1b163c2a242298ac6076a0ebc1c303ad076e0e181da837b16340de82289907163c2f04c81831626d20acc12f02b1194e36b865298ff0e7c05f4c7d8aea02441a0836a8edf15bc2aa876e98f714e4239422f838a08ba3b4c56f0ed1217e2b981550896123205ac52d0a760d62056c0b503d202b2367c819109e181c42942919036217c2f7886085170a4414581fc8c4b189436745898436162263cc1a303c219cc37686808f2715bc3bdc21f0b111dde3bb81f50bc91dde2b8836b0a76177a0a8c15109211dbe10f85868ecf1d9c3b7877706e21e0a3b4c2210b0d1d9e1bb877506e61da21bbc37706fa1d9a3b9c7930ef60dcc3b94c7782ae110c2464c758aaa16021ffc09707fe0a041b5853b0bc531ce31e86bb8dae1aea638c55b0a8931be0af80488cdb18943364c6d899e0bba635c4cf09d531a61d282ee98cf00bc0244c658aa61612631c6f30dc91a3e377868e98c3078433b8c5f8dea19f262ec0a10249316e019805e87f30a042c783f898b318dc62bc6ef0c85315637786568c231964378864487f315c41fc86110bc52176190850e8fcb0c9403347e382ae124a24dc49b10ba12943f1449b892e126c3f24c5382a21232407c201037604f412181d08eab1d54407837f102931460be816d03f9) (q (ReplayFast.packedGroup 6 0x34540968e2f8d4a0cb2716c4d309a20d5c715c3550a8904b601786370c761a3c3178e2a801304b40044e2b808e0de415746ad8c961ab2714c4250659389e6a084cb05b1386e31a86ac8dcb0bfc70d86e49c4b16e41e94e2388de0042696c46f1a59388634986a69c3f32ac02c4e1d8646100a70dc02f00b218dc31d868f0c5e0ac424f8c669c33111c221801f057a0aec18d8c909c2f10cc1ec4e15863631f2709c31b057538461d281189c1f133c2864e0d85460ae4705c35506d538261d183a11af938160198e049c0f0c4402e4e058616017216cc69305b1380e3258dbc978b029c5e24da185a23682700c3e906b60ae26ffc31d19d137f60618d25017d37ee2d28427077137e6102857c9bef067c62d4df19be2020a6fac5cf0e5937ce1ec83d50aba16442a24df18002011a6f7c0751bb1166e2cd827b0bc136b66908dad0c8d37b634f86949bc70d041ac46678cce04926efc0b509b1371e1d483a71afb117423685449acb00bc6a08d571a1134e60148d090c5a18ac32c8c5719b92f6632c8d7c97ab03dc6904bd19b8e01825e2c0291b99112e235814682ab05542258132971b025c1b74b479b621a4257cc55b08e528fe186867e8cab195435e49bb86ea0492485c10d021e07f2484c34906d91bb62088d648d0f1bb451f80690d0d241e27783bf05dd1a1e5c6868703162d1a343cb8d0d0e36340c98bd68d0f1bb451f8af9137624245e880df00b218ec317814b178a029c211863d19b6049407a831f0076019c0d58bd9171a06cc094826b120e242c1618d09009a2f54015802d040e18a40c9868717ae0a1c23785e90af2145c00884411912212a484cd39168e1bb451f805505ee377c5e2831f1bc60e7c48482ee9bc7378c57c80d7015a26ec05380ed0e4937ae6c0814a9bd314ec1184361829600bc183835d06c134e66f182f7004a34e41524de785de030c2ce82309bcb0e641e94de395f2035c4dd8af9014e378c6f282c317aa057c6c0804c9bcb26ec57c8ddd1789378e4dd8b47004a0bdc57c80a701ae016431d862f19de34240008083069a34e41544de186c60d2a69cc46f1a71377e57c89bb1bbb36cc0a546778cee0742484c1971211376e07c8397193d24264848bd69bb303e41cb80b89baf035c6d74dcf806e00e40fe4bd385f22f4a6a0c3091a8134760848d1c954f36a417746ed954e1bb45e88af901be016431e86bb19b618ec677842306a6028c1d98125071a03d46e74aa78dda2f4457c8aa71bab0e5407b8c9e9a1700a4685465b872a03dc32d80b89b9f2be45e880df01e6373a6e9cce71a9137462e984409b9f02fc039890d86a633c2376cd390dda24326e6c0ff082e372e6de8dc9824a371e66d86489b8b016c0384dc3804205c40294dc1807e07f26dec30f1b79337607b8cdd00b936fe03a80829b7b03fc02e4dbb80660c2c07b80cb1a9f017462c80588ddb353c3764db9899e352602b8d489a9f2be406b8d4e9a4b09e436546ed80b61bb416880708ddb34945eb8bc517aa00cc18582fb12121bb43238693056211e45ec8b8d03162d1c5e9c46f18d51bb6019830b15f2316c02e80f701fe2a9c5e980571a921bb26dbc15f18cd36d60538d3c9a9f0b146a78af9058a36bc4dd4db38c5a36c668a8cb89b5f342c02c4dad8c5e3422379c31d0de534d62678d349b570164329c6530c7936462ac8d909b430be42318cb2855b0d746a58da1061211e41564da989a6369e26885449b4b15940eb4ca180ea033c6504085803a01cc0a081cb0109368e158819b08ea142a6d0c6930d71367e1ae82ae8f4f01fc3d34d9d85f6118c150835506ae366e681854509a6366617c82ee921b36344864d979a2a365607280589b1b0be46c64d7f861e35fa6c9c13108fe113a6c8c2170b09363e00e81449b1b11bc6894d8b8562325c62d490d921a2d1a6c4c3a70a89361e17d84e70b7e340c1774d8584ee1b2a64ec0cf1939360e0178caf81ca029465780589b03345c02c4d7f820201726bec6c107d135ee17d8d798b72139a6bbc2f9058a11bc65941d9842615940ec4d75804a11bc1544d738c3e18746b8c58f0bcd35be13d859b0bcd35b6221848c9ad70c440cf8ce29ad30b6c17284ea9acf0d041b54d65871e0eca6a5c38f1a95358e66f80589ac318dc02c4d5f88ca13aa256c3e90d861a52255c2f908da13bc2ae82a8827312b409c84aa9abb1a446adcd1500b135662ae85ca921b062c5c6490985f2242448684d309a22e340c58b47004a34dc237854506aa0aa26abc68f0c55355617c846309d5354e2e984009aa3315c02e465b8cb6192402e4d4f805226ea6a6c481056d352e20583b29a930c846344d478ac211ca6a2c035003d11f663e82b886c318ac34782ae869f04c423e433f88be11c42a24077869e0d8403b833e9a871554258844308e5350623c82b09a7f1b6434b4d3d8052011a69dc35d0ddd3486014805c9a1b0c7415c447d88b611f42274ce38052017a66ac31f0076019a65fc0291a3d1dde2cd827b04611bde0808ca10deb000402e46f389020aea378c03b0d8905ae0b5817b03f91bbe01982ae8ddb2f640cf8b8c8dcf0bdc65946e585fe3482370c2ff065d1b5e1928d0c8d9b15c43bb437787060dda2bec5670af90ab614a82ac85630a5415841d183760742157c295055d1b2e0e28ce28d8b0c7465f46858642) (ReplayFast.packedGroup 6 0xa4a773c2170b0d3b961858da28ce7178c28341e183c219cc0d046798aca19e2771c5bb09d93b8613b822e9dbf17142764edd8006017a3b4c5570ed13b6e0198c971a8105d601081d302ea050276cc4090809170e2e185448c5300ac3144ed78076007a690c30f1a413b566738e649da710941984ed181b63172767c62f1a013b3621580fa9d9736c419844ff8146049227cc03b0d5613fc36c82d709f13b260198d4099f733ec1da4dad805236b207dcdb1066900c601880fb00b938f671e80468d93002c3644ec7802e217c15d4ec58066350434c864b0622017a761c313059200d415d4ec18886122a41dc5cf0af220ea6abcd5700953afe1828029065e386c0244c7984d231e275ec02f18ce355c6a04ebb9b2e19120b3c167025e050275cc20d1b2913fe18f86ab0d461b6434d83eb07ce03d41ad8067057e066c23a84fe9d6f1034199483f833e20fa358c2dd0d613ad601182a69d670c0c28a83308ddf0c2c3774e998856029c7214d1385e2344a712c303065d368e0198c570d1e368c02f41d5828a004409881d50a89380e69d80331c061a6205cc395019a02e2709c429065938061688cb29bd70bc416082a09b830e3c34d8c57082236f407f80271c011bbe3478c5700661bbc02e835b1d150ac601782b09b3b11fc6ce4c8388ba11b468183d297db10b43ac4bd781be37aa406c09706d5202623284e8900f0bc416082a2900b037c3fdcd6307691fde1d283630feb01ec1a547b785ea1ed621a833c8f5315741ac47a78ef601623aac28d037119ae2dd84e88ab70e642198e248a8f0b0c68943cd87ea1d621c1c03d1b81073608580c482c700a46eb407f879a384c2af85bf0aba156c2e1807f05ee091c74c8b4f138202940b1842d15fd058e0568747027a1df203fc3cd1c26157c2df855d0ab6154c2a3838300fe06d40db801102c610b475941638eaa07340e782f705423a643a789a3014a1e0c3be87430e7215e40a681630cd611523aac7f70fea1fec1c0874f0e8d0e0e14282f7048e3aca03fc7a70e9e1d541c187f1101a01fc3a847a7901220141be88068e9f0144056440187320c6c2004629805a18a21c1c38306fa1d3a1e6c55d0ab60f2474c855d0abe2fb470985bf0ab616dc2e1855307990fe60678e1e879b0f341e4824705420aa419d800b00e23ad406b87a907f21cac3d387b487f3387c1fc47a997ae275c5b380a10e43073c39043f988120cd419686070be20bf43d487b707f2019c0d581a719051ede396807f0f6d1ea63d287a9036a0fe40334eb595fe3ace0ca8ade9d63035c0718afe9d5f00ec18f82b89a9b0c746a64bed8aa6170c2ad85bf1c262fb40564ead83ea07940594eab85720ce418d843e97db013c0288bed098e12945964bed80a2013c04e840901ae3aac26384a517d93aae14281291d53356c3314e4380520c1472180469d4f06ac3f280f508560492752c2f705513a8e1588e21065d3a7607a87e49c27384c2e185bf0b6e2fd42af855b1d393a86215832c9d3f106c1964e9d832a00445c34e138b8616fc2db8e129d370bdc74cc02305513a5618586ee9c27384c4f88bf502e206545c34e1397ea3a543168d151c253a5e182832c9d2b029474a4d218202348274ac15b0099384e07180589bf30bdc1504bbd86da384c1b547d386d60dd23e7c33f048f0094154423f848e092c11f87ec811f066404747678ece1f4c24e87ce968300a471e80489087210c5de81991721210e0c9818f17d9210618084130659023e0c7819516810236047808d003d20fe18286438052190c02f483d912a00a443646f798aa315c18786f688af115c6814837806639b2419c095003d20c62b281da86670c0419947cd860a0cba36ec5491bf11a3634686dc8f7b12843de47678952127c41b437f85d20b8c1bcc5730ae2141a1bbc03d05750dd63b3837706fe0de41ba884086ff20fc1bf884286ef0e041bb837b107912963e684a51062129c41c44a5894a12a441947cd8fa21f4c25187cc9d270c5c19e4e9196de3a3e1a98e849aa300a46a886369d1b0be42784cad995a01621f6c0f506b60fb26b1cd630d793a2e07a84029d131bd405c4e87871e1034742c0e51b2a31cc1d94b7f871e0c0434044f189e22dfa1eec03305610f5e1eb82dd07b93a0e20f832c9a73032469c4e8186a6352a106ccab066102260148ce300ba0124023826f0112083273fcd970d4939f601782ae9cf7035402c44f183262cfa274c4e905be13c273cc157091939de1d280c082a7007c661815303f9164e2c8859305dd39d611080b29ce70b2c01a86f29ce30bdc1774e6f85e232ca736c305065e1ab402f4e6b899e13b2734c58f0bc5399e17a833c99c30e3c6704e6587320c841774d2d804a34b2731c3030a320cba713c2951c4d21762e9885c9cc300bc72fcd410a32397671086e08657146c1954e5b8b460f4a72cc2e5196a100414085e09caf0e6470e46b185d213aa335c6b10cd5395617483d49ca70bfc727c42b1c9d39462198d529c9f0cb46d8cdb10d4939367258cab1c5132f666f8cbc9c97037c02c4e498c5e052a723c2ff1c8b10ac0a58e439c360cb2720c39f018538fe0178d1e9aa70c846a94e3d9aa218aa71dc56f097d369e27884eb0b22369a71cc3d91c6f0ba42734e358a7e1362719c02508d60aa2718c65f0209348e0178d22825b))) (q (ReplayFast.packedGroup 6 0x2ba27e3c19314093f161c680c4985717a4615851d18513f0e0cb8193168532c62408d4d06ee141c62f836b0a76178a615c5110a2630aa2b1c56319613f060c989a89f7f00d415e4fbd8a76171a43ec87f10fa07f21c1c38306ce0afa7ddc4cb0a26138271ec0291c793ee62b8850884a7094c061425d8386071412e4fb787321bba7dac2b306e93ece2b785710c393ec60c98ba88de70c7424086f306ee17546284fad832626b2262c61d098a17347d64faf9b120312365c6470d2634ea2afc6cb0eee186a234c4690abe0042379c31d09021bcc2628377007e15fc0fe85d5835217542844fad88ea14027d5c2f3086e3a4a7d4c03b05713e9e1cf80eb07b13c461798f109bcb0bcc2188de49f4b033c02c4fa3801e02124ddc19713350dc61b889ba9f43032c0924d9d882236727b5c5bd1ed53e7e2de843e81a7034c0658afe9f3b09c412886ca9f372ff45898ddd13a9376668e8cd48f4f032c3d38dd89f3304c400f4f9781da0f5a7cac39f018937660658dd89f27074c1114f918602311a068c0a501a2020a6cfce211b3d38fe3528e3e9f1f16f430f467799220afa314c6290ced3e3606c80829f17132c184867e9f1309d42f24ed58b6e3b527c3c59d04653a760138e9c9c2f0e6470b4f8589020afa7c1c43307a53e062ec85a09eff0dbc1ba4f7d8386071c0a34f7b83f23de60f380ae844b07cc08a4187844a061a7bbc01d02813dd608781af19a93d6618f8f589db3324400f4eb3872a03341d946d58396021a27ec4cb0d4a1b547598ed909f93dce03c80c49db3173476c415989060562326c0a117ea032403a864c87d303e41cb83e89ee30e7c0604f6f9be60bba7b6c0eb01813dae07583d69ed3109c14281269ecf033c06b8f6581ca2a326c7c00f1b1d3d8e06281c900f636a27b0c18f032a2cea7afc39501aa0ed27aec7e5002a03127adc2dd05d213b27acc5730aea00ec15f4f5781ca038c57d4b95972a2d440c78b429eab0c0c1808c36972b06540c58b949ea72cd420c8b289ea315cc15f4f4f81be1bb27a6c2fb09ce0ba41e94f2b85b63caa7a5c3230356133c6724f4995ba3d1e0c58aee9e8b062c5d44a3f871e133451f4f438142342400080809e8300bc6a04f3382de3cca79fc30305fe302279ec1c9038a030a79dcad901aa2a0a653c409194d36261d48d888667106c1994e3785ba38da79cc6a51d6d083620d830104193cde2bc838a9e6b083402c4f3383a60042798cdb11cc53cbe16d82e509dd075e2b181d69e5b10fc1ec4f1f8aea025c0fe4e3b8b7639a270cc5731c75380e14581b89a570c3469545358a6a386266ec0c919b9196e066865a840b0c2c7014077852a01da08bc205022d34ee1858d3a966f066459b444d889a3c7a0b3c02102cd0f7618583dc8f6f0c543db4efb8646043c13f80669063095c77d4215842a20c21a7c4d5069d32462ba8c90990f15546434f2b85ca13b2794c5c509d13b7e17d8ede9e4f16e417d83d89e4b1a94791c42b1d2d3c862e28b029e3f167426c4f1d89ee0faa649cc9307d5317e62f8506896b110c25a876e91c323840e081bb1972035c31d8cef0146020278dc46b196d3c6667786649e2f07040dd8f1581420202789c2c5196539be1678e6e9e2310dc19e4bdb873a35f2158c2ff05612c0e1cf80eb07b52926208838f1d09270e00086630c9e020a41fc83f138629240378bda949329245814f0f860a3a0a524c83f138601a45248f0b860a393a783c42b09fd3c1618982b89dcf0c6c1774ecf8052381a74fc2fb07a90ef61de82ee9c7f0c04206832c9bdf0c0474f4de786b60e226dfc2791bcd36761c783b4997b3b3c31d4bf5819237ba5f8c0c91b7d2fae2ab858097c73b943154bcf86aa0eec6744b9786061454197483f907e2e5c5fa4b53859a2d4a5cbc193172d2d4e2358d12922f0a541c783070cfd20fe5f1883f179e245c3438b0305fe18bc3538ea0922f245c5f58b530d3218d45f1c83f1c7e2f3a5a9c83f179e24660178d9e922f2fc45f1831508622e5c48b818b16a5245e1cc883f179e00bc17c8919122e11bc69b824706aa36a468f8e710c5601543778a4897ef0b347334bf1907e360c5e7490785f20b3423182a4907f20fc5f189070d0e2abe20f8d9501ca0d4c65e4907907e01b47828a48907f0be441f831305820cf4218806d16062fac7808a48907f02943438907063e0c745248bf7107e2e5a483cf071e160be448c8917120e2fc41618463054a002c0068d9d0575241e48c891706ae36a417c8aaf02b6057c5a9846f1dce241a557c919122e0d5c6d482f9155e0bbc1ce8f0d9afa3c3a557c0571e1a033c5574f0f877e139a786c0551b022922785c3551e0f35d47838b529aeb0be46ba4f0980460b141514ebf82be3afa783c18b172d3c165818be31c9618ec3178db516053c0e1828e289e03035c5e24dcb86820da236ec38f147d152628f86e08a1f03fc6e545098a1e0b9428441178a92045c36e4d9f860e367a77fc2f908e53bf604880ae9553015c32bc65715512f0e0c58197178515262a481d09df708442af81d69df3185410d8c649def064c5724ef5832e3bce0c58af09de3065c0c98b3a9ddf154c2c04ee180ae3b82776c27f0bc909de13b82349dd7006c00681489aa3354402c4d81805236040244ee78036003423781448ab315647734ee984e6) (q (ReplayFast.packedGroup 6 0xc7c16182bb07c630541bec37d1bf212c43b048b588463072381ccd703262eba262c28b0216275403390570afe066c262422381ea042c0878123116a3c7c141857f0445166e55f810b018a166c20246fb83262e9a350c46b20b90f8e01d831f05860aec23a8cb90c7a336c31b863f0db2337c06b84cb0d4210e420b81250e0603d433f806707c6066c28046a180760c7c16182bb08ea132c26d8417024a03d4033819b0a020f8c35087030df620d41e38f1a86cb0e7c7388b7f03ea0d940838df300ce0314075855f836a157a5bfc03b063e3d6414589d50afe35cc30e81a705023352334c129024a081c135866893ab34740fe81a700cd118663983b888af118422b415182a23b0442f8144935338646d446dd85c60f6a36acb7f1e7111a66ba86d51c45021604289a900d211a47cd898700d20aac36e89d11a5a417a36ec06913aa39844eb80691972132c14a86371f161b7419189d29f171444265847906120a5431f86370db21a3c7c586dd09f635041ca89d30336009c4b990518216019a730c0691cc13f26169905c9f3700bc0428f9b1bae3f227cdc469010a26a4155806920a235947cd5051855601a43f18b1488d326a404282ab09e601a4828887510e611a482fc9ad0326275a7d6c0691f59417601282f7054941466ee90508dab0d3436a5051810a13cc15589a9119e234c2348e5b9f922c5270ec3a502163872270c2f71a6e0094752845108be13846818e5a810b41440425021884a3ae2730c2ab0fc5124e2d183b888d311ac012817300d235d471188091aaa05143648d8f0aca1bac05684d11b5204bc0dc849306820194810408593520aac034808508d2263c0348fd488d336341698d7510d221ac4048d550aba36a45578355131102164d48e6108d2021482ccb2d2093064c5774085805e05cc012846b155e4114752834d20ba00bc0528d1f025a18b431580590c9e1a3c06380cf010a24645489059164d411658f902f83262baa234c9a9055601a423487e385a63632234c2ab09e601a402a817308ca202400884690d92363c70c81c30dd606e403280251aea0be47cc8da7015a1f8c1a09021897e026c10b81529ff716e47a64f8f851e3e3a722c2fb1fa138be2048e2e935301a44d48e4515ae37744cd4e45861201a47228e4f12fd39161848e4506123984817802f155e41740968ad900b2417c81049a9a08a26a47fd4bdb87362f6a4d4d049032e062c8208aef1352417c5578aeaa0bf412c779505d9a3e386c5cb505b8b7213a282ac4630cd53fee82a8ffaa0b3042c63b4f8387323e0a82bc1b300cd409607c8bf5072e409282acddd2089414e68182f708660f4c30d83550ba21512822d04520a201a480550518612393a750cea100b1413e727898ea09b118c150504b88c63ca2824c3091c89411e1d2810b017d41160348ff6a08706543434e278612389a820c15f1d790b6614a838f05b224627ddc5a51f75355e017815f1aae3502073c0e70b520ee281fc59709b140f651f86b51b3940ee28f8ecca07336a47fe4e259b62389281bc5bd16050fa61f48bf497b30e5c5ec8c9ca06b062c5795033997234543528deea063062c5d65027a04e18f2363c0231985197622284d90a5a11ca1f4c3e90cba1b1a817ce4f15b908361068cb8a05b14ec2e4502b81b2073c04050298606393a750cd151d41054e02a81a702a5409e35d8e809fcf00847f350258cb21b041f5432b885e0caa811c0f3017d3cee06f8f3aa043035c0718ad297232e4459f818f169932362988c8c9207240c0c588fa9547032c06f8aa29fff134c2f04827904e1d7c1c088389fa317147d34fb187ea0daa5adcfb1184d170e2de8fa68b6b16d42e149839fa22d6a41acef11ffd1f4606b80cf1511023e59b808e8ecf1d9c41c883509421f4206ec983032a25fa069c0d3155a03745484b4f9c22030a047c08f169d407e1888e3c8deb05bc0b281fc817303dc37a80b8a03b407406e80e9163d407657f80df17bd3c1612780c49723062c0ca8b9097df2fbc28d883e859300d41648f04a0373d8434349a99352063c0ca8ad094373fc44ce4a199436063c0ca8a18932f265c0c781951329406606b80e3130506c60f381b084a705cc23288090022363c35882529f6f0c542188fb6836307940d8501789d217046d350159132226c2a2412d85fe04b2809c2e907b540461818a72a01f06540c78b3e9d431a94750500d9a160162688c30f1c792e4e2188d10969f2d3c0c58b92a01725fc804c18b1301401e0c58a32a00b062c5d9500381963c96792805895472a8c0c58a9a96e32ed40c58b7085970b2c15c4b5b9742062c5ad500195d6062c56c4ef39de62b7a7ffcb6703162eaa516cc81134526a6569818b15c9265e4cb818b1351286e50d818b14593ff62e282fb09dd3fee56b8ff983162ba27fbc18b13593fd65018ff3831628127f8c18b135d3fbe3518e129fdb03fc7024feb84f204626d1c30b0642368a792cd151e493fa60fd81eb015d3f9e0e181c702813f967818cab9956392a7e0c1991f813f8e63285850aae0f6a7f0c6351a793f7e2de80ec9fbb00ec0b284891a5d3f6e0758d8f18ed3f6634786369faf3aa40924fd5832626027e9c01103720a3c6c8415980720562309c6131b213f460c9819716713f3e14781b89f9b064c0cb8ad09f9736c45cb4fc98326) (ReplayFast.packedGroup 6 0x225205ccc5718aa02e22d4c74d015616a441a8cb91a2a1a9445a88b71e06223a45accb90c7a1aec06b80f5038a072406283a5118a227c45088b51b3923161c680d701fe24f421283b5116b168c7ad483581ae20d23d3c1ed03e207140e480bd1c223cf22d4c0ab0e9a07140e487a70b520e7c06380c501ea20d665c863d19b63c1a3d3cf0b111d1d6e0e381c308de05223a9c1c5039222dc314893c8e9b1d34462818b06ca22fa225c1c70386112a3a6c0ab0e8b0ca4038436582e23f9a055c0ab06c91cd606380e5019e23542d488ae86cb01a44348055038e150c0f881c906ca235c1b5830108260cb435186a70d1e18bc48c88c900763abc00f82c3004a236c45f815f19d90d9619483650076232404288e3118a062c0c988bf17a6237a1b2c06910d20c8c0f181f10166015419481c70392007c01288bf014a2abc39a88d511b60e647388365119202144718197099e3bca1b2c1c305861d140cb81cf11be412c46340ab80d201540e381c920661d3401d801f004a02ac436818b10dd02ae55780aa82770be4161904c815701a40f881e300aa071c0e4874d0076007c0558025063e070c3a980a70f4e0be441a8735085622d447982c30eb60d943a2905702761cda479c93f0732035c69a8cad0606253a45ac2f9038e072400f81ef08c60a7449f82bb073234d46b64735804a07bc0f181c3092a06040af8735053a1cda41ac8f30732035c2158d35195a0c0c47e47a780aa071c0e4874d0076007c053806903e2078c05580250a8214cc0f781c30f4e060423988350e6a40ec47d473582be1cd409e873a906b1d3401d87a700aa071c0e4801f004a23dc0cb894c8f4f1d4c03481f103c601540e381c90e9a00ec00f80ab004a0c7c2a0853d03861b141618eaf0856029c3ac83650e8a0fbc82b873709b239c409b88f28ea701540e381c90e9a00ec00f8025065224f447a80d7014201646eb863b000218bc677902b009a243c0af89430d8a412c4a4800312891d3602a81c703921d343a98cb901ae02846eb863b0c7a009c000862f19de336c00f804d004a23ac815815f120a247c3d38ea712451e9e194830300063934490904b12391d4e723874d80d2394c438473385f634d2394c0cb1d411c0e3d380cb000236ba37dc1ab064a133c2854669838e07246a2466781ea18a61d280c48baf0f1c2d445d180ea196a2d4c39f1e79096e0b984651012096c008459b85f6369c2df84e88aff1714404455180760c7c02a85508ad3057c02645519f523b1c76c45018cce01320b7c03b063e3d640b2816f1216415a262c61f0c3615fc2eb81fc87c70b4c15143cd85861a82016c02d1ce1000e7e5800282a7054c03e4365863e0f347d4422388ea12846f382be805b0dac29d8e3480073eb4042802d0006028406b8cb90c7618bc6778193174a080e1a98df080070c7c050800309b613cc034805501ae32e431d863d0c5e33bc66d8f17015a088c1cc8e7106ca049409480f504d633540d283af1bae01346f88f43040615445ad8511032e1e242b581990c510ebe224848c86cb000c03480ad075e028426d8cd5036a0d942888b5a875f028406b8cb90c7a336c31d862f01ea048c141804d02b60df603281b8844713cc05080d7197218f466d863b19de1a74317863f0da600ec18f8f59009a37c47a1815b069a072c11182bf0a6e0df409280f519aa314c0088ef086fb132c20483af0a22065c270841716c5088e27984db00d2088c056835b05660df45ad85110f1212841c4437d863e0df466a81b506ca14441d7c417183d0df626d84f300aa025c1b5853b0a7e0d1c26c8e70844700ec18f806900aa3ea415d8ec71922007c012822306d607a40fc81811ada12342978587094a2d6a111c5310a7e0d0408bc4731bf1000e0428069092a000c4e280d705860c7c65c8fa90c7618f41ad8cef0d3a1aec11189d101460d4c2118087070e0ee42d485a5032e045a111c069010a271416186a11375054e29d84d88007000c042802d83262e62015cfdf07a5000e65c863d19b6035c05084db09e60b0c7ac831f00763ea4001830d044600ac09280f500ce415c37d883503320d9c012846b1b1e1a1c7998152805701a405682d500760c7c16182bb08fe12147d48cb90c7a336c31d8cef0c5e035c05084db005610b403480ad014200b445a872901e603bc147810b06cb1d4c08f8732805710b401542238142035c65c863d19b6000c18682d500760c7c16182bb08fe13cc02a851306ca049407a86fb06fa3a3c111437d89b60bdc1cc8703207e0bba1b2c069015a00ec18f82c3057611fc2428fa9197218f466d863b19de18bc06b80a109b600ac01684230447064c5d2402d8812028402a83991ce20df405080870106072c039800100ea01142cd815b044610142e884d88057102418f82c31f5200ec648892b184a108c60a802b1572327c07a811f00ce06d43a6402b85ee00ec18f82c3057611fc2428fa91eb201541b2400380760c7c16182bb08ea035c65c863b19de3c5c31e8cdb0c5e18dc31f86d90142125426580691bae01346f88003005a00ac33f80ad07c60ebc3af43e38996049407a8067033614042b481970cd10ebe28980d7058601a4056872500760c7c15d84851f523d6465c863f0db2132c20483af07c60d9c1be8c1d01de249c262437d869a0df21f1c34d0076)))) (q (q (ReplayFast.packedGroup 6 0x1cc02b839f018a007c6ff844d05de2dfc18f805101fe29125a5cdc11ac12cfe59f8aff014e10ac5208e431bde0cb4522805106062fcc0d58cd501ea042c0698fd6967f36c457f4afd8ac20d6254ec0a51c8529065e58e5315fd28965578bde93ab00cc2e983210a1a141c0cd84751b150cae182832a937f0c1c0178413153901460288687137e29041828e4f15f926fe03489be82f30b1401a817908d6331c23ecf131d6a0b6c23e49bf937e32e457e49bf80a21a1c4df8b3f13aa2d2c68a86a5144a2f9c02886871b1a0b0c5f28e6317a62fa24a6c48712991bce16186f2967f04b45e44add8d8a002c45e4aab8a7e11ca488c50718be343a028c05117ba2bf403789bf1c9618ec317806d1b6a2902487c53f0a5e0d62325c033195d01460288afc81930b3474940c3969a3d02028c0a301862aac0368a4101ee044c06480ed0e3e02b402887948187192c4df80c3179200bc6eb8afc8c97015c1cf864b1ce20bcc488890f00460b3c1518e2d17ce28960c98b8e8c97030c5e48319062e29045f48a2517ca3b2434c864b1bee2e3a512c2e515fa0bcc16680a3144a2f9c6d08463015a37e427383d101ae1c92512cb53032e2d2a061c0c305820bcc1898a250572002c40383c706792896512800b007a382c4034a2599220bcc02b839f06260bbc1608add018a1674512836b03ea08c2512c90f12221674512802516960c4c15d8341167e065c5f34b3f8b3a133c09d823103e60eba56ec2c105e60c4c04b8e0d004a2d2c4eac18b171d030e1798057073e0c4c1778911121e2b744ea80c3002a2cfa4eac39f121e244456e82f300ae0c4c177859d046207d44ea8b5b167f01ec64882bf08920cec6f94add873e2b7459f80c295bb0c4c56e801500f60dac15c4b3f86262b745b282f3167d2d6e00a803b16b52d9656e8eaf057200545adcfeb18ed2cfe1cf8d6719220f6c6928c7695bb00f403c82b9012e31da049c2f300ae0e7c18982ef0582024c2ce8a25001e36fc63b4a2585820bcc15288070ac211147154093873e0304061800f002a024c70649a1856e0ddc6b3480b903a219440544fb992e3a52184cec91a7e144423c84cb061213ea432c863052220864318864903b20841488863103920862f885f90bda2082432c60310c9218e30385f510c520762f885eb1039218e2ff886289ff07c42a1836a824f105c27f411f9b2a0394813406b823e2ddc59f8a2515ba03fc03581271b5a2682093c12700de2d925acc02f12322d3634c86351a3d140e2818157075d1af635e8cdf1c952afe78982c5006a14d41d44a9d9b3e0cb23bdcc9d0ef63e923cbcceb17e913c606b8fd68657104c1968e211a75047e278832b023e2a7455f863718ae01ac59f8a2515ba2f543cb4b3f80da0caa3ccc4d305ca00d4784894906820ae2195cb65024f2afc68a86a500d60cb42158adc823f047c0938b6e823f047c1958b64824f049c5c8411f823e289459f8abf0c6e315c74687991b722e023cccd6b0f2f01bc4d0411f823e2d6c0938b6f06572b7455f8d150d4a01ac7144127957e3454352806b1d1a3f44218843315ba2d945c18db906562e0208fc127167e2d6455f8d150d4a18f466d863b19de01ac7468b4d15ba01b40348b6513421e643cb811f06591e660358e8316dd1e5e06c8323074a015c0508129081210143bb80c5002a01cc77d8db905de3e34269834d0ab61782093cadd024e2d340718abf0c7a336c0368f0716c9049e56e8b3f16b22afc31e8cdb1d1a035c5f78b6f0b8a3f440758e17160610243cc8b8317d6049c2ff879697df2afc5ad863d19b610940348ed113412d661d28057157e18dc62b80f5021628940358e8d00c238140cf8b591a6a2e025bfc3a500ae3b9a55fccb915b926ee7168e70924f002c01f8d6d054923e6085840491bf33dc49342fd8b7639aa035c8df00d628941878b77060a2d9417e82d51d1a0cf420484311d2123de21a8e9291bf01ac512830b16b20c141608b6480d701ac27843a99e26351c784406b80aa3a3456e83a916b20c1c17f830916ee2d945c0806b13422f5c46f8b6e87532afc5bb830116ca0c345c080551d1a34d42678add11f223dc4dd8a9d073e0e9c1d48b6f01be392c31e86bb1b3a168c6be84e6957f2afc5c0830316b701b45b24abf80aa0bf474684cf1a6a2afc0d58cd4957f01941fe850c93772fd40658c550cc201ac67f89a08ab70bec2ad47ab81ee3812256c30f06ba12b474a47a58aae378a3d1c46f1cdd08fe11f87ab0f4608ec3d247ab848608f43d5460b9376182c40a85f910a527567c3827918ed182e2fb860b104526ee30386050be220624a6c4d1089d25266be8f12928b20fc2918bee92570e646a98c9b0d09249e17b8e6487e30fdc1f882ee924711bc012814492430bec2dc8e6a86930d2404a807c920b155c2c249039cba0ac2225c02502e6112a47ec03b063e0aea47dc30519c523ce1908ce491d305cc232801091bf133c73248c780aa071c0e48ed6918b133c17d8e64917b0be4231886f85860a922d4c2f908c6139a055c0ab0b5222d4437888106ca240a437c193032e21bc1b288e8916b0ca40218070912f07140e48f9489bb07140e488bd0c52251205cc0b90d463c0a1dac6b7060a109406683951da61a0426e83b48e9b032478345a98e9a02ac2d48329200601c444b83650316) (q (ReplayFast.packedGroup 6 0x1614204849d1122235401480bd115e0e5474740bd912207b40f881c5039202f41d280c7018a016407a83f50c6e353462b8e0711c5127620481c50392029c24e889f115a037c725865b0c7a336c35d812501ea128c7af87fb1f8a223a251c6030bfe1e2a24ec0a70812011424e80c701961e9c45b449d814e10241ef849d01ea0fd40928d4d0cc2250462b8ece893b1d4c07b872e808b00a41ef80df1c9618ec31e862f19b60114092815b01ea03dc2638463032e137212ec06d05e207bc0f681e303e207140e488a510fa097418982c1067a102446d849d12861fbc49f80df1c96029c31e8cdb024a03d407b86291175127646d87351789097603681e303de07c40f6887d123e229446d825d122636d45b7893e84bb236c1b08942839b07140e483a50399071e0b480ab125e112c5f241c3871e10343fd41819cf618ec67780d180ea03420b4c4a300e20bc424a85410a6607bc2a18169091e0c4c16081810026003415c8807093a13fa0c0c541092a07bc0b4848f06260bc4160833d0a6e14cc0f1858703860ae466184ff07de009469a818108e612920e1c541092a07bc0b4848f06260bc4160833d0a6e14cc2a1800b100e0a940e184731a6a0eec1ac41c3838e150424a81ef02d2123c005880706260bc4160833d0a6e14f429981ed0a8606dc38a81c30bc610dc1ac41c385e20cf429981e3092a161c67181c503863eac1e383c504ba08fc405883e8e2f227c46a8877178a24f238ac53305e2150c24ec7ef06b105a629981e3092a161c17885410a7a07bc24e831305821d9c15b82bb067a06cc0c084ff00260fbc0b483f305de142426c449d8a66078c24a85870e7607c405981ef0a86070c1b6804119861d740c08eeb0e7e1c5c38c849d0e291d7629981e3092a161c0f880b309321d9c39fc29906760dd239dc49503de078c0128ca103021d9a39bc029195d128e29981e3092a161c2a081ef03e201b405588cf016621cc05384a3118e123c16987610ebe12743ae44a390e612540f781e3004a0604476815f0e6e1cfc39e829d09461cea672c5790a2e1e2a650c2cf059a07bc0f18025053a06046504ce38a8614cc1ac48258eb621944124cc185e61fba650c4950a8214cc0f781e30582161c2478498993b0b3423184c0838f071c0e1802502812f9647f8aa7831623b249bc0ab126d1b16362800b0586353416f84d705460a941a084668f6311b4553479b8f661e6c25487b097bf03945f2819317bd326e63d819318e531ee06780d7150931ce06780d7152131b63e08ede98b33bfc1514c2b9406067c5704c1f9e76037c06a8bf383162a125f7c2750bc52fa68188b6897cf3f347794be581ae2baa5efc0d7163d2f760c98b3c95872b0c5ee80df151d2f7606a8ac297b30be4154465381ca3654329808697ab0e7c1e946dd85b61b725a7c41319810b7616d82dd0809216e41f805108321a1a097c12f0289216604289848f830b7c80947bf85b60aea3decfbf05720c7442f46178ade15c430b47a188ca131a3cfc49509320514635885e8f3b1e843de879d093a1e7a3dec4a90f791e863d087c1093e1efa250c2d309370bc412340bd969e02f224cc4990936216c2508858979f09c411840d186a603425e5c0e50dc92f263708e211d290e5e1cb877a895b31543308126882303fc208838f09592e4626b82ee8d8303fc1c78305084a191435286c100c23c747694b8f886a33e25c1c5a519c1270e07f8dcd1386049a5a5c5b9087d19fe1878b4a80bb315c33f805d071a3a2a5c0c0ff1a211f360198d410a321f325bbcc591b792dbe7db862a96cb0e7c5a64b5b8b0231d42a984e68cb7392c06f8cf4876b0c1407b865b00ba001c3228c570d460ed242bcb8d19220da41a380c48fc3165c2ef47df867e1f3c2a2856502911f7602a832518d91f6e16f8e548ef3086c7f14309833e0c223b8c52d18f515f6223813285b30c1c16c44a7896614221b9c7910ee20dcc3bc44a1893e1f7a24cc7db09421f7424c87e08943129c250885684ff09fc2be47db8952127425187da969b0c4c17742b59922007c15a809906dd2a9e7048aa68d63382435840b9860a02e259fcd5d07b92bfe26783211b312afe1a68492955b345471f4a4585f23c223e6ce210f9929060808bd88c2332843088d208407392c31d8cef0c5e028406b8202944b3b6c3d5478988f21e22431c0ff024d1fbe21887ed862a0cf2346c1af0fc909fe346852684db09fc6b841bd84da06f2126c5f910a9090612682410fd9090e17182e50b4108ee11d824904861fba148c75b0522218c40f49c180462afa4a4c0a70a01245617c8948903b008c162803500a51d6e2e6881c82d300943ad416582ca34ba0acc16902b124262908c2a80ef0e3c03b473581ae1cd204ac0951211233e05588ce87870f0c5e744f9861a13e20eacf7d03a918ce2cb82ee8c5b1894319444d814637321c5c0a30715024e226868715fe024c5e5806d00de29144e0836102960144316862b1a2a3edc7258bde812711343438aff00da01bc52289c101262f7c489cd0b1c95024e22686870126034e160831305e210c419e409395fe1134343891512260144036806f148a27045e280c701a6024c80e444d922a244c5208aff167e27040118035144a0bdc784834d06ae0d5421580a301ae32e4278863b01ea33bc5f88083155a) (ReplayFast.packedGroup 6 0x15429b8b0d064a0d3c544c31907821cea29bc537065202145468329010a2a245858465155e2b9c583818f1e522bda29bc329010a14dc3e8ca89161514de19480851612398c3528d1500b2016c29b80ab151e2b54573818f15ee1f440728b0705f61714581835506ae11bc81c4a8f865202145454a8d95aa2a2e0c58ae69513064c573485980d221644c84a87828a004409885650a8907063bb861c837f06fc0e08620917f159445f4a85881202ac2dc845d08da185c17d8d0307a62a0e71684ec93eb148c669410182020c3c06a8d4e93ab158468342c985923b0c7378767096a31f440e496b872a327a4a1ceb905aa3a1249fc3c7078a099a109c2c50f322dfa0ebc39f1d3d04fe109813f03ad00fe0f9803f0bcd178e68786330bc524ae17f8ea2906f04543d941e18a3e15345e4883701160782493c31305e20b0415c8927056d078613781e0923f351c152491d81be356a45cc0df11712436214842116c123b605588ec91ff10ac59348f98ade15c430c47bd85d239621c1c1f10705092601a87bc84830924120486585062192410c5f9104123d618a8b8e88b7116c6c9454788d6151a475c3171ccd06b61798b9282cb00e40b24159835a056230ac5530c291d9e167876687f70d1c1fd403f863a00fa27ec51509f913167d984c491c70c2c4ea48db863a32c246bc39b1e591e6616f8798870707a41c148658eb6219246ac0db1219233e1748f62919303847b448c78202038a45fc21303b5074610081d0917700bc6548e4a917303fc6a748b78b6a2c0a0eec56503b922ce77286a291630c8c02a88af87462e423d8c2f90f6105ae0b58e02859700d4165489f9bda0e12058c1f103c602c244ac057073e1cca447c5312059222e1b58b7f06d92206245831702af055c63f85068c2b18541d9487d9b2e1a4243cc6ad05f20a92417c579085a20ba0a3c85f1ada051a248c48f092211242ee83210a1921de48c8fe10d3121c65bb8cb890db0b0c6a648699666064c57a486781ae3d5a41ec06d010920ce1d2832311f1203604b8fb0850f09a4143480b990e13a23f7c39907b11ece6e780668f4f086c48241578a0e055c286479f85f211bc275479785f20a8a3b3c0231a311d4e1ed87c10ea519a61ce859307b514d6425884d0bfe204a175c2f71e120d541ab8f13006a0b1401182e305d60e7439a86690a6a15123aecc7517d63a923a9c45709cd1cfe1aa873b9a063dba39ac5750ae60ada38ccbdb1c6d1c5e2bc841507111c5618982c71ccd113e06b80cf01c5005e17b839b073a119c150835705c60ba4681847f089e005c15d44e59a060d546738e7089c7138c27282ee8dd3171463646ad9c122bfa340c399086624ac1e946678b2633421fdc3fb1019192e17882a08c53133c17a8b5a893f0e9405f4049805e012424f82b08c230e94811454d9c0a1ab42a4454380f63eba2a0c0eb1c8114f61b182be8a6f224c7ac88ca8a670c541d082ee8a1f0d8c21d44dd85823632244c2f518d500fe01f848905750f0619283c086870d0c1ac408d811a02ba251c09d0ca50f4616886a087930a3c30c43c1878e0f041e88cf281c72a1437483c915220be426e8a8f01c62a2c45888af1abe35d471684a289bb038c54588b1115e13745498e630d4a345402c8f6507922a44542818b031e2a0c543846f1aea38b47fe44dd81c62a2c2518a850326063c5488a870787133c76f431986ae0f0a172c2f11cde110c1d440e381c60f2454840e381c625ac5f987a31505038e299850f06262a2418c89f505ca038c54982f51abe2a3c26e8c971e81143e287833b1b1a14ce5f98a828a1f01bc4b580e315260bd473382cd05822a3c5448ebd2082056c5418e23004a11bc2ac879e81c7038c54784df899e3552071c0e300de25aa071cbd31506057c267831701c60b0454484df00da27d226fc02f17c60122071cbd300de25ac24a82f5099e01b44fa84df151a3b7c7d580ed150e2a545ad80e30af21eca26fca8302be0eb460f8d8089bb35ac54244a3955e2a32226c2f1059a0a92225c395083e0a5419686a50d6e1a0426f8f5e8793064c54241bb837609ac63081d0877b0f241de43b38436160a13ac2751a1d09c617d88c51ffe0fc212ec2931dd209c406041d18a9a09140e84099813220ca0e4c3411779071e3f08c8b09d907162d187fa82d305cc0084045808a02f603780ab11fe0d94553404582d2071c022825d08960b34436806d107a02f44758ddd117d02f6178806d112a07140e48313067a102439a88bf00b2028431b863d0a1e315c62a8cdb11ea33740928667116501160e3816900da097402282cd05e214cc2a180bd062a1fbc19e887706b210d407283531b2a0a84434888b0c7a118c35d8dfb110102f643382cd10f213fc1d980bd10e10ece1788313067a0ae4204802710d21cd4051850e817b21e4433803310d21cd42264045838e05a412e806d03e207b40228119017a128c72584230c7a1aec1a980df038a07247a783b3071a0e5406288b8894707c40f681190e6a1c5c44b84a3117234e445044a3978a223c24ec79719fd02f60f881ed0232224446b811f11aa225c30888ae808b0b34178853303c607c418a87ef067a102421a80b30b0a02f4022889111aa192c4644045808a227c5eb8898808b029c1ef8045123a0c2c71e80f501ee1d4a05ec53303c6))) (q (ReplayFast.packedGroup 6 0xaac7718e6b0df6298c2d182f901ca365431e86bb19c2296c6dc89f908423d7a2e8cad70ba22a6242ec0df15ad20de425833b10711fd602b8dc705dd1bee37d8573106d1f7e0f98c7f18bd1f460c98a328f9b148c62747cb832626ca39fc193135d1ba669b804508de34b4341817313523552357c46f1e51030617d8f20803b0e7c17b802501d63f6c63b80c108be007403d822d0fbd1a861cc82f700ae374c46f87f4869f015417b8025069d0d0e17d83428d070d546ba457b873226ea201c4d308050d1e1a383688aef148c667438b86a60e2a0a1c57b0aee050a27dc685151a03d41ad84fb1c091a067728d2683c307844d246758b8a0be41478ee30dd223e4716467183162eda096cc570d1e04b4702416d864605b40be8a9288c3168c23045dd8556177232fc7191ce1188682589968c1f1734707460d9c9e01222eece5300910f0626788f2869f0c941e0834f05a515b61e285a88ad701ec062454d8bba14322a4c38f081a33ec75b45378eee03021a7cd37069e11ac27282a888971884693442f864222ba201c3a305dd0fc6191905087c31bbc62d83dd0882066c23a885c86ff07ec0fb811119990d0e2678d788657029c3ac42ff87320c8c17742b1885e106c6244243885e106c5be4207813a331a0f0c0691451073e67788d4837b02d448784d905dd06860d58158830b0c841bf8cca810f11b41a1405d839e0d4c0518086809301743e8804900ba26140c28ad5119602ac5578105160d061602e8a8a820b008c0b886a081170fc4044c22d04850176044856b004601a41f081710a6e1cfc5e988dd00ba06140c985490d561abc019851f125611ec2a68bc9011615b41ad8e6d04de03d427981a111860ac40f086710cea0cac19083990d0a15ec341865f0806101c57a875d020a10242e685d90bba02dc0cc860d0c1e08d40de82070f950616044856b07c2008c03481710a6e1cfc5e988dd00ba0bdc17f8af106562c9c0c28e1316661a042de8a94830b2f4c02e832b164e0e6419086ab0d461abc62b868f0dde316c7028e95081210cc0cd80f506b62ccc20385230af2173430782830371017601984f300ba147c2a68e6d179224ac045847b205e064c13782ff034219d4195844b1c6101761948b1f15e20cac7878b270d460c8462b868f1c0a3a5407a835b00ba0ba425f8cb480bb1a3c74a835b18ae316c0cd832100660bfc14a832911e611040c2805c8e7f14dc055873f0f9a239447186a11662240e0c98af291c71f34372473f8156224c39f86a111bb3f1c5094537942214dc5e99058916b39fc7874537806623740558b2f0a6e22d482c86a185ee35d423783551c5a13bc2d88a868a6f3c3c3518c571bee2bba1f0cbe7011215ac3508069099e3fd41f08edf0a6e22ce0c5819515c914de26782ff06562b6c19085371dca3fbc57143e18ad601a404486a11fea133c1f0818b056222cc57543e195b23c3c19583e10d4523660ca8a068fc716cc73546a180d21f8c3508ff28fc71f8c03546a183163d243e68af28ad70ca4038804901122364544897f032e263c43580ab106d0226044890305a2368403488e308d61a8470082db05be15ac39f8ee50d463c3c817456b942615ac58f48e391c6240a459cf0f064222ca481c0490112240c544cbd3137f3f544c74903809226040248859831625fa2b5c8b31e1d022646c82d100920ca442c808911c61a84557902e81130b446d083291426238c3508af1163e15ac04448e39b422f9a46cc0490652216403844c38ae615bc261449f874a3c1424f47e395c21f34501473f955e2832372caaf16411b860ca80508ad7315c3518f0e8a6f133c47143e19dca0c8456d42338b3e08ca1e0cd3705ee0c9402a82a50546117c1e083190e7d0ac61958aec82b315cc7dc4049809204d40ac8be700860ca403883e1009204d4544802f0df611d415886990c6a31bc7a443e180922a2481a90411e8d05660248ef509be010c1948071009214dc81a412d87c239f2044cb31010a37dc50940499512012409690491a461522024c159025a2a240218329009234b459686e5018e0bfc578818f0126348c197832d0a4610245998f8f0b7a0a3c2ac8266809305640968a8905fe010c19480890ad61b845e98b1f00923a0a370ca89005e0ca4021812d02b215ac5e588b48ad71f8c596408982b204b4544808917a62cb45ef86e4811304b4544802f116a2f2c37086a70c5e1a8c62b89030ad60bfc19488d9165e02140448a10916b2c7472f8b2080931a8c353868f0c5e012225fcdd1080d0566021832900e22a24096806b005e397c57088c1015620dc5f3412d80860ca445a812d00e22f4c0b98a8902b206ac19289bf097e14840cc88691f9e3bda25fc46b02e6240c23a8199097e3f4c77b49bf88d605cc70c80ab137e2c9c0b486c90372019c108890a825b22d4021832900e22a2429b8af3025a064c598412d91ca02ac3cf8d751c5a04b46ca8b20916b22d429b8ae109be2f9a54ac18f01252a4e48587b2952301fc2e44a8f87360d543fa4a8d8732394241bc2f918d639ac02a81ab064a1bec3ee86ad0b2631fc6be81f903ce07cc1d3883695132a3401288cb008602ac19480ad155e029458382f71a6e2a3c169905d0dfe0a8c22f807106aa14dc586832515112a3e021832900e200942358ea506aa34dc17b88cb0156) (q (ReplayFast.packedGroup 6 0x1be205cc23b04821fcc11e87fe810f1d6c4128291104217f4411401397a6004a03bc26504c6084411440198b3e08c2009c08701720064009808716c201dc5aa831d11e223b426782f918d63b8c73587f516d6168c54c80d5072a24343fd404f850239a200cc013010e2d84343804f1336006439b8a1e8033021c00980e9009e266c03b8b55007606ac3f28ad701ea016431e8cdb11922dac7a58cfd16c5004e043854300260f0c04390428027021c0278ff7010e0c742678379008a06540c58687025a040417c8c6b0fc61ab47048d7d0032004c1b18d0d05320d2a080c4cf06f2011417c8c6b0fea2a845d28a31174e00a4080412d863a06ac66a8e0f07fa0a0471d811b85f239aa043c07707822b74043831d05f602ac2678379124239ac63585bf0b6204b422e8d7d0236340c1aa8019001a31641a582b318be19ca1e0c577010d046e18e82fb099e046c69a412d8786133c462839907820f9c00c846d08ba3b8409685b11f0115de1e1853687cf0f044628019063a133c1bc8e0f0a161764243846d02590f06462801b00320c74267837905f6139c2df85b1129a04b61cc854506c60d541a5411b8736366c2368d86810f013c03b8087078226644ce811b133e10341c7812d116a255208dc2f9099e046c6a4895512da107c74b86a51a2a39ea1e0c087155e0f0451084cf05f22a744868b751dc62cf40c78b488783021c55783c120662b621e0caaf010e2db403b8b5700b6162c0d58f4b19aa2dd456c810b13ea15dc54d4087809e2abc0438ff082370c741f34087810e016c0278070810f046c5578087200e0f7c18e84cf00aa06ac66a8e0f01ea17346cc838d169e0c04649832c82372abc04384cf0ba20c14014860f02be3afc6378d811682148c315862f032a315c35388fb1d2e066c08d862307822c8a311cc3900a20be4771460f95ba3a6458e45d1955e021c2c585d1169e0ff42158a0c8ba3057c2e8900707fb0c7426780550356335470783fd1b31174653281ab19aa2c6c07a80d71291162e18e82f915ba299c61983e783561f7466a83fd1c1d0e1610f8754847f32f4725413f86b60f9a096c3010356335409686c30d522102043c08700ee062c5cd4087810e133c1928055027e012421280df1b3216a41c681c4827f02ac37d4087809e01dc2678aaf138e293404384df1809021e17c808681e300a445c40879d7e148c0ca8c0b1dc62f1a027c069009e021c05cc3c32035013e04380b91ce6013c035892f0b15013e1c2804f017a1742027c0b905f23c241628e730cae03c409f8769009e1e6a09fc0870d0e02e418e82c50e6a00d468682f91e2611747848023103a04fc0db80bd1cd608fc2ca89d4870b02e418e84cf070916ae0518652870b015c01a82f90d8e0e146cc458b8ba2410a1cbc6630cc2196462b8e88870b3c4c16287351b8d021e04383c3070a0e5c46c8a02870b0e5c1c245778196387a1cbc0b9010e02ac2e880d7112a0bac1cb8732870b0e1405c8087112a0f0c22788c5112a0e5e16280ed0e150e1605c8087112a038c7398385164a09bc1cb43858172021c44a80e3089e0bec02c86371a2a1bdc3528e970aee3c4c5428b2a856b401c510408781561744043415581460e12043c2b50172021c055842b063a00d426782f900463c2478982c516fe117468687350cae03c44ea88790e2211042d58e6a810f02e40438aa902a90ad605585d1056a02e4055831d099e0be401182c516fe1cd443c86570b150ad605582b50ba302e418e803505f23c2478982c508ba343439a87e313a90ad64598ad915b62b4c0748aad00b1021e18e84cf05f23c2478980871b31055618e803500460b146628d0d02aa0ad42c5c2c501560c7426783790b1603c4385458b85f21fd4789454380ee174205cc0770a86162c1e180b90ba22d5205cc0490172062c5518f25145d02e650e8a9701722d5a2c5c0770a6d152e17c8db88a87152c03b858b0a8517460c58b988b170f0c02b80770b160e9457f458b83162e6c08f8b9c8a6f14dc5a2818f1671152e03b85370a8728745aa8f0b15a914de0c58195171505ee2bc8760827f05ec09f8da517b112ae1168260884308b412f407797a6133c2108edf09be01da210c5dd203509d666d812684df03fc463415d806605720dfc2e304ea14320b0ca5d0af2298a04cc09906dd04b619280f500ca183c1f540778bba01dc09689d11bba2c3a0aec6cb1afd04b603b85dd00d229642678b0f0066177465c88710c6e368c60a410385a61e5a03bc5dd17a601dc7a2806a80ef10845e984ab1b2a18dc17c8103064201da081c4cf1dc901de6ca863d0d7618ec31780e50bba14dc03b8db72086133c7718e6b13b6168c67040779b2a337c03b8637122e0c2c01980e51a9e040c1c78c5718b609bc31d862f052a06fc2ee899b11de319c59f812d02c2057423b87fb1d0a188c2a5858b0d6514de2ee89d31b6e2d8a255c42117a600cc18585dd09563d9c2e880590c6e3fe462b84cf1b4622ba255c421008a00cc18580e51b2a353c31b80f5023e0be46dc85dd125a315c62d819b0d1e008c26783dd1dca11d41718509095603cc29b44ab85f236e42678ee30fc631ac255867d1afa11742a148af806617746de87ab157110862ee84210d0e2f4c46185dd115d230e02282ab0df522be0ca8a1e8843011417c84cf0bba) (ReplayFast.packedGroup 6 0x3c521c2c31d1f0903c618780f086fb02941bdc0a3131d0d16206841b163d0b6665f8a2e85971b1446d428186f620aa130c035068a0d04124801e84af246434c863518cd094616d8f08849b010400f424b9ade098211cc531155508860528780843f198c332864f0c5e37c206cc0d90e4108561688215103a086c63e82cb1f7e0b6c2588e008437008c78482a705b6350c6624215806a0b4425c84b70f7e3802029c215117e014a0dbc0ad0f0105de369862f19de13841a68df0827b02d42fa411d8caa0eda074c0451a6e0882008c41501d2004408e84f920961a1c02280130bd20944231849509b604f42e78845043e17cc7ce86eb0b3104f60098939036d03a62f48cbb0022047423180130bd20944274821b0b9e05dc80d8463108a213c24a85e909b6087c2f9825904ae03a43fe813d10ba2d8210fcef91b2220643fe880f0a9e04f433d86bf08a905de23185e911d216440bb82570be5086e0098c1b1aaa13240098da113b20be416c8c010a8e2fa20e3c5cf0435047608e8011043e071c2e784150b8a1a1c2df8013008a0df428b89310442403a0e3c045002624e42e286870b7e071c110c2f908de1a0c6d3421f802617a411085cf0472145c10f42398442173c00985e9023a322c2d18011182e103c589871d01be40f45d44221802604740088c1b0c1e0e3c0098c1b0b46201458b41c7832a2da208ec013023a173c0e3821b882a0df20e3c1c7023a011400882f90a2e24c410d41c7823a173c2f48013038e087e65d837c838f04742e780110026145c60b840f05f217a40e384e9049a215423685fd0766214a10dca8305f204866418f4c823b004400984e908de2fa2080c01702760c7c4dd4011883202ac2f48013020204746d0846304a210fc008884f0b9e1774274812100e211d40dbc59b0d062e52008c5e9023a10fc0098251020213e428d821b0be606dc0088b948437118c2f48177172904862f48280823b10642f48013023a04842e7843f06f9048608e81010bd2004c10d8c8b087e1064090821f109617cc0db87d5002220c43fc81370af201aa008c46f1aea19e4008421f8b7e17a42c041218832168c05585e9024217cc0db85910faa20c43fc813716a22dcc1258548824314bc64685a30ade32242a98c8f0c2a15143fc8221102616543c0880104722c040908be08437004c08e84190bd210fc2f4837d070a17341f3821b043d047608085e90026146c291811d128914d623684e689f3118c274437d8bd2213c7c48c8b06f90e162f4853506fb179414842818b222e52128c7e1191616a2126c281049a205a08ec18f177d040620c85e90026047408085cf087e13e2080c11d05f217a400981c70832040421f85de8203177408e82f90bd2004c0e38419087a1c6c0808d5509921b5460482c31059040620c85e902020a340da81b70fce1f5410f83e704ae09443fc8e23100204dc0c18b42843f0ecc647846d09d1040620c884f0bd2204c29a81010bde17042a68c851912160c3ea87f9044204dc3c08ae116e604860908548823b17a4009851b0a4604748258b2f12a215846ed8acc823b17a421e851b05f2004c0e3841906fa0a0c30185f9020221542c48c65194a087c3c381b9023a0e1403287c886fb17a421e82f90026071c29c85230a3610642c485f71aaa118c27480d706fa096477c80e886fb17042f481010f5a0e142b7858504aa087c1be88ce8bef047c61e4589823e2c8229cc5e9087a146c00985f705f217a40e385dd0c1614e423184e904b23be47b380e88a73148c28d80ab05f217a4561858912a22b3460880e90e0609644f6853909d9182e28d82f90bd2071c20c81010502205c2e0858118ca364423181e903ca3ccc3f88811022a04f43e280f9153d17de00986e4870b31940d883848ac301142b045df8b8a3d6c17d85e907a60f9c3d385348ac30bec2e280c101d63b7c27488d70ac236a22ccc803047a1ff227cc5e90bee213c1418c8b1dda0a4440581b888eb3d6449243ed8fc2177c2cc82ee827f0c7c01d85cf06021064351813f09f21a6c0cd847519aa0fb415f460980b2028467a45fb887e391216bccab1d6d04fe18f803b0a36106418685cf0d561a8c27c86d90d3611d469582bf05ae04fa2fbc84f1f12204a2c8cd750f3e16446ac45f38c1604042f986090bf621822f9c1010c16207c2f9881a81d303a430285f70f85183e60d840f184508be23784e880330064117805705dd17962f285df03ca14b42c1454d97d635d20d7c325035e1532300cf591bb10e2e1718910837f0ba40df436588460e2a082c36502090ac61588f528a8731d42a142818c060a02108c571042117d62ba89d48be318a4009438386360e0a1d0c3a11bc1174647c905289fb0c0c27e45cb888622020ddc201037512460f98490802f0b0c00b4271886609c2172c2e51d8514e6162879882ef36446328177002114be29785390b9516360248b048b170da41ba4577861e29021f3c84b07ce21322a1cc890f26004229ac84f109a17bc40943818e261c341c086f887fb003c7bb43e78bd6213a1e0c349003d0a4629a829110a2181c40b42918c0618042fe8814850317b4300881884fb042434642658aea3d42120c341057d08ee140827d0a1908462ae858c825b362405f41018c161b3c42585f5102503a63dc85f10f750356389870f06f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb541318cd501ea099e21583b684cb41240c987291549098e3bd80e28487064c51b4225832e01aa0ebc193176505be3aa80ec82d340a4024402d955e00b407d804902d20ca437485dd02de40a45ae81d7182105be2ee853682d301242ee813302d240a4609903b182105a617b846b048e0d340538cb901ae375c20d863a82a7304c0cb8b5c826717744c1412f86ba227a07dcf3f0c1900b63a28aaf008a04bc099815301f600b47ac80e902de08940b48585056108961808c4516f62ca40ebc0a51972345c2b4416f80aa00ec18f8f5901d205bc181816908121614121812185ee171409041698652015401d831f1eb205bc0b48561087e16640eb422399aa07e4112416f85ee0d5c1aa8e2d1b3639c422e810f877e0992016c10f05ee3d6418f803b00aa159419686a50d4e34543178059018e02940b78eb1009a00940ad855119360e7c00e8e71020e00b415f885f0892051426c82990cd105be0878565065a1a9468a8cb917cd043e1818f9081f7054c17b8f59063e01541cc8e7101f6100c2688e2d04b6156c07a810f0216076c2f08401081205a416a877b076e038a0b4c3d7065903ee18f8055073239c401d816902de312c21580a7015a32e427880fb0c7603d42dd862f0d3a33542198d010a06088a0b7d02902d33d645988b2d15e205a4731816f0d4a063c68a809300b2326c085801c83b70e640ed425b863e01541cc8e711eb200ec66a8503057e0d8c3d8859a83b70d8c1fa8d9b0b7e0f4a0b4cadf0bde2cb20a9c2f71eb20c7c02a82c3079a005c08088fd1d5e39c423f815309b214ec29685930b3a0dac0f4809703b633540da825f0172024a0b2c7650e8213dc3af4153863e01547ac80171ce20b0c47e847f090a3abc08083cd05ee0d9c05280ad09b2164c2cb816502a62cc4627842b01f61d8c2f6876482a702940a98be682cb10cc14584c482a70c0c3b2815300ca035c3a0805909ee19020a9c31f19ae1d7c09fc51b17862e1a099c12f008a096c099813f120640cc81d8c44827f136c1948303000614540c98b9715da0664209813f1dee3cd443485bd051e031c13382630ab235bc30c413389b60c7c01d8055073239c4099802502d2043408583c102ca0afc42f844902a6007a0b2c10b1a6e00941cc82f71eb20c7c01d805506c60fd41598349065605947cc829912161cec79980ec82d304cc1fc816f063e01541cc8e7109b60bdc7ac803b19aa06940d381b50a060e0c15f81fd120602b40b4801d01ae006402c80c50c7601cc1fe8cef076505a669b8025073239c417b83491f3213642c9859702d216047c9808701da035c3ce8c4c87f30ca400183fb0216038c1fc8b9687f70ca4001816f063e0e647ac8cd5033613f468a80590326066477b801d18f500b61fd802c86570bdc3e7859307a5096e1e6813382663f0a0b4c28b0ba104ce26d832900062f9a097cf59008a17f40b48f55065613e45a7825b065a009423786a51a2a01647b3886702663ccc08481071a3a1bd4097425b9eaa2d3c19686a51a2a0164291818b04b62eda291c0d715b113e661f8b1f18760cfc28c80fa865713e41618eaf02d20ca458f833f16e23c6c63e8439065505a67ac831f0076015429e816f02d2148c3078c3e8a47009417c84030a45183e1818e4f163d14f629e85e50606096c7278ad884b7182c053825b2009182e0c58aea8a7b13e45b845239aea11bc4918a8710be14f227cc2c31d5e148c27c81b319a917f62ef83290bef000c8174537a09614da2f7c0a504b517a681a8ae08bcb19c45b945df83262eda2e0c2f7117a04ec0068e2d05dd15d60cb819916a10af62ba82bc8b7714643e645a994fa146c53f44198c7210622cfca7d0a3229da2b0c5b90b0a0bdc2748f2b09da3d6c2b083db0b33031c65645618ac238b22cacb6d03162ec22c8c15b03710b8e2e28675087e0be41718e388b1316ec1314585881216e45428d7b0c2e38b47fd42438652090c0ca885a84cb13bc79782651b51160e1ed86dd04ca340a2b2c41311fd0f5e3528d1508310b8e17c83d907ae0b8c38c856185321cd220cc44f00b10cfe1a28c348487090c571841915b5075619f81d48447088c3bf454f832626aa1bdc98f06f613c22a6cee30cd611b46d4454992ca065c4aa453998ae067c76e8a3e8a5f1cd426042518b3a0942099c31f00763d6402a8cd5034a14bc29f8e7911fa0afc29f853119220d040968faf1aea095409984e9053a007a297c2f9202e130617c846d0981148e1618eaf012e23f42428f59027613e41a0817d12160daa27cc2c30276118c263c7a5098d0066118859d0031130e32a8eb2898336a43fa445b97be01620b4c54705be116c23581730586130c78d82db02d21b2405a82b90aca341a165c4c1063a0b0c39a82ca89830c84161886d09021cd41b383630d8a141c62f85d918a2119c26042cb85861bcc16544b18a3e107a245c2c3090211ac0b984c088eb3acc32a8bf088ab29540098a5284b7398c70d856884a7096c12942518b3e0bba0e4c2c5006a33147df81c904a10f9e18083e6883f0d4c20f89428837000432843c185723b1c1e0426185f2008c6d082c51e123c4c01a846d06b20d0413082e70571103e760848b121e0aa21f3c30520210ede05384f0857b15cc15e41ef85ce110c66241c1979e0702020c1f103de010466143b38396) (q (ReplayFast.packedGroup 6 0x119c21580a3038613c455a824981ea03ac1168f7082a700b407d808d0bba01a424a815302e2081c02482159e162952106c5dd011a03ec016820d042a086e1e88171040e304210ac08d042a15d40494215811a08540ca8b84842b02342ba420d811a177401680fb092a054c0b88207182606645e6420785ee3c24789881d08be023a0a9c495011a00b407d813f02a507be09f8c1082d30bdc74d8e2d09dd02360468169015702ac01680fb05ee050616280351e120af47168355122a16c4276408f858a008c0f7808f1dfa02440f3848d0391023e01a8fbf057235b4173820c811b05a401680fb05ee008c16280351e123c4c047808d005a0f44779802d07a23f32047c02d01f60bdc7848f13058a00d4011808f011b04fc0b88dc303de02342b1814083df3b1c70a8248811b07bc173831b18fa09240ba808c83df00d415c8ec702ea3bf209fc2f71e2627040f783a8811f389428a802d01f60f4405e813f011e0bdc7898f0906aa0b1401a82bd08ce16b401183d100a611641ab828f0ba208547c783c9078e092a0f0c5ad051e03ac25541c397e23c640f0416b88d6346a07dc16b155e03ea0d8c5dd08a905e60928027040d05ae01681b1038605ac58f8d77200105ae0e1802d02d606c419481791aee096c0168d771b4216546d883330a322ecc0e7c18b00d505e60e1802d00d205ac1f381b1187e0cfc0bc8c3b0a323b2a0bcc02d02f22dc20e1c16b005a06c40e18273005a01a40e78a451aee0d345248bbb03162dea0e7c0df058a29f46238a49069a3c2416d867e838705ac0e181cf005a29141a68d771d0e2b6c0c58aec839f070c016806902d60f9c0d88a13164e0d140e78b2d0a320cc4351853915e1073e01681791de5070e016806902d60f9c0e1802d148a0d346bb8da11492408428c806b03162ee20e1c02d00d205ac1f381b10386073c2cf9020839f00b403483e720421464621891d0d81070e06f8425005a01a40b583e7036200d4162832902f205fc663809d1fca29c47259021038618f42d485a319b61aec09486ed05060d3410d84390c3d05ae01681b1065205ac0e78c3f1aee096e5b9818b04b5073e0b5802d0362073c139cb311aee17a20e7c02d04c200b403481b102d63f9453e416b851605ac01681b104c22dc20b5c28b036205ac20f85191e9200b46d08ef282d700b4162803506360ae41b38cc5039e12d46638273005a0b1401a831b198a0c0c81081cf096a331c231802d06360b1401a82b906ce01a40d880ab02d604fa0e7c31b005a00d4162802319660b8416b8ec7003e392c03981cf0c750b5e1628eb5006a0c6c15c817f098d09ce7bc8d6c841b079c04641b184e6177c13981b1205e14541068193176109ce0d8827312063f0c016817903262eec5df851f05ad09ce13981b107ce0b8c180840d03262bb2180c5151d710b8e28a9020856700d4162847c83630a2c1598fc282d702bc18d8cc5090a0b1401a82b906ce0af40f281b102d50ace159819705162f72159c2b309b60a2c5f342b38a2a0c0c810428b805a0b1401a831b05720d9c66280ab02e2370c05a844308d63de424640b5858a00d418d82b906c60af40118eb5016a2a1a139c0690059085e10b81fc84cf0e64190837f08662a3434285d306ce0d8c0888ed504e6186a132c0011e29096e5da8013176d04060cb8998805b2abc016810104b60ca413382650dd217744d5818b1331099e2ee854e84cb17744e6425b8bba271a0f0c0f70e9904060168329008a040400987450356335407a825b059606ac66a80f503c2147c7668fd484b7263c215837a83c320d44c641db8632091a090c9b3032627aa080c045155e00b4132828b04ce0c047ac80e9020207840c589b682033d6418f80e900aa0ca418181010566265c2e287191ce238b409084091959040602a8f5902020c7c17b839905c6096c2018e711c5a134402c855b03b6345471787bc8603099c180832d12c50c061e6862084cf099c4f78303209d099e194830104ce147c196832f1d9a2642197c32900063f52196c9671e62254a180c3cd0a920c04195c19703c10c061e683290006402a171c2f72032035c227886b16fe38b406042b3818e0b8c80c428b80b61d12140c193136d099e4f6896300062632132c2650652004c39f89e084cb278c1818e4f131101fe1ab807f07b5098e0af873c819f20e4140875e805b00b43a281ab019e012421580a71bae3a7427840cf86520114557802d0e8a06ac0098cd501ea099406782630602099c59342638652004c0d58cd5019e159419686a51a2a016463980d7018e3d6401d832500aa004c58f82f7073e39c47588be709aa34dc27285831f3e0f52067c0f50216098c727832900263d6402a80e3163e0bdc46f842f15e2062c56f87cf06c6033c5468cad08522cca132c02d0e8a06ac66a80f50de22abc145832b04ca0c04159851f03263b3457642b384ce2c92132cf590de200ec19280550652011413282b30a3e065c197819903261a9468a86d100b2031c65c839f1ce2135426482f715a23bdc69b84e50b063e7c27042b39c9e4122132c6f10652004c159826486570ca40098b4f0656147c19a86a51a2a116a195c6f103ad0a2e0d58cd501ea0ca4009810b05160acc131c2d504ce098a159c51f065e1a9468a82b199360162145c1ab19aa042c07a86f104ca) (ReplayFast.packedGroup 6 0x14e2003ce810d6a1ae451f8cef000e020a00bc139002e01bc2b4860b0316167e39b89808b0b1cdc4c7456980de2b6439b897e84db1874136861e8ac70294321412f92320d4c052840b025d153617c854c827315a40f740e18a2e15e409c40178ac603842c280ad008a402c00b818b032a065c578904b15c9005e05282cd19820bcc27988c115b62d6456a8313002e3c442e08ae315be167628985218b9e14822ccc18b065916160708581209614522c0c5810b0916560c584248b0b13f421540e18ac603847a385850ac6038418884f30b2a16640c59041014a190c0cd8195015a2b942e28edf15ce3cac16080d31e221f840b24599a01203822cac5630ad203822c2c5631dea03822c1c18b060516060c58575832e1092070c31109e625fc05280e10c85158e2b1806f0ad3062c1754565832a13122b1c06f03dd15867ec8ec88aa30bd40094549862e004a06cc0a301b114f64ca8309133114e601289270582201c1b18afd1a2514de18982bb1342002c403452d885a3cda294c3130582344c0128927100e117c1a0836b06ef07e42468376810f318c04380b9107d149e81f8cd88a4b10dc2e14523859a118c32545218e0e0fb43c7451f88621fba0b0cec9192e37da016c02d02c1146e0168e5a8a3300b45f4427f805a09fa28ac02d203513f60168ef089f300b47b044f7805a21ca278c02d126513be0168c2c89db00b461444e1805a21d2264c02d1269131e0168928898b00b434344bf805a2c5a258c02d119912be01688d0895700b449d44a3805a24e2248c02d11a511fe016889c88fb00b4293445b805a14a222ac02d0a49110e0168c26885f00b44eb442b805a2d9a214c02d17fd10960168baa884300b4610441f805a30ba20dc02d1629104e0168c18881b00b460b4405805a3072200c02d18290fee0168c2487f300b458843f5805a274a1f3c02d18450f5e01689d8878300b460d43b7805a30c21dac02d16310ece0168b0e875300b44804397805a2a821bdc02d15750d260168abc868b00b454c433f805a2ada19ac02d12e50cce0168ab0866300b4589432f805a24c2196c02d13590cae0168ba4865300b45cc4305805a2e9a181c02d17510c060168bae85d700b457442e3805a28c2170c02d17590b5e0168c00856700b45fd428b805a2712139c02d16a9096e0168bfc849700b45fc4249805a246a121c02d1805089601689d0843700b44c34219805a2d8a10ac02d16d50836016899a83df00b456b41e5805a2cea0f0c02d16c1075e0168b6883ab00b453041d3805a282a0d8c02d14b506a60168a5c833b00b450f4179805a29620a9c02d149504f6016895c826700b452f413180662d6468f8b6f1649030e01780c281f70c6c1cc82ee81cf243c09e404b8af2057c229804b0c5a12ba070cc2b15a103360988d9a80bb038402e408182463c6404040ab86a6039a046c1a909221752029c325021612fc70e4049833a017a016caaf009200b4034832900a6004c27980ab14d202340d840ab80a60124194801301f6023458f8db100920ca4029801301f602347918b1e811b00b40468171103a02f4029801b03c10236024802d00d20ca40298013015629a42ee808d14a502ae024832900a6004c01680fb1ce604fc5b84049805a04cc0b8817900920b442358f1b02d61b241a680918396128c6e14049805a01240a98069048501260c9802d009200d416280531a1a04cc0b8881d01220af418e8e73019a05e41828153017a008c57780df084a02ac33f8aa5177240841b180af0a4207540e98219178216bc2104049832604cc0bc85dd02a600b45cf82d11e3605ac02481c3869a072c2d5417982a6033401680bd00a604cc0b881791ce6207400d81d682f300b409985dd02a6064c5cf83d1173504ce0a9802d00a604cc739822482670ca402980130265054e2588153005a014c0bc82c5006a033405e80690386370c00d87d082a712c40a940b5816a0aca0a9c193005a05e401a82c500a6054c6e180cd060a02f400d8e4f15d505d607b8fa0803700d41628d0d01220c746628487057a0bdc69b8f09015e139400d817482a7147c20f8179005a014c1948013092a04fc785815282f3147c7668048819b00b419480530026033473988430a3e107c0bc41e180a600b47398035058a0ca405e8013027e05546e1417982f2014c066802d1ce60ca40098842838700b40298e7300d20ca4009813f02ff065c510417980a603340168035058a39cc19480bd002606640bc8dc302aa40ec57d4179827e065c5a44155806a0b146868091063a331424382bd05ee0bac3738d371e1202bc2fa84e518fa079465184d70bb2006420283c50b41054e0cb8ad881f73c2c02440cd8bba064c0cc8b8a81570c140168395019a0ed407b839702f102761a98154811b39cc09f4053811a00b40348053015601242ee821480a7023407d802d0bba054c10d802d011a01a40218053065629f2029c02d01f60bdc0468023041a17740a981ef1c020b441518355017a092c01a82bd08ce05fc40e809d069a014c598842b038613c41248ace80a703ec046820d005a008c17b85dd02a607bc16882a3069a02f4125803500a605fc40e809d1c020d5415e8467032e0c145708b8501ae10ac0e18f35153e14840f08b88849703ec016802305ee0b441518355069a38040468049124a))) (q (ReplayFast.packedGroup 6 0x127c0dc416b84e6063419441618d1e315c188824b06420e941f04147869236ec16b412183260b8206dc35301b6023e05189c280bf0c54634402181ae32e407f82750c79005e047814700be008402282f702422d4c00b846f1aea1a0c357879f045e416c2cd84d1078a08440a4888d03d607dc29440178042051c047812102d6005c05689b506fa05844e6831305823c442e889f0802f05ac090808f028e008400b81930a2202b40518cb90aa218dc20b842d0d1e26c44dc8ec9062a26ac1608f1082d7017c0908b53011e051c010887f02d603a44f5416b80be04845a9814700421f2a0b3c17308ca23a440482f50f4235a4309833c811f059c090808f028e017c010801709e614e40b581611d9221f44d7416b81ae27344e384231b2a0d4c230822e82cf048404781470042005c0c98511135e054621180ad01461542047c14700be008400b808f02422d4c16089df1396037c21189b3032637dc4f586451aea08bc35b8abe824300846e2408f80be051c0108d8d011e2d4c090408f828e0084047842e80bf017c0a3c163002d049e4898bb481c3029c211865a816b3ac40498bc5032a2de2048c42d08461012010c0430042017a047c19300be0cb4010c06f024e0084168846b196e0d340b8816b0d920242010c12700420384181825b1d7637da010c3ad017a05c401084f3058a207405a845f011e3dec1518d6d05b63312070c147002e049c0b880e10852388c0e18d7481c303840934147824e05c4010801709e6064c18183a9014636541a9811f0c6e194c182868f03963b240b3814706520e0c0e44127824e36841e885a10825049e093840d065e0c0c08281930885049e093832b033e3b141258d770326104a093c17109e6081c0938151033e3b142148249020905461d481050849049e2d58017168e3b2202fc151002e017c093806f1436079421180df09322654725863d0d76065c51684630a460d341f7449981be064c51684630a460d34249ce4b0c7a1aec1f7c49309d107960f2806a8623092c7f68400824f049c0a883ef00de065c3108c80824f05441f7806f002e0c444ca819f059a330406b899f01fe2f4409343ef82a2017c035806f03cb062c4d9415180be05440f28308864f18f466d817483cb07940cb8da10b2907960f28da1032610aa0a8c58300d5022e4e6837d13ce00cc06b8dcc80bf017c00b84f30116054419382f906260b0419e8495124e011407380d700160aec1538deb08da12d46b68c5303ce161c3cd80f301de14bc7e7850e864f022c02f82f902a20c4c160833d08121254279892706b61cd40378045002e3c4466080ad07be0c9c1d5845d08da12d46b68c531a0607e40f381f31ace34640068b4d09c61f040dc829301d60fbc0c5857712dd0fbe0c589b087570b04189873505f20a841528e2d077600345a6432789e6028c4cf89a70a2e14820a8c08b002e01bc06b8151031601642b089aa82a326640b089948117017c045815104c20c262cc820c82a3016c0a0c071027f0be402281408117016c038808b027e0b9c00b8ec902c21a4468a8e4b065504fe13981e101c321f4764408b80460be4022805b09e604fc18487970dce0d540a8805701c2092471684c11afa065419385b1098a022c7d340e1808a11e476481610d2e18942b280eb0cea03841804309827e0544173804502c215942e280c107520a640b4415182a20b9e0c5832882a3005c5128161072d04fe139816103c9017e24a801709e6011402f82f1027e0b9418982c1124e02b4051815101ce002c00682bb067a0a9c6f582390cba1dc46b68b4d03f20fbc44583aa854f125414f890f0f4a1dbc2524151892a3c442e185170af217643c5413f80be125403785270a7a05840cb89b480bf125427981510046017c09f82c505ce3314153881d1ef635b424c42a78ede12d415342e785b60b9c4e0405f892a017c0b085750611039e16082f1100e039c15245d998ea2fac6fc45d18a2e1d7a2e1c9f1032e269a293c1011399126624682a7921e0a9a0a8c42f032e083202fc273032e10a200bc05b002e017c0a880290a4e158c65784988ac708bc2378d7501d23ca482d83c503d607dc2b7857111ce14a614985f28a4f016c00b805f02a2149c39b84988a4f016c00b805f16a6054482c8043015a016c00b8b5305e213cc2b185c3014a0c4c1608529203e344c37f80fb086203d422f85268ac70c442b145c381862b9a24ccb5309e614e458e80c3160d0cc659380a510ee2c2a02fc05f02a3016c00b815116a613cc24c83ad0a720cc43d1898d130a05844c0449982a2016c00b83310f4621ac07489888663054403789be82a3086c28d805b002e05c401284f31b4211bc6bb8e230662054424c418783260baa002c005030e031202fc0290622347c3158c5700be067c17545518ebe0cec3c0453996a614e429444998ab2126229ec9a30a7a01aa184c42b03ca0c2403545379ac6352a0e3c4f3038d01fe17b807e813b108c04e43df858214da008c3df00210e2e174838a85fb154417e45498a92383a1c1c1f5070516fe2a88d348b7701b400944898912004a2b3c8eb0025139602b844e8287159c0a1424786ae13920ecc2f90fe905265f58c75048d05160a281d9029116be0c784c48b57064c1944563833e158a2d4c193065916860c9832a8ad30664262453996a6) (q (ReplayFast.packedGroup 6 0x3634716833705dd050e00b89cf1702303a09ac39f00c2022407e800106260b0439a81350e2a148c2eb85c0826b0004030808901fa0b046c682f9012e0c4c39a8017124e13fc093ce2d01822e5207ec01707ae3c041f3408980020184044812700de368400b88e1094624dc27683c1026a0b5c018c0df0846028c6ca8e8f0062008431b863b07260e441af80fd0d1e1a741ee836508f611dc0a1412781120004030806f002e0f9c1e0841114920b5c1a68a448113049c04482cf1981022603080170002049c25181750112159408281d6811324dc2518e450b8a03041fb8355011235f40b44175926e128c1cf80571ce238b46ba8518826b0be4109412780c201bc000801707ce081409f82d681b71ea429a835880c30004267801305ea015c18b82ef071a01842118e8e80c3036c11b8001099e004c17a8057062e0bbc1cf838d06f2152c030893d03b21222030c001082e03fc030866110ce218a030c30f18ae1a6c03083eb033617342a441179cde1d9c236835881b700042a58127022e036c028412782220004267801305ea015c18b82ef073e152c08b805110ce2f144de41178002133c00982f500ae0c5c17783a706f201140ec901682230004078c06f002502de07b80ff159502d61798524813b37541a4409780ae2d92047c41708461002046c321151a1a1404b81110476023417682df04cd022e2bc8782810714742a8404b8a3a012a018ce951bda0272010cdc91c09006e06b808e8003006c037801b0002020c01080cb01ee02d404580311a7227ac4e687ab040a191c32489e70d261a7466d84fb1d2a27c41b8837d0a59022e1668cc11a72022a05ac0210036000404180f7016e016c16080ad06fa3304089872e80430004010801b010600c418b8045016a25e444289cd00ae0e7c1028e7113ce135c21884fb030a2a4467940b5862e0bcc6da862b016a3edc5598ba1030a2a5205acdb50c561a3c0538b81181a251c5648ee51d2a015c26b84d506b6091c54787cf116e02d2018c01713de304c0538b811b6a2dbc62340218062000400d831305e6020c02282c1015a0df4788873501e2330419e83df090e045c01089e6822f049c02b83190546009408b80b4824f035c5e28ac8822f015c1cf80eb063201fc08b40f1802e27bc627842d17021d642188c4680630004041801b00622d4c1668cc1015a0df404580b501ae2f1439280eb159100c600d8083000200c400b89ef059a33047808c468003006c037800101ee020c078801b01060b0406580b7015a0df4077872481e3049c21180f0824f2784603830b1b5903c66dd81751399000600d806f0422020c00d81c3062e0bc402281f7040e04d411680f103d60e9418580ad01ae0df4000814b1226049c32182750c5618c404986ef19b6102421a81290306154462081490c06181c3a5872b04aa1e4213ac18f024d08b6012813505e2070c18b82c1100e035c1be80e7069a0ae40138dcd000236d44898631187630d434f88f70a5a3102000c9e1110600044da4211803601bc00d8b53040f020c5b88083122628b20fbc97912262b120f5cc0712262732078c0f1040a30d448989e681e3301c4e680f11819070e00b89ef122630fa041c01b00de020a080ce7305c9020e00d8083038607ac07b80cb00b634e4103810103ee0b046dd854e83ef0094178831719820cf468c8113078e1e52080c31705e234e40fb833d058236ec080420785e234e410882c1040d084607b896b1b76271a103c317067a07de20480a3064e32e20f5c1eb03ee32e4010863712ee33041608fb712e107de806819318f507ae05680ef1ece40344ba8423023e0d4c0518cb90e4e25dc31e84350d7637ec4be41758196029c75481748393244c4bb41c38106006c03780170156032c07b81c31aa20a02055cdb30155070e16a8c9e82c72b1c69c89e28157005c6da897a8107020c037801a810702ac0e480ad003601140b181c30146008465c86370d1e2d4c18b805701060b040f58d37073e39c40fb81851f8107de43d89c919ce3a541ad8a8e83d7277c4ee89c7074a1bbc20484350aa214744f24083997218f466d863b19de035c17880251a320cf41a684090106049403980f50e7e0f1c63b41c9802e058c14040ab8392008405580450036058c59b81eb0e7e061602b80eb086206b40c288de83d7065c4cf40ab832e02aa0f2c6e116f507465b9819517c1072600b8fc28377112411684d882ab005c39b89e88093243c6ef4031808a0b2a00dc045002e37140aa84ef099213c40518161026a1094000841307a234dc00d8443085208141858033084213ec20f842d0af200c46dd835b0d420dea018c2af0d2a1a7c1c4400181ae028c21183531b2a3a3c32986370c7618f416a8c5719de336c35d803111aa049409483b9000201240dd41618b2a10aa0aac4fd1b8a01140b081c302aa16ac6dd817183260e5a0aac171002e07940f585a1003705c440e801b02a9058627e8dc5008a072400b8171197218dc62b81d102c2064c0cc83a90652131470280f50039058600b8161078107460b88057058a00d415e81e503d6168469b82f7073e07420f5c207078107961e8848b078107461628035063a0ae478483411bfd072627e81c3826a02ae06f8423014632e41a986530c7a336c35d8129024a02ac6fd83b90402074407e8688833f) (ReplayFast.packedGroup 6 0x136c21c87810e72366426985e70f0e17e464a868b0dbe115422d84f5092a140c3bf4113898a11a427c4111863e00ec0718069097e086c1a980e5014a0bac00383f90216415c32981cb1c46062c0f740ff871a07147ad40e381c603c401880f780d203da018ce4b0c76392401840e39ece03bc03480e304360cd407ec3530146108c23a40e3863e01a4056805501c6108c72580a701c20344393863d0506110421c8cdb05f2049420180f519aa09dc0c785890989038e0c080e281ef0f5c042828a81e312fc042858c81bb0f9c04282b281b7108c62e40d188460cb41cb835309860342066c0cd028903560228489099e0de40ec40c980260c5c17a84cf08c6055c3ef85e2816f3e1c11982ee81570e541a9811d01a101fe5ac827280b70bc4064404b814a012a01fc18106f500c60c08332805314c47de402189020f7a00bcbeb18ea37aa000c0170002008401489910042000400b803f0e6e2c82014c0170002016c010c0ab004200a403f84cf00620c5c34040ab8156008401f80010e6e2c1a055c001004200fc05587370c1502ae000803100fe0b046c68021007e1cdc56c4021804200044c08021000201fc5e98858813b15e428e878a80ff01fc01080010b0a008403f81930002167a03fc03f00024112030c0a5132500fe000803f002e01844c8807f005212fc04e8b0d1f6e349a04ec001007e005c03f80d3097d01fe01f8001002e2ca425f807f165e2d4c57081951602412c5f3407f807e000400b8061132201fc5ac8b0c80ff000401f801700c2264424a84bf05820c4c49380a51e220d6c69e8b350c621a7c38b4061802e000401f805b80de12fa01fc021000200fc02d80610062330416682c102622c22030c03f0042016c0558045007e0084030805b8002086c4c6808916a6263c0cb897e807f0274009805b007e33041e184db07320c8405b837f008a0bdc07681ad00fe0d5414c8da6813b02dc04e8d31056102de04e803f06420e640228057006210c466588df035a031c699409d8002008404e89be807f0114010803f00c202ae014841880c30bdc0008031062e006c26780610662064c5768b5915cd018617b83170036133c26a805705821cd41238807004a2f9a01fc00100b6262c01f811300c2263c04ec56307860372030c03f04de00040718001043605744c282c11f561f1c28e8992807f000410d831705ee006c26789be80630004009851a804301bc00080f10a35006e02b839f05dd0006030803f0062000407780ed0b8a0274055801b1982379414c8f28803700c401f8061018e02740558017014602b400080ef01da171417d805b022602dc76f82e901aa050c00d8ca700410356160872e8157005c1a48d3907ad0276037809c8037005c00d8acb1b76303a04ec03100c203bc01f8001002e04fc0a34061807e027401880d700c203546ea80aa81ab005c0b1409d806200fc06b806100de005c04e83c080c3005c01f80d5014602b4030800105f200c437c804501b60e6428f85c501f9036e02d8113016e1c7a06ac061059e330406b803f0062005c02d8113016e1e52030c03f0062000400b805b0282051a01fc001006200fc0778f6709be018407b80ad01fe17c406a85f10221035600982f5099e036c1a080d50a65044602284cf00260c5c1bc82f507021ac417740ff80260c5c26787b70ba60b0428385cb091103de00982f5099e045c167870b0a65018602d8031022600fc7b380ef000203c4056806101461c7a030c0f701fe0724560403f8002133c0098031007e330476f80ed035a0a64244403f80020224018811100c202b401f408980260c5c26785230ada2fda01fc013062e133c2f8811b007e003404484890233055c3ef8e688113004c1608807078a159a01fc013062e133c73883bd007e0e6c1df858a80c3004c26783430b7210dc7d582991dbe3e5a01fc013062e0bd426782ef077a0e2c1df8fb50acd00ce272870a8063046401983a5002e01840448001007e0c5406b812700620b345a9852308c6399c1a6840909261792018c12d1226005c47089ed0062273a096c315002e278c5db8c09029618ac377818b16e60cec6c6412780c202240198119007e0c54051800105f20b0439a8127120e1c54231800f00160ae40228363101a405c308412785821edc02b82f900be0c5400b892706c6049c44387371281049e493835b05821cd400b80d709a2039c2978da9001637ac2ab82bb069a1dbc09384231c9618ec31e869d19b61aec1c38129077217fc39b89f2824f129461e411980660e9400b80610112000402b805b007e0c542188bf71c8a330416080fd129e328402040fd862a10c46658169172900fe0448dc4806701840448127014600fc00b80d7028600cc6e68155186d00fe0448061024e03f4000805b0232249c27f803e823314e400080170e2a148c21d834d20aa074452481e4807f0b04189873505f2249c073800b057600fc17483a71b8e222c6f581f9121e123201fc3130582249c073800b0576324439a82f900ae2d3426984d1075e07e40f381f3007e0dac08c8531025a03142c380f3049e095430c843b1ccd049e02d817500c2022400080a3026a005c0a1812711120d844a5417583e207b408c8896824f0e7c07e805702d2049c0ba83391c8905d600b8b94824f0e7c00b8057024e39c20b4c2f91aea)))) (q (q (ReplayFast.packedGroup 6 0x1340ec826b03aa0bc45eb830d06260b041a98e4b0c7a1aec06f81d51bf614dc13a87b5050101360ea804d03962d4c0d4c26f031606a2026c02303aa09ac0538e4b17ae18ec107862f09ba01340af81a8846b2c0c07585b5151e01ec5c68c768437035c3934207821615aa0e4c42d0af220da011c02303920c9c036842e83a3094411a41c983260cb403681d082f3135424740238436008c03681d10436008c1b28367056605e4158820703922f4c19041c985660b1410d80df00462d4c6ba84dd055905e610d802300da2f4c11b81790642086c01182f516a6137401281c9081e02b405182d50a2e1e2211bc21b058a108c01182f50f6e10d41668bd306be11bc01282370392103c05680a30efa125c3bf42b38436008c1b282bd086e16e4036861701d20aca15ec21b06ca0af41e182b1056605e4190857f015a028c2a18ce503910af610d8023031e0af2117c22f078a35d21b3c06d05650af603682bc85630ac410d43658b3201b40c581d086bf0c4c1608e6686b3006c5478e2d09823a9202fc05700bd0d262c98c7086870eb410780e781ce0002107c20303c9082e17887ec8413082440a820f0ea10826104820b0f050cfe0368000867338cc1f141058aa6171a038c10500e1018602180a700c107b60f6806d07f50cde5d1818b16bd0ac60368022812303e404842ad83920d3415682d48437086c03682b0861341040c24279863e3d644dd427784ee08d413c806684b301046be423782a20ac2106c417085a07b20bec5110a26071209ec36906de14c40f4858682632fac7778de4825b0bcc1ea8259022103fe16684630a46327425e817d120903de11b808b831e022a066c24705ee135400d4023820a04b4184813d002603dc18f8023098a04c42e2805509c213dc6ba8e2d0cbd008e0828023002610bc11b8fc08047008c082820d004a04c469b813d00aa138427b823701ee03fc18f8d750d0611bc06642499eb20922011c10500450bfe02a82fe8047062419640018002008a19ac00114310ad600082b48667000463c433180024052197c00111510cae00088a0864f00044b243218002259a18ec00114d1068e00081a286230004529430f8002284a186c00114a90c2e0008a4685f3000450042ed800227da172c00113f90b8e00089fa85c3000445342db8002226216ac00112b50b460008a4c8597000444d42c58002257a15ec00112b10ace0008954856300044a942af8002285a153c00113fd0a5e0008a66851700045364281800229ca13ac001150109be0008a3884d7000450a4267800229aa0eac00103a909860008a3c84a70004521424f8002281a120c001141908ee0008a3684670004502422d800228ba113c001149d08960008a0e8427000451a41b1800206c2108c00114dd081e0008960840b000453241f7800229c20f6c00114e907ae0008a5083cb000450441e18002295a0ecc00114f9074e0008a3a83a300044ab41cb800229e20e4c00112c507160008a7a83870004508419d800206720d4c0011451066e0008a26830b00045014183800228aa0c0c001143905fe0008a7e82f300044b441758002288a0b4c0011155058e00088a282bb000444941538002054a09ec001027904ce000813282af00044524155800222b20a3c00111210516238829719d100ae01587da822b16f45818f830229044e191805507320bbc72b84070866141408985e0820b01a40164091895a2fd2016c001005a04cc009847f0046041404841438b9e0c3420e9024805b000401641418002074a09fc349010a0cca06dce4b0c7a336c06d413587f2000c1f341318002008c009812d8b5210ba093c78d0bd61e2a090c001024201a4037817882430004112806d12bd0476000817e822f133c17a84e70ace0a640884113874618ca073c495124e0d8c160804501ce002c1b38bbd001a0c4c39a87b1054e37aa088c2f307a503be07686f881c738b476f40b7800229da045c4c503321092011c005004604cc016c19305c5008e002817903a6108c05b80230116075417c82611b42054c20781a908f20b8c0c5819d08de19ac220802d0a86211a05bc00500e10246171818b0339022e00284c5031e0b8a002c0050782022c41e824a811701a411284c70782011401d831f014a024405683b30006104c17c832b031e131407183b30872023c0c581e11aea094c237840d0cd610145f5808a81230f0404885f7082502460348225067e113c052831f00aa0be407780ad07660cac05b84c503160784237866b0882024439340b7846e089c05b8722800f13bc0428428800b001c00280f101ee392c31d862f029600fe16b80030851001618f803b000e01a4088842301be03fc0518e4b0c7e18ec31e866d19de336c09280f519aa415c0cd803f000a03460018120800b108c2778161084a0d4c74788d51f4613341c68004807f00fc0c980d08223001c28d40ff80d210bc00183d6800f001c07b820301e1038e1f88b7f034e0472003c31f0076038c034811101be028c07f83d706a60cb400383f50216415c32981cb1c46062c10640ff80d2044405180df084602b47ac831f0076038c02280551c96038431d863d19de336c09280f504d6335482b80ff034e044c11b81171b32047608e844120aa153428182410fed047602a831f05f2100c7ac8e1d10660d8c2a685e0822f) (q (ReplayFast.packedGroup 6 0x1cd401a84cf0ace00f42df83bd07360e7427380451af900f603882c1009a00d42b3800d100e0f1408d403580ee00f403882c11a26117c0128807008e01347d58017062e1cd40438247006a05541978157016213fc28e80ce80ef01c401e8025100e0b0403b8033878e00ca03bc05f009900f603882c1008e013418b82f300ee00f415d8087090e003448f403d801600f41528d671a8e121c15b40878e6a0ae415d84ff090e091a03bc07105e6013416080471f56005c6fc8239062e346400582b90576121c57c800d06d607d42f1805f03d208a43b88087160607442048071009a0404011807704be031c1418609030a065c187408785260064043405f80e20c5c02e404d80e2011c05a82c9015a030c01180a705820c4c026808d00be3c4424a8071041a15442888096811b01c402380b50592017c0388047016a0b2405680c30046029c1608313009a0bcc78880e102fe02dc0fb85cf16a6035c0a1819b054e065402b809307da0232070c04700e203845a980e701df065c0ba40e780e202d418982f30582011c06182c90046029c0568f11009a16740cb818281c301c41798047009a02d406182c90046029c05682c106263c4410881c502fa1482061c071008e02d4164802305820c4c02682f3044a02b405280e11e220c3c2ce82ae816b011c01680b5044a030c0f240b5805a008c0268047016a029c0568d6500e2089c20b85510a22017c18840b5805a008c0238061005a008c6ee80b481c3017c03840b5805a02b401180a7009a011c06b807116a6060411382cd00460384226864b001e0d34326819505da09842a080eb016a19f46fa81e081c301c45a9818108c6065c188404d808e01c4026826b05020b243b382cf061a372c1ae841701ae20a41e387ae81a7011c5ac81ec81872d64011408d81d61cb2023c0d3018601c4218839901c20b3c01180ad014e011c462854b022e171406b80ee808f030c03880e1059e008c05380ad058210c4069805b008a011c02b87070e02023409887090c0a37740f0404780e2038416780c300460b040238ddd0621011e03880d3062a10c41cc8ccb008a237c0d680c7018603841678023014e0b0402c863b0c5e011c017819305b10386660807081a700b402840c380e20c542188399199601bc028823303260c3c1e180e9049e06240c2402d80de00b202fc0c300be008c028804d00c2034c16580e901c1034e8208d6502ba03f2061c463059a35a4291835506ae118c02282f51cce3c4407f83c509ce15cc6d4406183d608441b081c280bf0144026802306260b04022835f0e6a3c4405683ab07be118c236845d18a612d463a848d124e340c1bb81e703e61b346b38807001a366427187c103720a4c075882700be070c0e282e50286084202fc51700c20592028c05100920134011805f0482030c6b282d08187012402f824100e20c540288495009a034c18e811d05e20b043da8d13051631d406140d380be039c028405f81a6017c0388051009a008c094843107320c54665811f1aca0c42094c023009a0144038843107320c54665805f01a6047c0748d6501c1047e18781e5208203f6074818481a7034c03840c38a2e072202fc04500a20134038802301fa030c02f40fd80a201c42188315092a0b04788813101fa064c11940fd905e064c0e9405f832e1444265831508620e6466581e50302029c06b8cb90c7e05dc31d405180e20c54024805f01fa10c41cc8051199602dc07481cf047503f614b806b96a60ad202fc04900be0a5c5a9811c80bf008c21880511982070c1608ddd03d50146166820a8093047c02480510326084a028c05f00a201ac0c28141062a008c0a0804905e20094026849509b60eb429c80ad081e02941a981e5005e389c23c838d0e0a06f43b5406b875a0004026805f00a20124288815080a301440c2814116a6070a028c3ad0002008c08f806b01fa01440e2843504160b045eb81ea80a3047c0358b5300a103f60d8817516a60842035c04d0092064c1198e4b01be18fc31e86d30d763eec6fd834d08a20eb400080fd093601aa07ec2cd0c95017e0cb804880bb0bc419e4051833a05d40c188f500d5012608f804900a2360c011405180be014402e815316a603860c0818b045901761d68001058e059c19a82c70f6e0c6c39a871505ea011423189070276405c00583411d55014602f822703621c5416383ad044a10ec72581670c7605d4677905500ba014202fc023009a017c07080fd17ae070a07ecf410d221a6468a864f0c6a392c18480e5014a319c0ad846881c3089c1a181ea80bf0eb4000831305560bd401180fd00be01141af82c1124e1cd40948343086a0fcc1b181c3038a005c070828510ca094c2d98d7d202d04a6108822502be08fa07ec3ad09ba000202fc175068601aa024c04900bd025e0998927058202dc0fb817f002e1b3441d405f823e07da024c023061e392c31d862f0092052c188404982660bc418a82c10f6a05fc18780231c9618f466d80df02660bc429580a7084e1aec1d6835301fa02b41dc82a70c06017c024876c809b008c0b4826b014e013413381d501ae32e431b863b0c7a31543178cdb02960c3418982c11e2209d42168129024a0a1407a830b03aa0b0413582f319820a041ef8bf505f20e7c04b81bb1ed905a6026826702d203a40d4404d8046) (ReplayFast.packedGroup 6 0x1a4056802306de03c406e80a7082e1dd41ae818f065100560068037003603ac03480ad073e00740228023009a031400780151922009c07880dd0096029c20b85710eea0d7416b8003000e0bec2dc8f2b06b1009e0068017008a0c7c66a82bf034e06940da8027075e39c2026c00d1ade012c66a81a70abd012e006806900460dbc07880dd014e105c398878707ca1dd201bc00d01d601a4056839f003a07a40fa81f9006e041c03c809b008e012c6f4836880970034022855f0c01012600681e903ea041c3d94047801a041c7b94043801a06ac00d801300d2008c0dc815b0086006c27e40438826106c45d84288083003468e87b2807b00340f986d702f2175201cc1ef031a0baa01ac00d049202140d084a2805b092404284a2800f001c006402784da3ecc682402184aa361200ec00d074a042c1918069003a008400a800b007600dc062801b000a06ac029836d193214ec01682d3006a09ec01340358a1a142416f84b3055100b6006801d004200dc01d801b074a0014029836d0a7e326401c800b005a123c006800503560c8c15182df0a1500b6006801d004200dc01d801b074a0014029836d0a7606ac64c801500160a8c16f81af004f003408583a5018a0c8c66681cd02da067c118401d801a01b40068017005a01a419183a5021633340e6801d00ce335400a800b004e0b4c06282ff04a20a94151844511be15ec26c401d802e003419183a5021633340e681a7003a0bec2bd80c10032081c260859a803b00340d381b3003a03ac019c08b098900760068323074a0bdc0858ccd039a39dc00c801d0b0100b6006801706460e940858ccd039a00b41f881a7006602fc73b800f00f60bdc0898251012a119c4374033801a006c01683f1036a069c07584c5001a005c19183a5021633340e682f70032044c10380c51ee60db400782c3079a0a9415181dd08b20d2405c402d801a0c8c1d2810b199a073400a800b007600dc82380c501d6018c013802d002e0034191825105fe03ac1d2810b0eee20cc20383c706da0aa429f846309b100b600b80cd0eee0aa425382a2804f003400a904701d6042c1d280c50eee0f2c16e4021801a0fc40d5833e803701b4006401780aa00360068021048200b401180171bba0b4200bc00d0042009c14b802d0046006c056807105e209040508051058223dc145801702f5009e006802100d601c2010c07100de006c01080510466064c1878bd303160612010c203005a008a00dc00d00e2006c102802102422d641688539056900860388035001a006c102802116b20b42010c00d003602940218071062e08141608021052e0904056841701ae375c02c875f004e18ec15c862f0d3a0d6c67684a90711006e019803d005a008c03884df17a603941a984cf062e0bc419a811b09d60bf406a85a3023202ac160801b05c500f6016802300e200f416080411b06089a020c023025e0c440c9822c807b00f41a9801a807b084c0c981f6806700b4024401b871e017c2048e84801b011c026801b001a01c4166805b01122d4c01080331bf21164022803d01de07da01ec0710ece008c1798b59059607940c080d7032a0244130823505d900ce038831706aa0d5c1dd8e7109ae1354198803316b200d2019c32b02c61512006c071009a006c02d82cd001a00cc68c401b80e2006c01ac06f0045006e01a801b00ae021a01ac043014a00d400d805705da011c11380ad1992079407c86fc803700d40268071007a018400d8e6f00460104204843700ba012c18881e1014a020a025c04100c2006c01e80711cde008c0178437009a0c5c179807702ba051c0ed804a80ef01c47378ddd00450106038804d00c2006c7378035007a008c02f8047015a010411382db0622079403b80a5082e12843be845303010106038804d00c2006c73780350046017c02380410942021c03882f3073e0f5407583348083008c03e8071062e0a6c02080cd010f00bc20c407d82c60d840ae4077869a01c418b82cb044e0794066864d05d9018601a804d008e07ac108835d060e0b840ab8071062e070c20b83e905ca03343b380610045006e01e8035009a01c400d843700ba01dc3b38023010e31d401a802500fa00bc6eb804b830a0abc025830e810f01c401a801b00ee0cec68c407d83c20c44052809c80ef01c4026804700ba0c5c1aa83571b960a641dd829f1ce2135c26a833100ee0c640b1815d06ba028c3ab4077817a010202ec317015a1d9c7f4831903e2078c057401b807a00d4023804d00e20c5c02e82cf05320a74020801b05d21354088874f15f201dc0a281fb0ade1f4a03bc04d0036135401e8071062e017414c82e90222011c179874f09ae0b3c011803500ee01f4631812d010e17cc2f181f51efd021e06981e080fb01c4026831700ba0b3c011829d0532011c2de81c106ea026442b812b010e2d6403e82e2810f09841888191045901f603a8295005e112a03bcaf90972156409e83fd0695006e038804d062e01741678035053a010414c82f3007a0de400d8e7107360e743e780770aaa11cc2c3844703d2079c03e824c80ef011c0268035068e01c418b805d05321d3c1ba403d806a01c40268317008e133c1bc8d9907360e7401e82cf00ee0a7412c40778912013201ec317099e36647d5856701920eec325403580e2013418b82f30582))) (q (q (ReplayFast.packedGroup 6 0xe00680150036011403480050006004c0138035003a0064255401d869e003200cc013003600cc262804d001a006c0098069000a000c01382f7004a0ce400680690006006400d80050026009c7e480150532007421f80ad01462fb2013c01b004e00e420d4027801a006c0348036802700340018005003600cc03486e90a29000e00b800d000a0e7c00d8033008a000c13c8d750a29000e00680170076000c0d583f1003601147ac831f00920014066839f0066006400a8069087e02b4679888f1dde1f4a001c00d0032005400d80690046000c010801d087e02b4013841504410016006801b007a004c002403d807a006c0198568807b006c01985af084900de01e80228067003401b80330036004c03480230a3600f66ee85ab085100de00680330356006c009801500d2008c01d8cd507e203d401e803f001a006c00a843d00d202b401b851a807f32ec06380590c7a336c35d803f08263b4420d403f997631741da83f917060eca01ec03301d6003400b839f035600ec1f88f5900360c9400a8045087e0bdc06683d4806f005400d8037083e064c1804037814610b410d40338032005400d803301d6007401e8003004e008421f8415038e00dc25f403d803600cc00e80150bf500d6006801b01e201a40118ddd007d00ce00d8000805308640c583048043242427785170885006600680330032006c078801500d2008c00e843f01ba0d8401a4003801a005400d83b500060eda00cc00d00320b0c7574019801a0074648831f005200f40d38019008201941cf80c5004231da00cc00d19220e7c6b38107008e31dc07583cf0031010600a801b003a10fc025403d801a007400a801b087e0c7c019802d005201140248cd506d6359c0848c51007a121430080430082012e17b8bd480870034014801b063e00cc016839f008a1702020c53b0a6200543aa85c8807b003416188fc8067003400a81ab006600ec2408cd5070a0ffc2844033801a005c00d80450356056419280490052004c1cf801500d2008c00e803d00861424286848305be012c02780331a3a0dbc21f8041015a0a343338374809f003402581ab002a00a41cf801d007a010c00d806900463e74020c43f0be60102025c00d03560c9400a8029073e007401e80430a1a135c16f85090036004c2a984b70b9203ac3bc81b8808719f4027803280830ed40f68361048500f600681ab002a0074014801b02b210fc0068017064a0e7c0228cf280673d740064029803a003400d8029000900b6016800c80530034014801b002a011419280130356056402481bf007a14242418033002a01140fe828901e60972019c01b006500f6006801b03560564009801517de00f4019c28d006500f60068597008a0c9469485db09060102001c003083d00d6006801b01e200541218011007d00a6006801b002a32ec21e8495008a01a400084f3064a004c0d58159009200a46c8803d006a39d40214035801a005400d8001002606ac014803d00d210f465d804502b20c940248d91006a13cc01180a7013e12c425783b3076a106c2d287eb102e0ccc0a6814f0fb212dc42440438f021d0c3a8874700861e1201ec00d064a04142c7803c808709a41228603009500d601181ff015202cc3a882010e8d00a6006801b008a00040d58159064a01240098015197610f424a8069004600a41da80a7008600d40ff80b30411010e0068069036d00a614885f3005239a42c7836b1d5a171c2ae8374806b003400d80010356004c2798015197610f40348023080a0ed40f6841f08fa0e3c05386db0cde00d413f85a706a21af41d84035801a01a43c188150fd2087413487d7029a068a00ac01b002a000401a84c5002603da01ec4d70a1900d6006801b008a005400081ab02b20c94024828f006a335402181b902e600f437a404b88fa1b6c371866f0c4e068c0ef82868087003400d8015000206ac01a8cd5051e010a01ac00d00d2008c00d801501ea0424000801d006a01140d58159064a01240098fcf02b61bd45f384fd014e140406f8412806b023c1d9840b07f1005600b800d0036012c00a839f003a01140348023015a014402a822f00a600d41e3827901c6077406e84c501b201fa02ac00d003601a402880a305ee012c00a839f003a0114011802706c2035c124803f00660a3c07585bd206e01547b68cd518ee35bc11581a5127e01e410b83c880ab0d3407a821f19f900fe01f800c80a7005400d80c1045e1452028c00d0036012c022849101e2014c28d80c100a1014e00b800d073e09e428d405181d21452025c017001a0c941cf8e7109aa0bdc00d80450356056406680490026007402582350065012e00680130076335413e81150065005600b800d0036011400a81ab02b20c9400980cd1ed6006c0194015801a005c1cf801d0036011400a804b092203c418f803b05ee39c41ec83d50b7a16b42db83550a8a112433b8dfc8097006c00e839f002a3c9c0138417006f00340348023014e02b410d4027801a04d421040158036007407584c5006e009c00a804b009b066420d404b802e00341cf80450095005600b800d003600741cf80eb098a00dc0138045002a105c09a842100970bec2dc827917a90056006801b00d2008c0538015017603d407584c5015a031c09287490cc61994327862f1a1208f41324027801a) (ReplayFast.packedGroup 5 0x3400b80070b76000400484c5209601a41698023014a002c002802d064601142bd839905f617141e984090006113c056855b002a0bfc2688bd90eba1ec41b183a1057e0dcc03983af0a061dbc0f98067037209c407a82830ee614040408137042a17b4093400b802e003400385bb00020024262904b000a00b419180450af601a4005803b0205002600a84f8800b003400380090b76000417d8045005a001417484570022139a002c017001a001c00c85bb00020bec00982ef063e0012009c00d000e16ec0168001008a004471680128023003400380190b7600042e285b9098a10fc008801a8027003400385bb005a002400082fb008a1d4c0068009000e16ec0008003209603b2004c00d002e005400385bb00020bec022800300120c7c01d8013192200846cc827909a6007413b88fd004a03b42e283d3087e19ac147829d04be007c11481e70af9009600680170012001c2dd8001008a008413c831f1b320bec1ed8b4b0fb500860068f59000e16ec0008045073a0e6c6be859a8027005c00680070b7600040048f5900760c7c17d8045057e00746cc839d07363c34009401d801a001c2dd8003075e140c1114013801a002403480ad1eb2001c2dd800105f60114174839d073635f46bd843f16b60dd2004c00d002a001c2dd8013001a006400e80690046008412d8075052a00bc48c869100120c0a010c00d0032001c2dd80690046057c010825705ad00860068069004602946ab82e6803b000c00a834503160e5a00dc18f06010016002800d000e16ec6ed80f0803300a400ac017001a001c2dd800105f6011403486e91aea1a0c2378d370076043c13c40078036001c0c38015001a006c0688006802b003400d8069000e00641248045002a0074125834f02d50076006801b00d2008c0018030802b003400a81ab19aa03d400680cb00d2008c02c863d19b6029c0918283035618ec31785911a01006600680690046000c04340158006006c0b88007801a01b4001837b0836032c03a8007069a36ac6784007802e001c00a800105ee106c00c842101f6008400e854702c100861cc8003086600aa00ec00d00d2008c22180ad0836029c00a800105ee107c01085790ebe1e2c0a484bb04c610aa00cc00d00060dec0658069093a008a00ac00306f6106c06580150122108200ac017001a000c1bd80070836032c0348023035600ec3f280f501b6104c17b80a70de2110c0228f591eea043446f88b1084a062c2158fdd0dea1f3c48580ad06c62a3420f81490af205bc3954007801a01a4011801b008a1324214841b000e2f5c209834f02c1004e00681d7010a09ca002c00d027e)) (q (ReplayFast.packedGroup 1 0x24262904b00d202b40168323008a15ec2ad82fb05460a8400787b118ea0e8441383370a2e096a001c00d000e16ec0008009098a000c14e8f288007) (ReplayFast.packedGroup 0 0x3403680150002000c09c4001801a005c0028015000e16ec0008519010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23635 : (runProg 6 (evenMask 217) (s23635,get4 s23635 0) p23635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h80 h85 h88 h98 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23635 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5689 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1395 27),Z7066,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,Z7774,Z2429,Z2429⟩,Z3278⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z6018,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1598 91),Z7172,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2626,Z3575⟩,⟨⟨Z739,(R Z6420 u85 85),Z739,Z739⟩,⟨(R u37 Z1960 37),(R Z7442 u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2832,Z4094⟩,⟨⟨Z1039,(R (R Z6780 u80 80) u85 85),Z1039,Z1039⟩,⟨(R u44 Z2239 44),Z7562,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3099 u108 108),(R Z5038 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1430 91),Z7089,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),Z7809,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3317⟩,⟨⟨(R u10 Z576 10),Z6150,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z7324 u85 85),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2656,Z3670⟩,⟨⟨Z789,Z6590,Z789,Z789⟩,⟨(R u101 Z1998 101),(R Z7477 u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2873,Z4908⟩,⟨⟨(R Z1170 u24 24),Z6802,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z2313 101),(R Z7602 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3155,Z5085⟩⟩,⟨⟨⟨Z139,Z5799,Z139,Z139⟩,⟨(R u22 Z1509 22),Z7123,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7841,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3380⟩,⟨⟨Z668,(R Z6296 u80 80),Z668,Z668⟩,⟨(R u98 Z1845 98),Z7383,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2696 u120 120),Z3752⟩,⟨⟨(R Z930 u86 86),Z6666,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u121 Z2093 121),(R Z7498 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2943 121),(R Z4969 u36 36)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z6836,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2362,(R Z7629 u85 85),Z2362,Z2362⟩,Z3202,(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5870 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1549,Z7150,Z1549,Z1549⟩,Z2578,Z3469⟩,⟨⟨Z687,(R Z6341 u80 80),Z687,Z687⟩,⟨(R u101 Z1893 101),(R Z7409 u80 80),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2774 u38 38),Z3830⟩,⟨⟨Z1009,Z6743,Z1009,Z1009⟩,⟨Z2181,Z7540,Z2181,Z2181⟩,(R u121 Z2980 121),(R Z5018 u36 36)⟩,⟨⟨(R u27 Z1377 27),Z6871,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,Z7721,Z2389,Z2389⟩,Z3259,(R Z5408 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z5714 u36 36),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u27 Z1400 27),(R Z7073 u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z7785,Z2435,Z2435⟩,Z3283⟩,⟨⟨(R u27 Z518 27),Z6024,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u88 Z1634 88),(R Z7298 u80 80),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2639,Z3615⟩,⟨⟨Z764,Z6502,Z764,Z764⟩,⟨(R u37 Z1970 37),(R Z7457 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2854 u120 120),Z4110⟩,⟨⟨(R u22 Z1100 22),(R Z6787 u80 80),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7566,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R Z3103 u108 108),(R Z5047 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5761 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1469,Z7093,Z1469,Z1469⟩,⟨(R u44 Z2452 44),Z7813,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3341⟩,⟨⟨(R u44 Z585 44),Z6158,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7347,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2665,Z3692⟩,⟨⟨(R Z803 u8 8),Z6608,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z2011,(R Z7481 u80 80),Z2011,Z2011⟩,(R Z2885 u24 24),(R Z4917 u120 120)⟩,⟨⟨(R u88 Z1183 88),(R Z6807 u85 85),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z2322 101),(R Z7608 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178,Z5126⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z5845,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u22 Z1515 22),Z7127,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u121 Z2525 121),Z7848,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3386⟩,⟨⟨(R u10 Z672 10),(R Z6314 u80 80),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1851,Z7389,Z1851,Z1851⟩,Z2700,Z3763⟩,⟨⟨(R Z934 u86 86),Z6682,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u121 Z2106 121),Z7516,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2950 57),Z4995⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6851,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2369,Z7700,Z2369,Z2369⟩,Z3206,Z5297⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5970 u80 80),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u27 Z1558 27),Z7160,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2582,Z3508⟩,⟨⟨(R u6 Z691 6),(R Z6350 u85 85),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u101 Z1901 101),(R (R Z7415 u80 80) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2801 u86 86) u120 120),Z3859⟩,⟨⟨Z1019,Z6747,Z1019,Z1019⟩,⟨(R Z2217 u108 108),Z7544,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3012 27) 57),Z5022⟩,⟨⟨(R u91 Z1381 91),Z6876,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,Z7725,Z2404,Z2404⟩,Z3264,Z5569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1421 91),(R Z7078 u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,Z7792,Z2439,Z2439⟩,Z3293⟩,⟨⟨(R u91 Z548 91),(R Z6110 u80 80),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u88 Z1650 88),(R Z7304 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2645,Z3644⟩,⟨⟨(R Z771 u80 80),Z6516,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1974 37),(R Z7463 u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2860,Z4162⟩,⟨⟨(R u22 Z1104 22),(R Z6791 u80 80),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u37 Z2281 37),(R Z7584 u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3136 121),Z5054⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5775 u36 36) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1495 u85 85),(R Z7099 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2463,Z7817,Z2463,Z2463⟩,Z3355⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z6236 u80 80),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1788 u36 36),Z7362,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2675,Z3727⟩,⟨⟨(R u65 Z866 65),Z6616,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7486 u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2933 121),Z4930⟩,⟨⟨(R Z1200 u85 85),(R Z6813 u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2350 u38 38),(R Z7618 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3192,(R (R Z5153 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5850,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1530,Z7141,Z1530,Z1530⟩,Z2541,Z3415⟩,⟨⟨(R u10 Z678 10),(R Z6319 u80 80),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u98 Z1860 98),(R (R Z7398 u80 80) u85 85),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u101 Z2732 101),Z3811⟩,⟨⟨(R u91 Z971 91),Z6696,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2129 44),Z7520,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2956 57),Z5005⟩,⟨⟨Z1329,Z6857,Z1329,Z1329⟩,⟨Z2374,Z7706,Z2374,Z2374⟩,Z3240,(R (R Z5378 u36 36) u120 120)⟩⟩,⟨⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z5994,(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨(R u91 Z1580 91),Z7164,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u98 Z2587 98),Z3538⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z6372,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u101 (R u98 Z1932 98) 101),(R (R Z7420 u80 80) u85 85),(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R (R Z2805 u86 86) u120 120),Z3868⟩,⟨⟨(R u88 Z1027 88),Z6770,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u44 Z2224 44),Z7554,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3038 91) 121),Z5027⟩,⟨⟨(R u91 Z1385 91),Z6882,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2411,Z7729,Z2411,Z2411⟩,Z3269,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1426 91),(R Z7082 u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2443,Z7805,Z2443,Z2443⟩,(R Z3312 u120 120)⟩,⟨⟨(R u91 Z558 91),Z6134,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u98 Z1752 98),Z7312,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2649,Z3651⟩,⟨⟨(R Z775 u80 80),Z6532,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1988 101),(R Z7467 u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2865,(R Z4578 u36 36)⟩,⟨⟨(R u22 (R u6 Z1115 6) 22),Z6797,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u101 Z2304 101),(R Z7597 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3143 121),Z5071⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5783 u36 36) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1501,(R Z7105 u85 85),Z1501,Z1501⟩,⟨(R (R Z2483 u80 80) u108 108),Z7836,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3373⟩,⟨⟨(R Z640 u5 5),Z6274,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1813 u97 97),Z7372,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2688,Z3745⟩,⟨⟨(R u22 Z896 22),Z6624,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u72 Z2046 72),(R Z7492 u85 85),(R u72 Z2046 72),(R u72 Z2046 72)⟩,(R u121 Z2939 121),Z4945⟩,⟨⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),(R Z6817 u85 85),(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R Z2355 u38 38),(R Z7623 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3198,Z5175⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z5854,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1542,Z7146,Z1542,Z1542⟩,(R u98 Z2570 98),Z3443⟩,⟨⟨(R u10 Z683 10),(R Z6333 u80 80),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7405 u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2748 u85 85),Z3824⟩,⟨⟨Z985,Z6737,Z985,Z985⟩,⟨(R (R Z2166 u74 74) u108 108),Z7535,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2976 121),(R Z5014 u36 36)⟩,⟨⟨(R Z1356 u74 74),Z6861,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2379,Z7710,Z2379,Z2379⟩,Z3251,Z5401⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6010,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1591 91),Z7168,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2600,Z3564⟩,⟨⟨Z728,Z6388,Z728,Z728⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7436 u80 80),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2827,Z4050⟩,⟨⟨Z1031,Z6776,Z1031,Z1031⟩,⟨(R u44 Z2230 44),Z7558,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u44 Z3069 44),Z5034⟩,⟨⟨(R u91 Z1390 91),Z7060,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z7770,Z2418,Z2418⟩,Z3273,(R Z5634 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5692,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1396 27),(R Z7068 u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,Z7775,Z2430,Z2430⟩,Z3279⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z6019,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1606,(R Z7293 u80 80),Z1606,Z1606⟩,Z2627,Z3591⟩,⟨⟨Z742,(R Z6438 u85 85),Z742,Z742⟩,⟨(R u37 Z1961 37),(R Z7443 u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2845,Z4095⟩,⟨⟨(R u22 Z1044 22),(R Z6782 u80 80),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u44 Z2242 44),Z7563,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3100,Z5039⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5751,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1446,Z7090,Z1446,Z1446⟩,⟨(R u44 Z2448 44),Z7810,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3319⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6152,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z7326 u85 85),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2658,Z3689⟩,⟨⟨(R Z798 u8 8),Z6594,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1999 101),(R Z7478 u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2876,Z4909⟩,⟨⟨(R Z1173 u24 24),Z6803,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z2316 101),(R Z7604 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3158,Z5115⟩⟩,⟨⟨⟨Z141,Z5820,Z141,Z141⟩,⟨(R u22 Z1511 22),Z7124,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u121 Z2516 121),Z7843,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩,⟨⟨Z669,(R (R Z6297 u80 80) u85 85),Z669,Z669⟩,⟨(R u98 Z1847 98),Z7384,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2697,Z3754⟩,⟨⟨(R Z931 u86 86),Z6674,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u121 Z2096 121),(R Z7499 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2944 121),Z4972⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6838,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2366,(R Z7631 u85 85),Z2366,Z2366⟩,Z3203,Z5191⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z5871 u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1550 u86 86),Z7151,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u98 Z2579 98),Z3470⟩,⟨⟨(R u10 (R u6 Z688 6) 10),(R Z6342 u80 80),(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨(R u101 Z1895 101),(R Z7410 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2784,Z3832⟩,⟨⟨(R Z1011 u24 24),Z6744,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2207,Z7541,Z2207,Z2207⟩,(R u121 Z2981 121),(R Z5019 u36 36)⟩,⟨⟨(R u91 Z1378 91),Z6872,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,Z7722,Z2398,Z2398⟩,Z3260,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5716 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1401 27),(R Z7074 u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2436 44),Z7786,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3284⟩,⟨⟨(R u27 Z531 27),Z6026,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u88 Z1641 88),(R Z7299 u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2641,Z3617⟩,⟨⟨Z765,Z6503,Z765,Z765⟩,⟨(R u37 Z1971 37),(R Z7458 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2855 u120 120),(R Z4150 u36 36)⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),(R Z6788 u80 80),(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7579 u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3110 57),(R Z5051 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5764 u36 36) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1476,Z7094,Z1476,Z1476⟩,⟨(R u44 Z2453 44),Z7814,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3351⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z6164,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1765,Z7348,Z1765,Z1765⟩,(R Z2668 u36 36),Z3694⟩,⟨⟨Z830,Z6610,Z830,Z830⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z7482 u80 80),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z2929 57),Z4918⟩,⟨⟨(R u88 Z1184 88),(R Z6809 u85 85),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2325,(R Z7609 u85 85),Z2325,Z2325⟩,Z3186,Z5127⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R Z5847 u120 120),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u22 Z1517 22),Z7137,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u121 Z2529 121),Z7849,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩,⟨⟨(R u6 Z673 6),(R Z6316 u80 80),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1854,Z7390,Z1854,Z1854⟩,(R u37 Z2703 37),Z3776⟩,⟨⟨(R Z935 u86 86),Z6684,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z2112 u97 97),Z7517,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2952 57),Z4999⟩,⟨⟨Z1307,Z6852,Z1307,Z1307⟩,⟨Z2370,Z7702,Z2370,Z2370⟩,Z3207,Z5360⟩⟩,⟨⟨⟨(R u72 Z386 72),(R Z5972 u80 80),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1559 27),Z7161,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u98 Z2583 98),Z3509⟩,⟨⟨Z707,Z6366,Z707,Z707⟩,⟨(R u101 Z1902 101),(R (R Z7417 u80 80) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z2802 u86 86) u120 120),Z3860⟩,⟨⟨(R u88 Z1021 88),(R Z6764 u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2219 u108 108),Z7545,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z5024⟩,⟨⟨(R u91 Z1382 91),Z6878,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z7726,Z2406,Z2406⟩,Z3265,Z5570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5734 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1422 91),(R Z7079 u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2440 44),Z7794,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3302⟩,⟨⟨(R u91 Z550 91),(R Z6112 u80 80),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1655 u80 80),(R Z7305 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2646,Z3645⟩,⟨⟨(R Z772 u80 80),Z6522,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 Z1985 101),(R Z7464 u80 80),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2861,Z4178⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),(R Z6792 u80 80),(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u37 Z2284 37),(R Z7585 u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3137 121),Z5055⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5776 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1498 u85 85),(R Z7101 u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2464,Z7833,Z2464,Z2464⟩,Z3357⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6238,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1799,Z7367,Z1799,Z1799⟩,Z2676,Z3729⟩,⟨⟨(R Z878 u85 85),Z6619,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z7487 u80 80),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2934 121),(R Z4933 u120 120)⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z6814 u85 85),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2351 u38 38),(R Z7619 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3193,(R Z5154 u36 36)⟩⟩,⟨⟨⟨Z191,Z5851,Z191,Z191⟩,⟨Z1533,Z7142,Z1533,Z1533⟩,Z2554,Z3417⟩,⟨⟨(R u6 Z679 6),(R Z6320 u80 80),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R Z1869 u108 108),(R Z7400 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u101 Z2734 101),Z3816⟩,⟨⟨(R u91 Z973 91),(R Z6733 u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7521,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2973 121),(R Z5008 u120 120)⟩,⟨⟨Z1344,Z6858,Z1344,Z1344⟩,⟨Z2376,Z7707,Z2376,Z2376⟩,Z3245,(R Z5379 u36 36)⟩⟩,⟨⟨⟨Z406,Z5998,Z406,Z406⟩,⟨(R u91 Z1585 91),Z7165,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2589,Z3539⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z6378,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨(R u101 Z1933 101),(R (R Z7421 u80 80) u85 85),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2806,Z3875⟩,⟨⟨(R u88 Z1028 88),Z6771,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u44 Z2226 44),Z7555,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3040 91) 121),Z5028⟩,⟨⟨(R u91 Z1387 91),Z6883,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,Z7730,Z2414,Z2414⟩,Z3270,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5747 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1427 91),Z7084,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2444,Z7806,Z2444,Z2444⟩,(R Z3314 u120 120)⟩,⟨⟨Z560,Z6136,Z560,Z560⟩,⟨(R u98 Z1753 98),Z7314,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2651,Z3661⟩,⟨⟨Z781,Z6572,Z781,Z781⟩,⟨(R u101 Z1995 101),(R Z7474 u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2867,(R Z4659 u120 120)⟩,⟨⟨Z1148,Z6798,Z1148,Z1148⟩,⟨(R u101 Z2307 101),(R Z7599 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3144 121),(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5787 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1502 22),(R Z7106 u85 85),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7837,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3375⟩,⟨⟨Z647,Z6278,Z647,Z647⟩,⟨(R Z1814 u97 97),Z7374,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2693,Z3746⟩,⟨⟨Z898,Z6628,Z898,Z898⟩,⟨(R u72 Z2055 72),(R Z7493 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2940 121),Z4946⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6831,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,(R Z7625 u85 85),Z2356,Z2356⟩,Z3199,Z5177⟩⟩,⟨⟨⟨Z300,(R Z5857 u120 120),Z300,Z300⟩,⟨Z1545,Z7147,Z1545,Z1545⟩,Z2571,Z3446⟩,⟨⟨(R u10 Z684 10),(R Z6334 u80 80),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u101 Z1889 101),(R Z7406 u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2753,Z3826⟩,⟨⟨Z989,Z6739,Z989,Z989⟩,⟨Z2170,Z7536,Z2170,Z2170⟩,(R u121 Z2977 121),(R Z5015 u36 36)⟩,⟨⟨(R Z1357 u74 74),Z6862,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2380,Z7711,Z2380,Z2380⟩,Z3252,Z5403⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6012,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1592 91),Z7169,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2604,Z3568⟩,⟨⟨Z729,Z6390,Z729,Z729⟩,⟨(R u101 Z1939 101),(R Z7438 u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2829,Z4051⟩,⟨⟨(R u88 Z1032 88),Z6777,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u44 Z2233 44),Z7559,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u44 Z3072 44),Z5035⟩,⟨⟨(R u91 Z1392 91),Z7063,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,Z7771,Z2421,Z2421⟩,Z3274,Z5635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5708 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z1398 27),(R (R Z7069 u80 80) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,Z7783,Z2432,Z2432⟩,Z3281⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z6020,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1622,(R (R Z7294 u80 80) u85 85),Z1622,Z1622⟩,Z2630,Z3613⟩,⟨⟨Z747,Z6498,Z747,Z747⟩,⟨(R u37 Z1962 37),(R Z7453 u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2847,Z4102⟩,⟨⟨(R u22 Z1046 22),(R Z6784 u80 80),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7564,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3101 u108 108),Z5040⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5752,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1447,Z7091,Z1447,Z1447⟩,⟨Z2450,Z7811,Z2450,Z2450⟩,Z3326⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6154,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7328 u85 85),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2660,Z3690⟩,⟨⟨(R Z799 u8 8),Z6596,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z2000 101),(R Z7479 u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2883 u24 24),(R Z4911 u36 36)⟩,⟨⟨(R u88 Z1180 88),Z6804,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z2317 101),(R Z7606 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172,Z5116⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5842,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1513,Z7125,Z1513,Z1513⟩,⟨(R u121 Z2519 121),Z7844,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3384⟩,⟨⟨Z670,(R (R Z6298 u80 80) u85 85),Z670,Z670⟩,⟨(R u98 Z1848 98),Z7385,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2698 u120 120),Z3756⟩,⟨⟨(R Z932 u86 86),Z6678,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u121 Z2100 121),Z7513,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2945 121),(R Z4981 u36 36)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6848,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,Z7697,Z2367,Z2367⟩,Z3204,Z5261⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5872,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1551 u86 86),Z7158,(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2580,Z3471⟩,⟨⟨(R u10 (R u6 Z689 6) 10),(R Z6344 u80 80),(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨(R u101 Z1896 101),(R (R Z7412 u80 80) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2796,Z3835⟩,⟨⟨(R u88 Z1016 88),Z6745,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2211,Z7542,Z2211,Z2211⟩,(R u121 Z2982 121),(R Z5020 u36 36)⟩,⟨⟨(R u91 Z1379 91),Z6873,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z7723,Z2401,Z2401⟩,Z3262,(R Z5412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1402 27),(R Z7076 u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,Z7788,Z2437,Z2437⟩,Z3285⟩,⟨⟨(R u91 Z541 91),Z6028,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u88 Z1643 88),(R Z7301 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2642,Z3619⟩,⟨⟨Z768,Z6504,Z768,Z768⟩,⟨(R u37 Z1972 37),(R Z7459 u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2856 u120 120),Z4154⟩,⟨⟨(R u22 Z1102 22),(R Z6789 u80 80),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2276,(R Z7580 u85 85),Z2276,Z2276⟩,(R u57 Z3112 57),(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5770 u36 36) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1483,(R Z7096 u85 85),Z1483,Z1483⟩,⟨(R u44 Z2454 44),Z7815,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3352⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z6166,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R Z1786 u36 36),Z7350,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2672 u36 36),Z3696⟩,⟨⟨(R u1 Z836 1),Z6612,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7483 u80 80),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2931 121),Z4920⟩,⟨⟨Z1193,(R Z6810 u85 85),Z1193,Z1193⟩,⟨Z2329,(R Z7610 u85 85),Z2329,Z2329⟩,Z3187,Z5141⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z5848 u120 120),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u22 Z1518 22),Z7139,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u121 Z2532 121),Z7851,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3412⟩,⟨⟨Z675,(R Z6317 u80 80),Z675,Z675⟩,⟨(R u98 Z1856 98),Z7393,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u37 Z2716 37),Z3780⟩,⟨⟨(R u27 Z941 27),Z6690,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2117,Z7518,Z2117,Z2117⟩,(R u57 Z2953 57),(R Z5002 u36 36)⟩,⟨⟨(R u10 Z1319 10),Z6853,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2371,Z7703,Z2371,Z2371⟩,Z3211,(R Z5376 u36 36)⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z5974,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u27 Z1565 27),Z7162,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u98 Z2584 98),Z3524⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),Z6370,(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨(R u101 Z1903 101),(R (R Z7418 u80 80) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R Z2803 u86 86) u120 120),Z3861⟩,⟨⟨(R u88 Z1022 88),Z6765,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2220 u108 108),Z7552,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3015 27) 57),(R Z5025 u120 120)⟩,⟨⟨(R u91 Z1383 91),Z6879,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2407,Z7727,Z2407,Z2407⟩,Z3266,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1423 91),(R Z7080 u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2441 44),Z7803,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3303⟩,⟨⟨(R u91 Z554 91),Z6114,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7306 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2647,Z3647⟩,⟨⟨(R Z773 u80 80),Z6524,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1986 101),(R Z7465 u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2862,(R Z4570 u36 36)⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),(R Z6793 u85 85),(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u37 Z2285 37),(R Z7586 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121),(R Z5063 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5779 u36 36) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1499 u85 85),(R Z7102 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2469,Z7834,Z2469,Z2469⟩,Z3359⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6262,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1811,Z7368,Z1811,Z1811⟩,Z2677,Z3742⟩,⟨⟨Z883,Z6620,Z883,Z883⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z7488 u80 80),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2936 121),Z4939⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z6815 u85 85),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2353 u38 38),(R Z7620 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3194,Z5162⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5852,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1536,Z7143,Z1536,Z1536⟩,(R Z2567 u34 34),Z3420⟩,⟨⟨(R u6 Z680 6),(R Z6326 u80 80),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u37 Z1879 37),(R Z7402 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2738 101),Z3820⟩,⟨⟨(R u91 Z977 91),Z6734,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z2148 98),Z7531,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2974 121),Z5009⟩,⟨⟨Z1351,Z6859,Z1351,Z1351⟩,⟨Z2377,Z7708,Z2377,Z2377⟩,Z3246,(R Z5399 u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z6000,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1586 91),Z7166,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2594,Z3542⟩,⟨⟨Z724,Z6382,Z724,Z724⟩,⟨(R u101 Z1934 101),(R (R Z7422 u80 80) u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2811,Z3881⟩,⟨⟨Z1029,Z6773,Z1029,Z1029⟩,⟨(R u44 Z2227 44),Z7556,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3041 91) 121),Z5029⟩,⟨⟨(R u91 Z1388 91),(R Z7053 u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z7731,Z2415,Z2415⟩,Z3271,(R Z5610 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5748 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1428 91),Z7086,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2445,Z7807,Z2445,Z2445⟩,(R Z3315 u120 120)⟩,⟨⟨Z565,Z6140,Z565,Z565⟩,⟨(R u98 Z1754 98),Z7316,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2652,Z3663⟩,⟨⟨Z783,Z6578,Z783,Z783⟩,⟨(R u101 Z1996 101),(R Z7475 u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2870,Z4671⟩,⟨⟨Z1160,Z6800,Z1160,Z1160⟩,⟨(R u101 Z2310 101),(R Z7600 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3149 121),Z5083⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5789,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1505 22),Z7119,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2485 u80 80),Z7838,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3376⟩,⟨⟨Z665,Z6282,Z665,Z665⟩,⟨(R Z1815 u97 97),Z7375,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2694 u120 120),Z3749⟩,⟨⟨(R u22 Z901 22),Z6654,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z2058 u120 120),(R Z7495 u85 85),(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u121 Z2941 121),(R Z4948 u120 120)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6833,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,(R Z7627 u85 85),Z2358,Z2358⟩,Z3200,(R Z5183 u120 120)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z5863 u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1547 u86 86),Z7148,(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R u98 Z2573 98),Z3449⟩,⟨⟨(R u6 Z685 6),(R Z6336 u80 80),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u101 Z1891 101),(R Z7407 u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2755,Z3828⟩,⟨⟨Z999,Z6740,Z999,Z999⟩,⟨(R u44 Z2175 44),Z7537,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2978 121),(R Z5016 u36 36)⟩,⟨⟨(R Z1358 u74 74),Z6869,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2381,Z7718,Z2381,Z2381⟩,Z3257,(R Z5404 u120 120)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z6014,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1596 91),Z7170,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2621,Z3572⟩,⟨⟨Z732,Z6394,Z732,Z732⟩,⟨Z1958,(R Z7439 u80 80),Z1958,Z1958⟩,Z2830,Z4054⟩,⟨⟨(R u88 Z1033 88),Z6778,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 Z2235 44),Z7560,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3074,Z5036⟩,⟨⟨(R u91 Z1393 91),Z7064,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,Z7772,Z2424,Z2424⟩,Z3275,Z5637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5710 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z1399 27),(R Z7071 u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,Z7784,Z2434,Z2434⟩,Z3282⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z6022,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R Z1628 u24 24),(R Z7296 u80 80),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2632,Z3614⟩,⟨⟨Z761,Z6501,Z761,Z761⟩,⟨(R u37 Z1969 37),(R Z7455 u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2853 u120 120),(R Z4106 u120 120)⟩,⟨⟨(R Z1068 u5 5),(R Z6785 u80 80),(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u44 Z2246 44),Z7565,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3102 u108 108),Z5041⟩⟩,⟨⟨⟨Z88,(R (R Z5757 u36 36) u120 120),Z88,Z88⟩,⟨Z1455,Z7092,Z1455,Z1455⟩,⟨Z2451,Z7812,Z2451,Z2451⟩,Z3339⟩,⟨⟨(R u44 Z583 44),Z6156,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7345,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2662,Z3691⟩,⟨⟨(R Z801 u8 8),Z6606,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z2009,(R Z7480 u80 80),Z2009,Z2009⟩,(R Z2884 u24 24),Z4914⟩,⟨⟨(R u88 Z1182 88),Z6805,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z2320 101),(R Z7607 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3175,Z5124⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z5844,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u22 Z1514 22),Z7126,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u121 Z2523 121),Z7846,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3385⟩,⟨⟨Z671,(R Z6306 u80 80),Z671,Z671⟩,⟨Z1850,Z7386,Z1850,Z1850⟩,(R Z2699 u120 120),Z3757⟩,⟨⟨Z933,Z6680,Z933,Z933⟩,⟨(R u121 Z2102 121),Z7514,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2946,Z4984⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6850,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2368,Z7699,Z2368,Z2368⟩,Z3205,(R (R Z5273 u36 36) u120 120)⟩⟩,⟨⟨⟨Z352,Z5958,Z352,Z352⟩,⟨(R Z1552 u86 86),Z7159,(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u98 Z2581 98),Z3472⟩,⟨⟨(R u10 Z690 10),(R Z6348 u80 80),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u101 Z1897 101),(R (R Z7414 u80 80) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2800 u120 120),Z3854⟩,⟨⟨Z1018,Z6746,Z1018,Z1018⟩,⟨Z2214,Z7543,Z2214,Z2214⟩,(R u57 (R u27 Z3003 27) 57),Z5021⟩,⟨⟨(R u91 Z1380 91),Z6875,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,Z7724,Z2403,Z2403⟩,Z3263,(R Z5568 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1404 27),(R Z7077 u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z7789,Z2438,Z2438⟩,Z3289⟩,⟨⟨(R u91 Z546 91),Z6106,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u88 Z1647 88),(R Z7303 u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2644,Z3642⟩,⟨⟨Z770,Z6514,Z770,Z770⟩,⟨(R u37 Z1973 37),(R Z7462 u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2857 u120 120),Z4158⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),(R Z6790 u80 80),(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u37 Z2278 37),(R Z7583 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121),(R Z5053 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5771 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1494 u85 85),(R Z7098 u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2455,Z7816,Z2455,Z2455⟩,Z3353⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6234 u80 80),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1787 u36 36),Z7352,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2673 u36 36),Z3706⟩,⟨⟨(R u65 Z859 65),Z6614,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z7484 u80 80),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2932 121),(R Z4927 u36 36)⟩,⟨⟨Z1194,(R Z6812 u85 85),Z1194,Z1194⟩,⟨Z2330,(R Z7611 u85 85),Z2330,Z2330⟩,Z3188,(R Z5149 u36 36)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5849 u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1529,Z7140,Z1529,Z1529⟩,⟨(R Z2537 u97 97),Z7852,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3413⟩,⟨⟨(R u10 (R u6 Z676 6) 10),(R Z6318 u80 80),(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R u98 Z1857 98),Z7395,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u101 Z2729 101),Z3799⟩,⟨⟨(R u27 Z954 27),Z6694,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u10 Z2124 10),Z7519,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u57 Z2955 57),Z5003⟩,⟨⟨(R u10 Z1324 10),Z6854,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2373,Z7704,Z2373,Z2373⟩,Z3219,(R Z5377 u36 36)⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5978 u85 85),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1570 27),Z7163,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u98 Z2586 98),Z3536⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),Z6371,(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z7419 u80 80) u85 85),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R Z2804 u86 86),Z3866⟩,⟨⟨(R u88 Z1026 88),(R Z6766 u85 85),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z2221 u108 108),Z7553,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z5026⟩,⟨⟨(R u91 Z1384 91),Z6881,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2409,Z7728,Z2409,Z2409⟩,Z3268,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5736,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1424 91),(R Z7081 u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2442 44),Z7804,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u91 Z557 91),(R Z6118 u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u98 Z1750 98),Z7311,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2648,Z3649⟩,⟨⟨(R Z774 u80 80),Z6530,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1987 101),(R Z7466 u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2864,(R (R Z4574 u36 36) u120 120)⟩,⟨⟨(R u22 (R u6 Z1114 6) 22),Z6795,(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u37 Z2291 37),(R Z7587 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3142 121),Z5070⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5780 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1500,(R Z7103 u85 85),Z1500,Z1500⟩,⟨Z2475,Z7835,Z2475,Z2475⟩,Z3372⟩,⟨⟨Z618,Z6270,Z618,Z618⟩,⟨(R Z1812 u97 97),Z7371,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2682,Z3743⟩,⟨⟨(R u22 Z894 22),Z6622,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u72 Z2044 72),(R Z7490 u85 85),(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u121 Z2938 121),(R Z4942 u36 36)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z6816 u85 85),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z2354 u38 38),(R Z7621 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3196,Z5164⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5853 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1539,Z7144,Z1539,Z1539⟩,Z2568,Z3441⟩,⟨⟨(R u10 (R u6 Z682 6) 10),(R Z6330 u80 80),(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨(R u37 Z1885 37),(R Z7403 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2740 101),Z3823⟩,⟨⟨(R u91 Z980 91),(R Z6735 u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z2160 98),Z7533,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2975 121),(R Z5013 u36 36)⟩,⟨⟨Z1355,Z6860,Z1355,Z1355⟩,⟨Z2378,Z7709,Z2378,Z2378⟩,Z3247,Z5400⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),Z6006,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1590 91),Z7167,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2597,Z3563⟩,⟨⟨Z726,Z6386,Z726,Z726⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7435 u80 80),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2815,Z3891⟩,⟨⟨Z1030,Z6774,Z1030,Z1030⟩,⟨(R u44 Z2229 44),Z7557,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u44 Z3066 44),Z5033⟩,⟨⟨(R u91 Z1389 91),Z7059,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2416,Z7732,Z2416,Z2416⟩,Z3272,Z5618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5749 u120 120),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z1429 91),Z7087,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2446 44),Z7808,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u44 Z574 44),Z6146,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u98 Z1758 98),Z7318,(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2654,Z3665⟩,⟨⟨Z787,Z6586,Z787,Z787⟩,⟨(R u101 Z1997 101),(R Z7476 u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2871,Z4904⟩,⟨⟨Z1164,Z6801,Z1164,Z1164⟩,⟨(R u101 Z2311 101),(R Z7601 u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3150 121),(R Z5084 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1508 22),Z7120,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7840,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3378⟩,⟨⟨Z666,(R Z6294 u80 80),Z666,Z666⟩,⟨(R Z1817 u97 97),Z7376,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2695 u120 120),Z3750⟩,⟨⟨Z924,Z6658,Z924,Z924⟩,⟨Z2086,(R Z7497 u85 85),Z2086,Z2086⟩,(R u121 Z2942 121),Z4949⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6834,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2361,(R Z7628 u85 85),Z2361,Z2361⟩,Z3201,Z5184⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z5869 u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1548 u86 86),Z7149,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u98 Z2577 98),Z3465⟩,⟨⟨(R u6 Z686 6),(R Z6338 u80 80),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u101 Z1892 101),(R Z7408 u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u22 Z2762 22),Z3829⟩,⟨⟨Z1005,Z6742,Z1005,Z1005⟩,⟨(R u44 Z2179 44),Z7538,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2979 121),(R (R Z5017 u36 36) u120 120)⟩,⟨⟨(R u27 Z1364 27),Z6870,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2382,Z7720,Z2382,Z2382⟩,Z3258,Z5405⟩⟩,⟨⟨⟨(R u10 Z475 10),Z6016,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1597 91),Z7171,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2623,Z3574⟩,⟨⟨Z733,(R Z6418 u85 85),Z733,Z733⟩,⟨(R u37 Z1959 37),(R Z7441 u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2831,(R Z4082 u36 36)⟩,⟨⟨(R u88 Z1034 88),(R Z6779 u80 80),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 Z2236 44),Z7561,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3096,Z5037⟩,⟨⟨Z1394,Z7065,Z1394,Z1394⟩,⟨Z2427,Z7773,Z2427,Z2427⟩,Z3277,Z5661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23635 ok23635)
