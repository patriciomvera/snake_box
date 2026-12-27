import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33591 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 3557138473) (lf 136350717116456) (lf 3557138473) (lf 3557138473)) (node (lf 7449747535) (lf 114358605185036) (lf 7449747535) (lf 7449747535)) (node (lf 16846266603) (lf 120959567364166) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907278172292) (lf 3490133) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15839133869) (lf 139653010145376) (lf 15839133869) (lf 15839133869)) (node (lf 999917328870719638) (lf 8117504219226196017166) (lf 999917328870719638) (lf 999917328870719638)) (lf 62129722499121)) (node (node (lf 10671546503) (lf 3309953) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 8559919828922833928200) (lf 1564823) (lf 1564823)) (node (lf 123710025195679) (lf 9445723839029763080212) (lf 123710025195679) (lf 123710025195679)) (lf 16980599019)) (node (node (lf 1302559) (lf 123158725681248) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 127552476479496) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757943210210) (lf 8707800039481580060704) (lf 129757943210210) (lf 129757943210210)) (lf 70926889394241))) (node (node (node (lf 1597603) (lf 3326251) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 126455514972206) (lf 11745419427) (lf 11745419427)) (node (lf 14966972559) (lf 8781713105571002810380) (lf 14966972559) (lf 14966972559)) (node (lf 139104127639781) (lf 130855843250256) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 927837191354310794) (lf 3342687) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524477583) (lf 7822131139562495524888) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967070931) (lf 5903651739295679725588) (lf 14967070931) (lf 14967070931)) (lf 2007251)) (node (node (lf 101715631349897) (lf 1638539) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 5903624711100845686792) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329693) (lf 8191147086930162090010) (lf 70925010329693) (lf 70925010329693)) (lf 141304224768221)) (node (node (lf 105014166282395) (lf 1117019164512288870) (lf 105014166282395) (lf 105014166282395)) (node (lf 21744091220) (lf 6493893502061884063756) (lf 21744091220) (lf 21744091220)) (node (lf 131407277777063) (lf 8781695102167609573408) (lf 131407277777063) (lf 131407277777063)) (lf 141303956119745))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 126456320278586) (lf 57727649128457) (lf 57727649128457)) (node (lf 123159329734856) (lf 7305604285601620901902) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574767) (lf 140752387571806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801122323) (lf 3342701) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 8265006128515753967656) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839492374438441861148) (lf 7305703368091958116372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16712114405)) (node (node (lf 6862900449933387776138) (lf 878307490654584856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 137451705688218) (lf 8781343808202534502408) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890896033) (lf 127553684439066) (lf 123709890896033) (lf 123709890896033)) (lf 14093889002893577273406)) (node (node (lf 8191210140627843072142) (lf 94568469331996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035209) (lf 5903651734897633214476) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227497) (lf 129754184122416) (lf 62129454227497) (lf 62129454227497)) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 163834346455084) (lf 14362935382) (lf 163834346455084) (lf 163834346455084)) (node (lf 12544308438262509879316) (lf 8117360104038119899150) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144045712428351662) (lf 8781695136252470034526) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7822230218758660702340) (lf 3408249) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995961004) (lf 8412670159695316156468) (lf 105564995961004) (lf 105564995961004)) (node (lf 9298167940976408625308) (lf 8191246162823429537812) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141303956185273)) (node (node (lf 88521223397525) (lf 878300894926897196) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 108860778528776) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 8191147090228696973344) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 2105473)) (node (node (lf 106113677910173) (lf 123155906297886) (lf 106113677910173) (lf 106113677910173)) (node (lf 1925327) (lf 8781370831999322030092) (lf 1925327) (lf 1925327)) (node (lf 1117020816129425576) (lf 1704016) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3358995)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (node (lf 160532187676712) (lf 13423181868) (lf 160532187676712) (lf 160532187676712)) (node (lf 5302181903) (lf 129751768203276) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 130855172161606) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 3473751) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (node (lf 8255152219) (lf 129751902421006) (lf 8255152219) (lf 8255152219)) (lf 70926083956785)) (node (node (lf 1253401) (lf 10604339230) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 5460875831733246869512) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 8707908119275567382548) (lf 140202833862815) (lf 140202833862815)) (lf 17114816731)) (node (node (lf 34636831121423) (lf 117660831318102) (lf 34636831121423) (lf 34636831121423)) (node (lf 869299194036617376) (lf 8191345235418162102280) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 127554087092256) (lf 1892455) (lf 1892455)) (lf 70926084087873))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 139649654702126) (lf 15503515783) (lf 15503515783)) (node (lf 1513271053890756686) (lf 6493920524759159963662) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127590573) (lf 8560289163674697580624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221903) (lf 8265096191712208519192) (lf 131403519221903) (lf 131403519221903)) (node (lf 16846119067) (lf 8117261028144852451348) (lf 16846119067) (lf 16846119067)) (lf 137455329886418)) (node (node (lf 828750302635278472) (lf 15033524320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 8117233999950018412552) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 120956614574106) (lf 70925010313297) (lf 70925010313297)) (lf 141304224653533)) (node (node (lf 105014166282383) (lf 1135043458626453624) (lf 105014166282383) (lf 105014166282383)) (node (lf 1468229558850871302) (lf 8707502790911056789516) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1071984270166999238) (lf 1441840) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 1157564758855778496))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 139650460008506) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151123) (lf 8559982882616152113166) (lf 5839151123) (lf 5839151123)) (node (lf 110621361578709332567834702) (lf 130857722298476) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 1144024267790204968) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709890977949) (lf 8560081965106489327636) (lf 123709890977949) (lf 123709890977949)) (lf 16980549845)) (node (node (lf 8043618172539877081226) (lf 864776899690758172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 8117288043145546956808) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714698912) (lf 8191345245313766752282) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304358985919)) (node (node (lf 35736342749213) (lf 105563585773596) (lf 35736342749213) (lf 35736342749213)) (node (lf 127556839325832) (lf 84671790792716) (lf 127556839325832) (lf 127556839325832)) (node (lf 13282196222757368004648) (lf 8560280138883256778800) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178765))) (node (node (node (lf 7379454317793297612932) (lf 3195211) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 401453) (lf 1638512) (lf 401453) (lf 401453)) (node (lf 120960574963860) (lf 8781442890692871716878) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129856946225) (lf 9445795942803289505896) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677910035) (lf 3506553) (lf 1677910035) (lf 1677910035)) (node (lf 3825639445) (lf 9298276011418640646208) (lf 3825639445) (lf 3825639445)) (node (lf 69825498701911) (lf 114359142055956) (lf 69825498701911) (lf 69825498701911)) (lf 136905574121656)) (node (node (lf 121506572230805) (lf 1026927929504596020) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325167) (lf 127552476479496) (lf 17114325167) (lf 17114325167)) (node (lf 827491) (lf 9445525687243228184608) (lf 827491) (lf 827491)) (lf 70927023841345)) (node (node (lf 123708011454623) (lf 138549069316126) (lf 123708011454623) (lf 123708011454623)) (node (lf 1794187) (lf 8117360102938608271372) (lf 1794187) (lf 1794187)) (node (lf 1925227) (lf 1933420) (lf 1925227) (lf 1925227)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 8560280119092047478796) (lf 14027448519) (lf 14027448519)) (node (lf 68727060930661) (lf 8560289158177139441734) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1216014783430647814) (lf 3178845) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 61026184060943) (lf 16912449648) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376087579) (lf 8560280120191559106574) (lf 6376087579) (lf 6376087579)) (lf 111225898279994892218925104)) (node (node (lf 10330428900450345598996) (lf 11543863340) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 78074452492296) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194702) (lf 9445795896623801139220) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9372081034554964132026)) (node (node (lf 34636696870927) (lf 1135030264486920288) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445602264933327044768) (lf 9445723832432693313544) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13208364209916567371846) (lf 8191345248612301635616) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 141304359002337))) (node (node (node (lf 1543577607) (lf 3424565) (lf 1543577607) (lf 1543577607)) (node (lf 2751782921) (lf 125356405981236) (lf 2751782921) (lf 2751782921)) (node (lf 184725470445649) (lf 8117234003248553295886) (lf 184725470445649) (lf 184725470445649)) (node (lf 1135037413930598572) (lf 122060555403356) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731410598) (lf 7084360458003596869660) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332555816989) (lf 8781343814799604269076) (lf 53332555816989) (lf 53332555816989)) (lf 8121131093)) (node (node (lf 50031738740763) (lf 15436636262) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405299277976) (lf 8781316786604770230280) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12987084341976450695248) (lf 8117459189826991996954) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 1153060609606975708)) (node (node (lf 105014032031887) (lf 92369177608216) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023044231) (lf 6493920523659648335884) (lf 127008023044231) (lf 127008023044231)) (node (lf 1071983720075411622) (lf 8191246178216592326704) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 123158187999296) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 8117288046444081840142) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 8707863122861712195676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678124) (lf 1008898683024703528) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709890863261) (lf 1212436) (lf 123709890863261) (lf 123709890863261)) (lf 16443416757)) (node (node (lf 51129505521691) (lf 1144021518340046878) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 7305703361494888349704) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214430625952) (lf 8781650062872800903194) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 140204578824415)) (node (node (lf 53330676293661) (lf 126454307012636) (lf 53330676293661) (lf 53330676293661)) (node (lf 876635) (lf 6493974566855176880140) (lf 876635) (lf 876635)) (node (lf 136904835915977) (lf 8707863098672456384560) (lf 136904835915977) (lf 136904835915977)) (lf 3293453))) (node (node (node (lf 1171595) (lf 3342667) (lf 1171595) (lf 1171595)) (node (lf 892973) (lf 14227996756) (lf 892973) (lf 892973)) (node (lf 1540282755446358038) (lf 127552879132686) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 70926084202577)) (node (node (lf 5838725143) (lf 3375485) (lf 5838725143) (lf 5838725143)) (node (lf 16376045716) (lf 1135030259722092640) (lf 16376045716) (lf 16376045716)) (node (lf 69825364451359) (lf 127553281785876) (lf 69825364451359) (lf 69825364451359)) (lf 8389615723)) (node (node (lf 121506840682637) (lf 1144021519816441908) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862469153) (lf 8117459179931387346952) (lf 70922862469153) (lf 70922862469153)) (node (lf 860261) (lf 122056528871456) (lf 860261) (lf 860261)) (lf 70927023743073)) (node (node (lf 123708011454617) (lf 98967321215016) (lf 123708011454617) (lf 123708011454617)) (node (lf 15906513101) (lf 108861046964236) (lf 15906513101) (lf 15906513101)) (node (lf 893035) (lf 129757136912476) (lf 893035) (lf 893035)) (lf 3490073)))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 1335435) (lf 1335435)) (node (lf 11342766243) (lf 105564793733166) (lf 11342766243) (lf 11342766243)) (node (lf 14966972615) (lf 8781650055176219508748) (lf 14966972615) (lf 14966972615)) (node (lf 13429734148749317144620) (lf 120960238452816) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 113811198828687) (lf 3342685) (lf 113811198828687) (lf 113811198828687)) (node (lf 7449468943) (lf 139654889193596) (lf 7449468943) (lf 7449468943)) (node (lf 14967087323) (lf 9445732842930482954254) (lf 14967087323) (lf 14967087323)) (lf 811091)) (node (node (lf 88520954929289) (lf 12483387450) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639529) (lf 8707502788712033533960) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 8117288053041151606810) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889492573)) (node (node (lf 86441664369572614550798358) (lf 1117018065000661092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1859779) (lf 8781713103371979554824) (lf 1859779) (lf 1859779)) (node (lf 13208364209366475784230) (lf 8560289137286418513952) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 141304358772929))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 7046832169) (lf 138550545711156) (lf 7046832169) (lf 7046832169)) (node (lf 1008921229322191048) (lf 8781316789903305113614) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1957999) (lf 140752253354076) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3195245) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664227982) (lf 8264898036627138740254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057693) (lf 8117288049742616723476) (lf 68725987057693) (lf 68725987057693)) (lf 8389566517)) (node (node (lf 87421711769747) (lf 16912572540) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254873627) (lf 8117261021547782684680) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490641) (lf 114359544709146) (lf 141302345490641) (lf 141302345490641)) (lf 2089087)) (node (node (lf 7010483411371519295630) (lf 138548666662936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486466157489704943750) (lf 8117234002149041668108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 8560226095687728234544) (lf 57731273498665) (lf 57731273498665)) (lf 3326211))) (node (node (node (lf 145138219417609) (lf 3293509) (lf 145138219417609) (lf 145138219417609)) (node (lf 1044936279962468488) (lf 136352327729216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241820755) (lf 8781370833098833657870) (lf 6241820755) (lf 6241820755)) (node (lf 1144045712696983758) (lf 9445777921807710224476) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136348821) (lf 3506547) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 1008900882047959084) (lf 106114751783081) (lf 106114751783081)) (node (lf 8265136760400524181660) (lf 129752305074196) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1693423836756607032)) (node (node (lf 18143888187405) (lf 107213658914856) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575611) (lf 8191147077034557440008) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 7305703374689027883040) (lf 15369789603) (lf 15369789603)) (lf 1153061709118554302)) (node (node (lf 10625756967207516225564) (lf 92369580261406) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794253) (lf 8117288045344570212364) (lf 1794253) (lf 1794253)) (node (lf 136904835899561) (lf 8781713125362212110384) (lf 136904835899561) (lf 136904835899561)) (lf 3244303))) (node (node (node (lf 17985536013) (lf 3260753) (lf 17985536013) (lf 17985536013)) (node (lf 59926672416781) (lf 138552827412566) (lf 59926672416781) (lf 59926672416781)) (node (lf 122060220809414) (lf 8117459183229922230286) (lf 122060220809414) (lf 122060220809414)) (lf 62129722695761)) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 5239505895649074839560) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 8191345242015231868948) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523833403)) (node (node (lf 990879889489084564) (lf 963877535526600768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664302850080) (lf 114358336749576) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 130307766132963) (lf 108862389141536) (lf 130307766132963) (lf 130307766132963)) (lf 70926889590881)) (node (node (lf 1008911880453079192) (lf 116559507521576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15906480269) (lf 108861046964236) (lf 15906480269) (lf 15906480269)) (node (lf 876643) (lf 130857722298476) (lf 876643) (lf 876643)) (lf 3244315))))) (node (node (node (node (node (lf 17314234374) (lf 3178785) (lf 17314234374) (lf 17314234374)) (node (lf 6778363945) (lf 138549740404776) (lf 6778363945) (lf 6778363945)) (node (lf 5436465167) (lf 120955675049996) (lf 5436465167) (lf 5436465167)) (node (lf 16040943843) (lf 122059079008326) (lf 16040943843) (lf 16040943843))) (node (node (lf 918820095354028164) (lf 3359063) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 129754184654988) (lf 15301738596) (lf 129754184654988) (lf 129754184654988)) (node (lf 1794139) (lf 120955809267726) (lf 1794139) (lf 1794139)) (lf 70926084153425)) (node (node (lf 14429708439) (lf 13087473688) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 8707493781512778776584) (lf 1368215) (lf 1368215)) (node (lf 140202833862871) (lf 8560289130689348747284) (lf 140202833862871) (lf 140202833862871)) (lf 16980599003)) (node (node (lf 18144022454287) (lf 13423370352) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197695665) (lf 129751499767816) (lf 141300197695665) (lf 141300197695665)) (node (lf 134155989721314) (lf 8781587015776552484896) (lf 134155989721314) (lf 134155989721314)) (lf 70926621089889))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 11677859886) (lf 15503515811) (lf 15503515811)) (node (lf 16040714383) (lf 9445804899425009385484) (lf 16040714383) (lf 16040714383)) (node (lf 130307900350637) (lf 140751448047696) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7600842271574514024582) (lf 3490145) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 8264898033328603856920) (lf 131403519221927) (lf 131403519221927)) (node (lf 16846151899) (lf 6493947549655459119124) (lf 16846151899) (lf 16846151899)) (lf 2056419)) (node (node (lf 720660063086346376) (lf 1638595) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622837) (lf 6493920521460625080328) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 8560081968405024210970) (lf 53332690051105) (lf 53332690051105)) (lf 139105067180253)) (node (node (lf 122606352326811) (lf 136352529055856) (lf 122606352326811) (lf 122606352326811)) (node (lf 1630279) (lf 78074720927756) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 9445777888822361391136) (lf 128108608413863) (lf 128108608413863)) (lf 1157564759124410592))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 12483166266) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5839167571) (lf 84671925010446) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 129757942218856) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 1008916278968844328) (lf 62126769446959) (lf 62126769446959)) (node (lf 12839492372788973043740) (lf 96766955749396) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16712114389)) (node (node (lf 8043492070650799079562) (lf 107212585173016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16778748058) (lf 9445426594857286320136) (lf 16778748058) (lf 16778748058)) (node (lf 141302345474209) (lf 129752707727386) (lf 141302345474209) (lf 141302345474209)) (lf 14093889002892771967038)) (node (node (lf 8191210140077751713934) (lf 95667980976156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127557309112518) (lf 6493947545257412608012) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500738601) (lf 130853695766576) (lf 66527500738601) (lf 66527500738601)) (lf 3211529))) (node (node (node (lf 756688309476966532) (lf 3293511) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 163834346553388) (lf 15034024032) (lf 163834346553388) (lf 163834346553388)) (node (lf 121510330785941) (lf 8191147080333092323342) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856946281) (lf 8781713150650979549278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961000) (lf 1008911877164236864) (lf 105564995961000) (lf 105564995961000)) (node (lf 1826911) (lf 8560181044298291658772) (lf 1826911) (lf 1826911)) (lf 140754200461544)) (node (node (lf 88521223397517) (lf 1026927928967725100) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 1114120) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8560081971703559094304) (lf 1876069) (lf 1876069)) (lf 70927023841401)) (node (node (lf 123705863954589) (lf 125354929586206) (lf 123705863954589) (lf 123705863954589)) (node (lf 1794243) (lf 9445453618654073847820) (lf 1794243) (lf 1794243)) (node (lf 1049465172316979368) (lf 1802332) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391763)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 160535408902184) (lf 123156845821996) (lf 160535408902184) (lf 160535408902184)) (node (lf 7449862223) (lf 130851279847436) (lf 7449862223) (lf 7449862223)) (node (lf 62129722712165) (lf 140750776959046) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 3288719375) (lf 138553901154406) (lf 3288719375) (lf 3288719375)) (node (lf 6241869851) (lf 130851414065166) (lf 6241869851) (lf 6241869851)) (lf 111225898279995991999184944)) (node (node (lf 18143619768329) (lf 13087522846) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639465) (lf 5682236760618164142088) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 8781695095570539806740) (lf 140202699612375) (lf 140202699612375)) (lf 17114816699)) (node (node (lf 52229017165839) (lf 1144031966183538774) (lf 52229017165839) (lf 52229017165839)) (node (lf 1153027620231119024) (lf 8560280116893024223240) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 129753110380576) (lf 61029942616135) (lf 61029942616135)) (lf 116061638510497148659695712))) (node (node (node (lf 81373256810629) (lf 3326257) (lf 81373256810629) (lf 81373256810629)) (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 81373390077966) (lf 184724396580942) (lf 184724396580942)) (node (lf 130307497500845) (lf 8707863116264642429008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 7822176177757792567324) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 8191048004439824875540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2007157)) (node (node (lf 828750302635262088) (lf 15033983072) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416524441) (lf 8191020976244990836744) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 127553684439066) (lf 53332555735073) (lf 53332555735073)) (lf 139104664527069)) (node (node (lf 122606352326799) (lf 1144052856904466556) (lf 122606352326799) (lf 122606352326799)) (node (lf 1468229559387742214) (lf 8781289767206029213708) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1071984270166999206) (lf 129754184122416) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1157563659344150720))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222793) (lf 13423345728) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430150867) (lf 6493974567954688507918) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 140753327095916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981046451145187346) (lf 3342703) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 62126769446953) (lf 8412670153098246389800) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218709) (lf 8707655917696434176020) (lf 139103322218709) (lf 139103322218709)) (lf 16980549813)) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 8191075019440519381000) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 8560280126788628873242) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358887647)) (node (node (lf 53328528793625) (lf 116558702215196) (lf 53328528793625) (lf 53328528793625)) (node (lf 127557309112456) (lf 8117261023746805940236) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835916005) (lf 8707854091473201627184) (lf 136904835916005) (lf 136904835916005)) (lf 3195149))) (node (node (node (lf 900812294652502150) (lf 3244363) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288702989) (lf 16913072252) (lf 3288702989) (lf 3288702989)) (node (lf 134154714497172) (lf 108861181181966) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084202601) (lf 9445804950002544263272) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (node (lf 1387172460663054356) (lf 1026937276695609428) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 53332690001951) (lf 8707800032884510294036) (lf 53332690001951) (lf 53332690001951)) (lf 140754200363192)) (node (node (lf 121506572230797) (lf 107214464221236) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 129751499767816) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 108862389141536) (lf 7315726437) (lf 7315726437)) (lf 70927023808625)) (node (node (lf 106113677893785) (lf 139648580960286) (lf 106113677893785) (lf 106113677893785)) (node (lf 1925259) (lf 8191147079233580695564) (lf 1925259) (lf 1925259)) (node (lf 7449976939) (lf 1949806) (lf 7449976939) (lf 7449976939)) (lf 3326229)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 139649520484396) (lf 3154452519) (lf 3154452519)) (node (lf 14966989007) (lf 8707854071681992327180) (lf 14966989007) (lf 14966989007)) (node (lf 62129722662957) (lf 8781650087062056714310) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1216014783430770703) (lf 3195229) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7449468967) (lf 17046683760) (lf 7449468967) (lf 7449468967)) (node (lf 6107586587) (lf 8707854072781503954958) (lf 6107586587) (lf 6107586587)) (lf 1007733)) (node (node (lf 10330428896601853558792) (lf 13087637548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 8117206978352254140424) (lf 4362543129) (lf 4362543129)) (node (lf 8265145767599913156766) (lf 9445804903823055896596) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2072701)) (node (node (lf 52228882915343) (lf 1144037463741677664) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027619828400288) (lf 8560289124092278980616) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13208364209916567371814) (lf 8560280130087163756576) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304359002305))) (node (node (node (lf 2617319431) (lf 3522869) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 126455917625396) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573321) (lf 8191020979543525720078) (lf 123709085573321) (lf 123709085573321)) (node (lf 1067481769849749676) (lf 127558113624156) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 3211625) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082833550) (lf 810733702350274588) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725718605909) (lf 9445426601454356086804) (lf 68725718605909) (lf 68725718605909)) (lf 8121131061)) (node (node (lf 50031738707987) (lf 1597552) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9445399573259522048008) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 8191246166121964421146) (lf 123710025212113) (lf 123710025212113)) (lf 1153060609606910172)) (node (node (lf 122606218076303) (lf 13423018008) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489772093634) (lf 81373255860236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 8560181059691454447664) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 1188972293469052934) (lf 3195205) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 828759099802173576) (lf 125357211287616) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698569875) (lf 8191075022739054264334) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 8781650099156684619868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657349) (lf 3482023) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124835161333661736) (lf 1026913081534218280) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 139103322218653) (lf 120956211920916) (lf 139103322218653) (lf 139103322218653)) (lf 2039929)) (node (node (lf 15944730714125) (lf 878296496611885096) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 7674638242969750470664) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 9445732849527552720922) (lf 6913040483) (lf 6913040483)) (lf 140204578824383)) (node (node (lf 53330676293657) (lf 10469900316) (lf 53330676293657) (lf 53330676293657)) (node (lf 181426532859982) (lf 87970325725196) (lf 181426532859982) (lf 181426532859982)) (node (lf 136904835915945) (lf 8781650074967428808752) (lf 136904835915945) (lf 136904835915945)) (lf 3326221))) (node (node (node (lf 1269899) (lf 3178833) (lf 1269899) (lf 1269899)) (node (lf 7315234829) (lf 136353669906516) (lf 7315234829) (lf 7315234829)) (node (lf 1540278906820018198) (lf 130851414065166) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 70926084202545)) (node (node (lf 5838659591) (lf 3391869) (lf 5838659591) (lf 5838659591)) (node (lf 516153) (lf 1135043453861691504) (lf 516153) (lf 516153)) (node (lf 69825364418591) (lf 129752305074196) (lf 69825364418591) (lf 69825364418591)) (lf 8389615707)) (node (node (lf 121506572181645) (lf 107214866874426) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568816) (lf 8191246156226359771144) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852630117) (lf 127554087092256) (lf 7852630117) (lf 7852630117)) (lf 70927023743041)) (node (node (lf 864779649745649816) (lf 102265856147496) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 14027432077) (lf 1146892) (lf 14027432077) (lf 14027432077)) (node (lf 7449960547) (lf 130856648556636) (lf 7449960547) (lf 7449960547)) (lf 3522841)))) (node (node (node (node (lf 1597579) (lf 3195179) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 116559910174766) (lf 11745435815) (lf 11745435815)) (node (lf 16040714439) (lf 9445732841830971326476) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314407980) (lf 122059750096976) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 783713206178758790) (lf 3162463) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 7084252369413516525592) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832853203) (lf 8707908115977032499214) (lf 14832853203) (lf 14832853203)) (lf 1666398940121808978)) (node (node (lf 88520954912905) (lf 13087752250) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 8781289765007005958152) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 7305703371390492999706) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 114852675792889672658419804)) (node (node (lf 86441664369572614550765582) (lf 1135032463510175844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 21744091220) (lf 9445795890026731372552) (lf 21744091220) (lf 21744091220)) (node (lf 131407277777123) (lf 8781650066171335786528) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751841))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 3825541129) (lf 139650057355316) (lf 3825541129) (lf 3825541129)) (node (lf 114912791199944) (lf 9445399576558056931342) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129856929895) (lf 127558247841886) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 945840594210685075) (lf 3244397) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1450033) (lf 8265006123018195828766) (lf 1450033) (lf 1450033)) (node (lf 68725718556701) (lf 8191075026037589147668) (lf 68725718556701) (lf 68725718556701)) (lf 7852564565)) (node (node (lf 102815008792731) (lf 16913031292) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414197357364863002) (lf 8191047997842755108872) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 123710025113761) (lf 8781587012478017601562) (lf 123710025113761) (lf 123710025113761)) (lf 70927023726687)) (node (node (lf 8191075032088930599054) (lf 139648178307096) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035271) (lf 8191020978444014092300) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 120958090969136) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 3342661) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 138551351017536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7852499029) (lf 9445453619753585475598) (lf 7852499029) (lf 7852499029)) (node (lf 1144045712696983726) (lf 8781713149551467921500) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6641530511650192507012) (lf 3539315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 1116987273641852972) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298167940976811344028) (lf 130851816718356) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1693419988130267192)) (node (node (lf 51129505521685) (lf 1116999921246863400) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575599) (lf 8560081958509419560968) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 7674638256163890004000) (lf 15772475619) (lf 15772475619)) (lf 1153061709118423230)) (node (node (lf 10625756967207516225560) (lf 95668115193886) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925325) (lf 8191075021639542636556) (lf 1925325) (lf 1925325)) (node (lf 128108474212521) (lf 1622086) (lf 128108474212521) (lf 128108474212521)) (lf 3260687))) (node (node (node (lf 147337511141389) (lf 3293521) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315234829) (lf 15033303136) (lf 7315234829) (lf 7315234829)) (node (lf 122060220809366) (lf 8191246159524894654478) (lf 122060220809366) (lf 122060220809366)) (lf 62129722695729)) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 6493884492663606050824) (lf 1515687) (lf 1515687)) (node (lf 105785658223678075989245982) (lf 8560280123490093989908) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 8255266875)) (node (node (lf 990879889489084556) (lf 107215269527616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691323553) (lf 8560226073697495678984) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081112293) (lf 8117459193125526880288) (lf 134706081112293) (lf 134706081112293)) (lf 70926889590849)) (node (node (lf 1008911880453062808) (lf 123156577386536) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1695823) (lf 8117459182130410602508) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 114362497499206) (lf 1007723) (lf 1007723)) (lf 3277083))))) (node (node (node (node (node (lf 1106053) (lf 3211553) (lf 1106053) (lf 1106053)) (node (lf 6778429481) (lf 139649252048936) (lf 6778429481) (lf 6778429481)) (node (lf 6375989319) (lf 122055186694156) (lf 6375989319) (lf 6375989319)) (node (lf 16846282987) (lf 127556637229126) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3408215) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15839109260) (lf 136354743648356) (lf 15839109260) (lf 15839109260)) (node (lf 6376104027) (lf 122055320911886) (lf 6376104027) (lf 6376104027)) (lf 70926084153393)) (node (node (lf 14429642887) (lf 10470121500) (lf 14429642887) (lf 14429642887)) (node (lf 104465954029718) (lf 8781280757807751200776) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025162911) (lf 8707863083279293595668) (lf 123710025162911) (lf 123710025162911)) (lf 16980598971)) (node (node (lf 52229017165851) (lf 138551888470140) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197695649) (lf 130851011411976) (lf 141300197695649) (lf 141300197695649)) (node (lf 134156258156770) (lf 120957017227296) (lf 134156258156770) (lf 134156258156770)) (lf 70926621089857))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 136351119769646) (lf 11745419399) (lf 11745419399)) (node (lf 1712209) (lf 5682263785514463297550) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 8560280156475442823248) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 7084360455804573614104) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967070875) (lf 84672327663636) (lf 14967070875) (lf 14967070875)) (lf 2056403)) (node (node (lf 828750302635278484) (lf 14228676692) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526441) (lf 81372987424776) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 8781442897289941483546) (lf 70925010329681) (lf 70925010329681)) (lf 141304224719085)) (node (node (lf 88521357582479) (lf 138551552344176) (lf 88521357582479) (lf 88521357582479)) (node (lf 1468229559387799623) (lf 8117206980551277395980) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 131407143526599) (lf 8781713116566119088160) (lf 131407143526599) (lf 131407143526599)) (lf 1157564759124410560))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 136351925076026) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107603027) (lf 8117261024846317568014) (lf 6107603027) (lf 6107603027)) (node (lf 61030076833839) (lf 130857453863016) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 109962437984296) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441811996) (lf 8117360107336654782484) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16712114357)) (node (node (lf 8043618172539944263818) (lf 711654512359882780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 87970057289736) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 130852219371546) (lf 141302345375905) (lf 141302345375905)) (lf 141304358985967)) (node (node (lf 1318945) (lf 98966515908636) (lf 1318945) (lf 1318945)) (node (lf 114362699792520) (lf 84671790792716) (lf 114362699792520) (lf 114362699792520)) (node (lf 66528037642281) (lf 140749300564016) (lf 66528037642281) (lf 66528037642281)) (lf 3227913))) (node (node (node (lf 900803497552822404) (lf 3342663) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 163834346553390) (lf 15302459492) (lf 163834346553390) (lf 163834346553390)) (node (lf 134705007206549) (lf 8560081961807954444302) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202605) (lf 9445804944504986124382) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957885309060) (lf 3449251) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995944616) (lf 9150620994035402981440) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332690034775) (lf 8707754996888236507156) (lf 53332690034775) (lf 53332690034775)) (lf 1153058410180968632)) (node (node (lf 121506840682651) (lf 1144021519279570988) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325179) (lf 120955406614536) (lf 17114325179) (lf 17114325179)) (node (lf 7047258211) (lf 8707655924293503942688) (lf 7047258211) (lf 7047258211)) (lf 70927023841393)) (node (node (lf 106113677910169) (lf 10604118046) (lf 106113677910169) (lf 106113677910169)) (node (lf 1925315) (lf 7305703363693911605260) (lf 1925315) (lf 1925315)) (node (lf 1117020816129196200) (lf 1818718) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 160535408967720) (lf 11543642156) (lf 160535408967720) (lf 160535408967720)) (node (lf 6375989263) (lf 140746884644876) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 8191345269503022563398) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1215997190170861574) (lf 3539287) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (node (lf 6376087635) (lf 140747018862606) (lf 6376087635) (lf 6376087635)) (lf 111225344864161882050265136)) (node (node (lf 18143619751945) (lf 11275427880) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639449) (lf 6493893499862860808200) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 9445777882225291624468) (lf 122610245099679) (lf 122610245099679)) (lf 16846250171)) (node (node (lf 52231030448159) (lf 123158389456992) (lf 52231030448159) (lf 52231030448159)) (node (lf 1153027620231119008) (lf 8707854069482969071624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61029808365639) (lf 130852622024736) (lf 61029808365639) (lf 61029808365639)) (lf 116061638510497148122693696))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 105565196386356) (lf 1384489) (lf 1384489)) (node (lf 184725470322766) (lf 7305577264003856629774) (lf 184725470322766) (lf 184725470322766)) (node (lf 139104127393965) (lf 8781650092559614853200) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 8264898035527627112476) (lf 131404458745999) (lf 131404458745999)) (node (lf 1810525) (lf 8559982885914686996500) (lf 1810525) (lf 1810525)) (lf 8389599349)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 8559955857719852957704) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 130852219371546) (lf 70925010313249) (lf 70925010313249)) (lf 9445872513900345131228)) (node (node (lf 122608365609119) (lf 85772107743256) (lf 122608365609119) (lf 122608365609119)) (node (lf 127008023060679) (lf 5682263784414951669772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1044962122311188646) (lf 108863462883376) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3162371))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698586323) (lf 87970459942926) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567638062) (lf 140753461313646) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10182981059645553156114) (lf 3375473) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11215908654132681343016) (lf 8412724196293774934056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709890928797) (lf 8781442893991406600212) (lf 123709890928797) (lf 123709890928797)) (lf 16443547861)) (node (node (lf 18143888236565) (lf 1135014318951071772) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523358271) (lf 8560009900915381501960) (lf 8523358271) (lf 8523358271)) (node (lf 9445746397716005126304) (lf 8781641055673546145818) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358887615)) (node (node (lf 53330676293663) (lf 123155772080156) (lf 53330676293663) (lf 53330676293663)) (node (lf 745551) (lf 8191048000041778364428) (lf 745551) (lf 745551)) (node (lf 128108608659657) (lf 8781641067768174051376) (lf 128108608659657) (lf 128108608659657)) (lf 3244301))) (node (node (node (lf 900812294652502148) (lf 3260747) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7315267629) (lf 17047289982) (lf 7315267629) (lf 7315267629)) (node (lf 134155184283796) (lf 1163278) (lf 134155184283796) (lf 134155184283796)) (lf 62129856913489)) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 12349513876) (lf 9298185950421209350228) (lf 12349513876) (lf 12349513876)) (node (lf 69825498701855) (lf 120956211920916) (lf 69825498701855) (lf 69825498701855)) (lf 2056315)) (node (node (lf 88521223348365) (lf 1116999922052169780) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751483038) (lf 130851011411976) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315726437) (lf 1310752) (lf 7315726437) (lf 7315726437)) (lf 70927023808609)) (node (node (lf 123705863938201) (lf 94569274638376) (lf 123705863938201) (lf 123705863938201)) (node (lf 8634058124478226382986) (lf 8560081960708442816524) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7315742819) (lf 2097280) (lf 7315742819) (lf 7315742819)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 98967723868206) (lf 6912548903) (lf 6912548903)) (node (lf 16040730831) (lf 9445723834631716569100) (lf 16040730831) (lf 16040730831)) (node (lf 68727060930605) (lf 9445732873716808532038) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105864873598982) (lf 3244381) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4228243471) (lf 138555109113976) (lf 4228243471) (lf 4228243471)) (node (lf 8255135771) (lf 8560289127390813863950) (lf 8255135771) (lf 8255135771)) (lf 958563)) (node (node (lf 88520954929301) (lf 13087653934) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 8190993954647226564616) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194654) (lf 87971265249306) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889607261)) (node (node (lf 52228882882575) (lf 1035953271707844708) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630403) (lf 8707863076682223829000) (lf 1630403) (lf 1630403)) (node (lf 13208337187768711561254) (lf 8707854082677108604960) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 141304358969569))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 3825606697) (lf 12080513076) (lf 3825606697) (lf 3825606697)) (node (lf 123709085556937) (lf 8559955861018387841038) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135037413930401964) (lf 129757136912476) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410574) (lf 7822284264148849655836) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 68725987057749) (lf 87970862596116) (lf 68725987057749) (lf 68725987057749)) (lf 8389566565)) (node (node (lf 10404368998033204142098) (lf 16644137080) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341787) (lf 84671522357256) (lf 4228341787) (lf 4228341787)) (node (lf 141302345490653) (lf 8560181047596826542106) (lf 141302345490653) (lf 141302345490653)) (lf 1139548161054703836)) (node (node (lf 122606218043535) (lf 125354526933016) (lf 122606218043535) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 7305577262904345001996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 8781541988576371720240) (lf 62129454243941) (lf 62129454243941)) (lf 3293443))) (node (node (node (lf 145137145552902) (lf 3227973) (lf 145137145552902) (lf 145137145552902)) (node (lf 1044936280432255142) (lf 126456722931776) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8043744303020015894674) (lf 8560009904213916385294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 8707908158857985982556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 900818893063749676) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103053717661) (lf 122055723565076) (lf 139103053717661) (lf 139103053717661)) (lf 1693423836756607080)) (node (node (lf 51129237069845) (lf 878300894658461736) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 96766150443016) (lf 4228243487) (lf 4228243487)) (node (lf 7181492323) (lf 8707908122574102265882) (lf 7181492323) (lf 7181492323)) (lf 140203773386943)) (node (node (lf 10625612834976808796184) (lf 136349911810076) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1695949) (lf 7305631306099873546252) (lf 1695949) (lf 1695949)) (node (lf 128108608430249) (lf 8707908134668730171440) (lf 128108608430249) (lf 128108608430249)) (lf 3162383))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 138552693194836) (lf 3288702989) (lf 3288702989)) (node (lf 122609976631495) (lf 7674737325460087685134) (lf 122609976631495) (lf 122609976631495)) (lf 62129856716849)) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 1144050653250650224) (lf 516135) (lf 516135)) (node (lf 105785658228184424664186958) (lf 130851816718356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8389615675)) (node (node (lf 720662262378037388) (lf 1144021520219095098) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705503264) (lf 8707754990291166740488) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 893029) (lf 129753110380576) (lf 893029) (lf 893029)) (lf 70927023611969)) (node (node (lf 1008894837821505688) (lf 105564391079976) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15906611405) (lf 120955675049996) (lf 15906611405) (lf 15906611405)) (node (lf 8255299691) (lf 129757942218856) (lf 8255299691) (lf 8255299691)) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 123156980039726) (lf 11342766215) (lf 11342766215)) (node (lf 13893165199) (lf 8707908114877520871436) (lf 13893165199) (lf 13893165199)) (node (lf 13429788191944845590572) (lf 127557308317776) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927828394254614662) (lf 3211615) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61027123585039) (lf 7822122132363240767512) (lf 61027123585039) (lf 61027123585039)) (node (lf 16846135515) (lf 8781695092272004923406) (lf 16846135515) (lf 16846135515)) (lf 2056437)) (node (node (lf 101715631349909) (lf 12886040640) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 9445372551661757775880) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 96767358402586) (lf 1843297) (lf 1843297)) (lf 14020102025499227619436)) (node (node (lf 88521357615255) (lf 1144039662764933220) (lf 88521357615255) (lf 88521357615255)) (node (lf 2654292) (lf 5682236762817187397644) (lf 2654292) (lf 2654292)) (node (lf 128108608643271) (lf 9445732852826087604256) (lf 128108608643271) (lf 128108608643271)) (lf 141304224751809))) (node (node (node (lf 4764917767) (lf 3522871) (lf 4764917767) (lf 4764917767)) (node (lf 7046766601) (lf 105565599039546) (lf 7046766601) (lf 7046766601)) (node (lf 123159329751244) (lf 6493947546356924235790) (lf 123159329751244) (lf 123159329751244)) (node (lf 69826572574823) (lf 129757271130206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 3260781) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 900814494748737576) (lf 62125695688749) (lf 62125695688749)) (node (lf 12839492374438441861204) (lf 8707583860102396117012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 7852564533)) (node (node (lf 120407194837147) (lf 17047249022) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752216218) (lf 8559982879317617229832) (lf 12752216218) (lf 12752216218)) (node (lf 141302345490593) (lf 120956614574106) (lf 141302345490593) (lf 141302345490593)) (lf 69826438225983)) (node (node (lf 8191210140627843104918) (lf 86871887822876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614601) (lf 8781316788803793485836) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243881) (lf 122057602613296) (lf 62129454243881) (lf 62129454243881)) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 3162439) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936280432255112) (lf 139650862661696) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 6241820693) (lf 7305703364793423233038) (lf 6241820693) (lf 6241820693)) (node (lf 1076488969238724782) (lf 9445795936206219739228) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 954858786031042606) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9298167940976811278492) (lf 108861583835156) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141303956283625)) (node (node (lf 51129505521677) (lf 1135014319756378152) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575583) (lf 8707655911099364409352) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 96767761055776) (lf 15504007331) (lf 15504007331)) (lf 1153061708313116862)) (node (node (lf 10625756967207516209176) (lf 105563719991326) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1695939) (lf 8560009903114404757516) (lf 1695939) (lf 1695939)) (node (lf 136904835670185) (lf 120959567364166) (lf 136904835670185) (lf 136904835670185)) (lf 3293455))) (node (node (node (lf 147337511141389) (lf 3342673) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 118211594469526) (lf 9445624756539425865742) (lf 118211594469526) (lf 118211594469526)) (lf 70926084186193)) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 76974940848136) (lf 1515671) (lf 1515671)) (node (lf 123710025195735) (lf 8707854076080038838292) (lf 123710025195735) (lf 123710025195735)) (lf 8255135803)) (node (node (lf 990878240020267148) (lf 1116999922857476160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 120955406614536) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008067021611234) (lf 8707755003485306273824) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926889525345)) (node (node (lf 15235080355) (lf 125355600674856) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 8191246158425383026700) (lf 5436465223) (lf 5436465223)) (node (lf 16040960235) (lf 8191291226307494019142) (lf 16040960235) (lf 16040960235)) (lf 3326235))))) (node (node (node (node (node (lf 1138821) (lf 3277089) (lf 1138821) (lf 1138821)) (node (lf 6778429485) (lf 105564659515436) (lf 6778429485) (lf 6778429485)) (node (lf 7449731143) (lf 127552744914956) (lf 7449731143) (lf 7449731143)) (node (lf 1126030764565946594) (lf 129755660517446) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 918828892453707914) (lf 3424599) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 129754184654988) (lf 138553766936676) (lf 129754184654988) (lf 129754184654988)) (node (lf 6241869907) (lf 127552879132686) (lf 6241869907) (lf 6241869907)) (lf 62129454063665)) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 9445363544462503018504) (lf 1515577) (lf 1515577)) (node (lf 140202833862863) (lf 9445732846229017837588) (lf 140202833862863) (lf 140202833862863)) (lf 17114816747)) (node (node (lf 18144022421519) (lf 116561319690324) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197630113) (lf 140746616209416) (lf 141300197630113) (lf 141300197630113)) (node (lf 134156258181349) (lf 122056528871456) (lf 134156258181349) (lf 134156258181349)) (lf 70926620958785))) (node (node (node (lf 10000343173) (lf 3211569) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 138550143057966) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192783) (lf 5903624714399380570126) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 8707854109065387671632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 131404458762415) (lf 7822284261949826400280) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569883) (lf 84672327663636) (lf 14698569883) (lf 14698569883)) (lf 1859795)) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 81372987424776) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 1261594) (lf 53332689952801) (lf 53332689952801)) (lf 141304224719069)) (node (node (lf 122606352326807) (lf 139651063988336) (lf 122606352326807) (lf 122606352326807)) (node (lf 1468220762757849094) (lf 8559928838321111941132) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 131407143297191) (lf 9445804910420125663264) (lf 131407143297191) (lf 131407143297191)) (lf 1157564759124213952))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289447) (lf 138550948364346) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107619411) (lf 8191048001141289992206) (lf 6107619411) (lf 6107619411)) (node (lf 69826438291503) (lf 140753058660456) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 1117002670025932840) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103322218715) (lf 8191147083631627206676) (lf 139103322218715) (lf 139103322218715)) (lf 16980549861)) (node (node (lf 8043618171440365453450) (lf 878296495806578716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 87970057289736) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564942032) (lf 140747824168986) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358985951)) (node (node (lf 18144022470681) (lf 102265050841116) (lf 18144022470681) (lf 18144022470681)) (node (lf 1044949476249747592) (lf 7305604284502109274124) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282160193960349040680) (lf 8191345257408394657840) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326217))) (node (node (node (lf 900812293645844612) (lf 3162443) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417261) (lf 15436677222) (lf 1417261) (lf 1417261)) (node (lf 134155184283858) (lf 8707655914397899292686) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856946257) (lf 8781713156148537688168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1116998268758130752) (lf 1482805) (lf 1482805)) (node (lf 53332690034719) (lf 9445624759837960749076) (lf 53332690034719) (lf 53332690034719)) (lf 140754200461496)) (node (node (lf 86322065875085) (lf 878307492533633076) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819226783) (lf 122054918258696) (lf 12819226783) (lf 12819226783)) (node (lf 7315693667) (lf 8781442900588476366880) (lf 7315693667) (lf 7315693667)) (lf 70927023841377)) (node (node (lf 123705863954585) (lf 136350046027806) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925339) (lf 96766418878476) (lf 1925339) (lf 1925339)) (node (lf 1117020815994978472) (lf 1900648) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3227925)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 160535408967724) (lf 136350985551916) (lf 160535408967724) (lf 160535408967724)) (node (lf 7449731087) (lf 8191345237617185357836) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478821) (lf 8707854103567829532742) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1216014782356905990) (lf 3490139) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 26941189316623) (lf 16643981424) (lf 26941189316623) (lf 26941189316623)) (node (lf 8255168603) (lf 8191345238716696985614) (lf 8255168603) (lf 8255168603)) (lf 111225898279995991730552880)) (node (node (lf 31338296188937) (lf 13087604776) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639541) (lf 78074452492296) (lf 8120639541) (lf 8120639541)) (node (lf 140202699579551) (lf 8781713109969049321492) (lf 140202699579551) (lf 140202699579551)) (lf 16846119099)) (node (node (lf 17044242358287) (lf 1117015865977405536) (lf 17044242358287) (lf 17044242358287)) (node (lf 1153027620231053472) (lf 8781641045777941495816) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61029808136231) (lf 140748226822176) (lf 61029808136231) (lf 61029808136231)) (lf 141304359002361))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 3288670247) (lf 13423247412) (lf 3288670247) (lf 3288670247)) (node (lf 1513271053890756686) (lf 81373390077966) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135037413930598604) (lf 8707908152260916215888) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10109185061857406386195) (lf 3506535) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 855780697969049742) (lf 756690506821730332) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 53332555817045) (lf 8707556838504631844884) (lf 53332555817045) (lf 53332555817045)) (lf 8121131109)) (node (node (lf 50031738724379) (lf 15436177510) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 8707529810309797806088) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 108861986488346) (lf 70925010214945) (lf 70925010214945)) (lf 1153060609606975724)) (node (node (lf 87421577519247) (lf 86871619387416) (lf 87421577519247) (lf 87421577519247)) (node (lf 127007083520135) (lf 5903624713299868942348) (lf 127007083520135) (lf 127007083520135)) (node (lf 1071984270166769830) (lf 8117459201921619902512) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289417) (lf 117660629778496) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698602707) (lf 87970459942926) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332299202606) (lf 8560289170271767347292) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126824) (lf 8486511172588747358248) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139103322218701) (lf 108861583835156) (lf 139103322218701) (lf 139103322218701)) (lf 16443547829)) (node (node (lf 18143888236557) (lf 864777999202385950) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341807) (lf 8707583853505326350344) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564843680) (lf 8560289133987883630618) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304358756543)) (node (node (lf 53328528777241) (lf 125354795368476) (lf 53328528777241) (lf 53328528777241)) (node (lf 876623) (lf 8781343810401557757964) (lf 876623) (lf 876623)) (node (lf 128108608659625) (lf 8560289146082511536176) (lf 128108608659625) (lf 128108608659625)) (lf 3260685))) (node (node (node (lf 1155211) (lf 3293515) (lf 1155211) (lf 1155211)) (node (lf 368653) (lf 123159530176596) (lf 368653) (lf 368653)) (node (lf 1761367) (lf 120955809267726) (lf 1761367) (lf 1761367)) (lf 62129856913457)) (node (node (lf 5838659603) (lf 3219847) (lf 5838659603) (lf 5838659603)) (node (lf 16376070325) (lf 1117015860944175200) (lf 16376070325) (lf 16376070325)) (node (lf 52232909938719) (lf 122055723565076) (lf 52232909938719) (lf 52232909938719)) (lf 8523849851)) (node (node (lf 121506840682645) (lf 1135014320561684532) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 108860778528776) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 120957017227296) (lf 7852597349) (lf 7852597349)) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 95668786282536) (lf 123708011454621) (lf 123708011454621)) (node (lf 14832771277) (lf 8707655913298387664908) (lf 14832771277) (lf 14832771277)) (node (lf 8255283307) (lf 127558113624156) (lf 8255283307) (lf 8255283307)) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3457321) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 102266258800686) (lf 6912598055) (lf 6912598055)) (node (lf 14027448463) (lf 8560289126291302236172) (lf 14027448463) (lf 14027448463)) (node (lf 13429788193594314408036) (lf 9445777909713082318918) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 96217938911367) (lf 3277149) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449600047) (lf 139654620758136) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 8781650056275731136526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007715)) (node (node (lf 84122774184073) (lf 13087703092) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 8559928836122088685576) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161129118) (lf 87971265249306) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 68727732019293)) (node (node (lf 52231030431759) (lf 125357412712548) (lf 52231030431759) (lf 52231030431759)) (node (lf 1728707) (lf 8707908112678497615880) (lf 1728707) (lf 1728707)) (node (lf 13208364209916567142438) (lf 8781641058972081029152) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 141304358969537))) (node (node (node (lf 1543626759) (lf 3408183) (lf 1543626759) (lf 1543626759)) (node (lf 3288670217) (lf 136351522422836) (lf 3288670217) (lf 3288670217)) (node (lf 1008921229322191048) (lf 8707529813608332689422) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135037413527748780) (lf 130856648556636) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1026906484464451612) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332555767837) (lf 87970862596116) (lf 53332555767837) (lf 53332555767837)) (lf 8389566549)) (node (node (lf 10404369013426501156891) (lf 16644595832) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 67624193450011) (lf 84671522357256) (lf 67624193450011) (lf 67624193450011)) (node (lf 123710025212065) (lf 9445624763136495632410) (lf 123710025212065) (lf 123710025212065)) (lf 1153060609204256988)) (node (node (lf 122608365592719) (lf 10201464856) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486430125394151096454) (lf 81373255860236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 114361021104176) (lf 66527500755045) (lf 66527500755045)) (lf 3318163))) (node (node (node (lf 145138219294726) (lf 3260741) (lf 145138219294726) (lf 145138219294726)) (node (lf 1044931881915957384) (lf 12885819456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1744981) (lf 8707583856803861233678) (lf 1744981) (lf 1744981)) (node (lf 140203773255855) (lf 8781695135152958406748) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 810742498443296812) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298167940976811344076) (lf 127553281785876) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 13872528070710125199416)) (node (node (lf 51129237069837) (lf 1026927928699289640) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 8117360100739585015816) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 8781713113267584204826) (lf 15504023779) (lf 15504023779)) (lf 1153061709118554334)) (node (node (lf 10625756950164884652056) (lf 138548935098396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1679555) (lf 87970325725196) (lf 1679555) (lf 1679555)) (node (lf 136904835899593) (lf 8781695110963702595632) (lf 136904835899593) (lf 136904835899593)) (lf 3211535))) (node (node (node (lf 17985404941) (lf 3244369) (lf 17985404941) (lf 17985404941)) (node (lf 7315267629) (lf 14362214486) (lf 7315267629) (lf 7315267629)) (node (lf 122609976533143) (lf 108861181181966) (lf 122609976533143) (lf 122609976533143)) (lf 70926084186217)) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 1396149973103722518) (lf 1144052852273938544) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 105784551419033653416149022) (lf 140747421515796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8523833435)) (node (node (lf 8117288054694580748428) (lf 954870336271843392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268019740704) (lf 9445624753240890982408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 958565) (lf 130852622024736) (lf 958565) (lf 958565)) (lf 70926889590897)) (node (node (lf 1008911880453079196) (lf 13423149096) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14832738445) (lf 127552744914956) (lf 14832738445) (lf 14832738445)) (node (lf 909419) (lf 130857453863016) (lf 909419) (lf 909419)) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 125356003328046) (lf 15503532199) (lf 15503532199)) (node (lf 16040845519) (lf 8781695091172493295628) (lf 16040845519) (lf 16040845519)) (node (lf 13429788193594314358828) (lf 129756331606096) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 927837190347636870) (lf 3318163) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91277957943850287122137102) (lf 7084261376612771282968) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832853147) (lf 9445777878926756741134) (lf 14832853147) (lf 14832853147)) (lf 2007267)) (node (node (lf 101715094446217) (lf 13087801408) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 5682263782215928414216) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051153) (lf 8117360110635189665818) (lf 53332690051153) (lf 53332690051153)) (lf 141304224768237)) (node (node (lf 88521357615247) (lf 126456924340326) (lf 88521357615247) (lf 88521357615247)) (node (lf 2654308) (lf 5903597691702104670220) (lf 2654308) (lf 2654308)) (node (lf 131407277777095) (lf 8707908125872637149216) (lf 131407277777095) (lf 131407277777095)) (lf 141304224555201))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 125356808634426) (lf 31339370061833) (lf 31339370061833)) (node (lf 123159329751240) (lf 84671925010446) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856897071) (lf 130856782774366) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416622121) (lf 900825489865179176) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839366271999406669852) (lf 8781370836397368541204) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980582645)) (node (node (lf 102814874558611) (lf 878287699444989976) (lf 102814874558611) (lf 102814874558611)) (node (lf 16778772667) (lf 8707556831907562078216) (lf 16778772667) (lf 16778772667)) (node (lf 141302345474257) (lf 122056126218266) (lf 141302345474257) (lf 141302345474257)) (lf 14093889002893577404478)) (node (node (lf 8191210140627843104910) (lf 92369446043676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147913) (lf 9445399575458545303564) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642341) (lf 127555160834096) (lf 66528037642341) (lf 66528037642341)) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 163831125229612) (lf 14228717652) (lf 163831125229612) (lf 163831125229612)) (node (lf 7852433429) (lf 96766553096206) (lf 7852433429) (lf 7852433429)) (node (lf 1144045712696787118) (lf 8707908159957497610334) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7822230220957885309074) (lf 3375481) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318457409704) (lf 7822284277342989189172) (lf 97318457409704) (lf 97318457409704)) (node (lf 9298154428528259072156) (lf 8117459186528457113620) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 136905641238713)) (node (node (lf 51129237020685) (lf 1144021519011135528) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 8781442887394336833544) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 8117360113933724549152) (lf 15772442787) (lf 15772442787)) (lf 1148555359906676926)) (node (node (lf 88521357631641) (lf 13423067166) (lf 88521357631641) (lf 88521357631641)) (node (lf 1794255) (lf 8707583855704349605900) (lf 1794255) (lf 1794255)) (node (lf 1117020816129425608) (lf 127556637229126) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326223))) (node (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 11812577420) (lf 138553498501216) (lf 11812577420) (lf 11812577420)) (node (lf 122060220711062) (lf 114358739402766) (lf 122060220711062) (lf 122060220711062)) (lf 70926084186161)) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 76974940848136) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 8781641052375011262484) (lf 140202833862875) (lf 140202833862875)) (lf 17114833147)) (node (node (lf 990879889489035404) (lf 1135014321366990912) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197744801) (lf 122054918258696) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008067021611234) (lf 114359947362336) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926889525313)) (node (node (lf 15167963299) (lf 11275206696) (lf 15167963299) (lf 15167963299)) (node (lf 6376005711) (lf 8560181039900245147660) (lf 6376005711) (lf 6376005711)) (node (lf 15906726115) (lf 8781587036667273412678) (lf 15906726115) (lf 15906726115)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p33591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e421e47d3908a1f4a7ecc52f08613f563a5849907ee05cc29a84d91faa1442403c8c7100d3f5e40c88ed1049224e47788929fab118c23e4fd3808e11f27e8c515094211f27e7c0711f86001404e4fcd89321d2c29a85168e5f1b243974fc780de3f1a7e5c07301661cda7e4c0711f8f00fc04e4fc5816612940a14fc387ee01c47e0c17101053efe2cf865c916b22d41cf4fbd80ee1f243e588ed11de1fd43e181350002015a7ddc52f1c711b7e36f86a89f73053c7d180a91ed51fee46387fa9f6f1d2c28b4fb584723bfa7d9c3db07aa167c32c4e918c363a4403d4fb186fe0e141824faf9c6214ac6c34fad880238fa77ec2411df920a644f88289f5706ac2894fa990fa226421583cd097d3e9e00b800907f202227d2c251023e01a27d1c15900ed3e860338065065604927cfc1a503520c127cec2151cd93e6e2958430917f227c45f4519865604a228ac51907be14527ccc3e107ce144a7cbc0ff08f53cd61b28f349f2b1bbc3b286410e7d3e4e02a87d58faa23b43e04bd197a2055c6af4f9180e601c449ac2fd05f2070a469c8d3126921c643883d29f1f214c43a4f8d80f23e2e2158f898fa6211443e4f8786be0e2a7c2c0790f9a015c3e2c8dd0f89244613f89109f070abc11386589273115c26b48f9927223e27c0c8ef11713d8e03980711ec53dfe42482ea9efb0cbc762494582ee25127bdc15d1a3d3de64238f7791f623e27bac491032604d27b9c1ef071d3dc605481349edf1f5c429c8ef10a53db678a839e9ed704d474c87c89ed33d9c03b446d8bba11b27b3c39d1ecb1f4c422885a9ec70d9c157830303713d8643088dd0fb123de44d88ed10e52136426884f11ed20c647288309ebf031c17541c9920a07244844bc180e601c40378bdb1782064c5cf4f5d843e16b27acc35b1eb13d6e2bc86a8837f06fc1754f31865a3cc27acc21b05b20aba372c5d90dc93a0610d82b899571a943984c2786d21972441c6b11d121b6c49c888290670d9474047bd8f7a20ca48ec6ff0ead07260e4891c977701cc0378c271eb22eec0a78caa9eb301cc038818b030a309265dc8f510fd32863dd8112984f01cc0388c271976064c650483585ee1b6c41a893991f6237a469c9390ef6247240bc8d3102d3d5e03980710a1206ea740c0731d013d5642588e391ca238a7a9c6c70e611eee3dd88e89ea3205c46988e69e9f053c65241bf905e23820ddc1bb060206fa7a6c15517813d2e3e588ef10093cbe1b58f2e9e9332940ab8cd29e8f1b2c3984f458f7a21327a1cd4b1822053c6c94f2f80e601c40818f2e9e832224456c8d311593cfe3608f3705f61b9279ec6c506461b9279dc8f50fdd23563f681108f7f1efc46a869a9e733ca43f64f378aae16b2424c849105f23d44174f358e161d6a799c7bf106a0bda40ac8e51029229e47d88a69d5f044417b8eaf0fd93ade2218eb71d113cc635f86e491a3234c4684cb982ba32823f8c157029e32e23ddc7bb0fe13cbe28781c29e5b1c2c3544bef84de09c45f74f2b914e23ec3f64f2991f6220a15ac6ff0eb10ace15982ff05693c9e06588570fd3231c3f44f25889611aa39bc49f02851cce39b869d0e652bd638283428b0f1b04786457f8d8e1cd4351857e8b031b2439a4393844615742d5412b8b021a7c2c3412382560bf4091438f87260be41c74af385f20bfc12c4ae795ce2bcc3b48af49e471e64790c35f0eb53c7e09481271e3b05b478d40d781ae3c6e037802901053c6609481ad06093c5e1c1837d060922d642c85c70f6f1edc45a4f159176215646e88549e270bfc1c5482387ee00a40b98082853f0a7c17b882311ca20e21dbc395076d11b619686ea88d311a4350846c9e231a7435284669e1f03ec094425d843e16ba12bc25705f60972786c32d0dd13c2e19786ea9e130cbc3744f0780e2027a782c5570b553c0e36086e29e0311ec352875a9dff09d477ec079059e1f2c47788269df701c404e809f00ce0194081836706563a0a77cc67b08813a3e0378e8e9def23b440c4ef58f9221441ce845700fa052c26f4ef38ad60e7a778c7cf1ddf231c44b4eed83063bae01d8409011d3ba62ba839e9dcf08f402b481f8f6e207a772c5fd07d93b8e19282529dc30e7c3d9c7b310a93b7e42c8811913e204276ec4a10d513b6e20a841705713b662fe86329daf3a54130481b91de206a76ac03b1da70a440484e959d2a206a768c41708753b3e25283ec9d9b105432e4ecb846e3b2601a80569d8f17dc14682609d8b1afc3734ec384723b062b8820a9d7f093c0334ebd865a094a75dc32b04a93ae62388eb78d36221475ac8f511ad2036105880d0f671ecc3e6807890bb23b442e4eb38cd21862758c5f10c313abe47d88349d5b0a2416f4eab903223b43e44ea980760242753c3f11d4b105421d4e8786d61bfc7434ea381223a861e782609d3f1f2474ec8ed0fa93a6e08c83049d3323b43fa4e978fee3a5647787d69d270a641304e91917e227c3e84e8f87e60212746c8dd10193a2e20b809e888315b430c443f887e0f5422048a3914a228a744c44308e13a1e28487910eb5034e06780d300453a1620f86609d07087c1824e818e160d0273fc423014539f61a581cd06ed39ee32a8e79844e16c273bc21f0b5539d607d847a9ce7093412383049ce301341dc4e6f86120dca736c5530b25) (ReplayFast.packedGroup 6 0xa6482f50f387aa0f8431950f19d560982877c09d008e0c12876ce8d0f9a01f2875c71309854256207909487a71fec1e947b9806a1ee442d839ca1d3090402b90590739439e24284be9d37048474d50e588ee041a871c85b21c31f4c03b50d98ae2436286fc571073d437676490db84060e7a86cc39f0b16214486bc85d075143563648730a1a721743e050b1a162430a868c74b1f65433e2ba900b0c3943360228064a1971ee442d50c991ae1d2c84950c7903e0982862c74b0a21430e05481550269430618290bf81fa040401150bd9d3a023a85dc7d7011d42e60d08147216f0cfc7fc86a50d3a11ac26f50b59dae0252859c7190cfe187a858c7f520f542be3538584a15b167c1d950aba0ee2142767c41f1d9d42a638c867f0c35429e2f8828b04c142962f890a38f7221c2850d059073d427e1ea8082a13b001404e509b8aea410284bd09704c1426644884bea12f20844385095805e3b4a742c74b0b3e0a24742509387ce1962848c38703f1423e2e08056a11b0584838508b8d4a11f2844c24f05c5421e3e4807aa10b12144385083891604da840c38705c541fe0af807ca0230584808507d894a235a83dc45d074141e62428836a0ef122c41b50758b160ea2839c8c910c541c60598142a09f0dec827506f8e7211bc28a502582364092836c2a91e0d41ae73982e29f7f106c7df4f6b89223daa834c02f011d419e13c80789fcb04547f2506588360ed2831c2a920c3108c050505f805e0242811c41d0096028a808c0b301b916862d0822a9fab145c7e9c70b06ca0cfa7e6c2911d513ede0c98f751f4b00040474f198bd60a443264efb8b3e0eda737c24504960c12709c41d009602726fec02f0f923a740484bef88423f4a480c41f1fa923ee07b8f1891eb00fc77d48f381f63f92477c3fd085923b620a8fea91cb108c81148dd883e3f6a46dc0271f49236620f8ffa91af107c7db4755883e1d52461c26917dd1fc60a987f0914b0d1c737484f909e37f244fc4212021213e1fe8e12908b107c7e64843909e210a3f9c84f0fe51f8e47287e28f7321143dc4821908a2082409c84510251ff642287fc8fd721143f547df908a1f7a41dc8ef1075000e4778002901723bc4054497914a125a445c8a5111522064528880913723d446b47af91ea1eba447c8f511e520fe47a883e815f23ec057486f913e24023d8c8dd0f61218646e8860906f23b441b47ad91da1eb2436c8ed118521ae476889a8d37236c34d486991b21a6a24bc88f092d0f4e43683d290cf21ac1e9483b90d20f4a41cc86f07a520de43383d285ef20ec17b47e390720bda3f0c83705ed02be3f080ae8f5f1f8c05740038f5e000a3dcc7b900051ed63da80028f631ec400147ad8f5a000a7cbc16301060f640a14ea988123aa27cac3571f293cfe2288f968dcb0cb437245cb8b963cfa39bc0730e6d05160398144828301cc0a0414780e6051a0a4c07302910ee61ca83b887670e541d9409b80e2026a73fc0711cfd028e03880a29ce30e54738414380e6050a22ac39708a9021e0378086811301bc044408180de02021dac395076915861cc8560813b01c404e4e8b80e23a2a042c06f0109020e0378082813f108c04f505d882e3f222c3c5d90b0d208e0378822a0b7115c26c4f6b82a602a47b5807ca0b3214c3e1505788360fb2716c49d1c5941561ea83df09b1414e15083049193227c4644fab8842126429b8faaa0a3108c154865ca08b046c822504f8702411a826c27b0aea3b82825c7c30fae01540478109030207d2823c041208d41262c485e2a08f010c1825045a08603727e0c06f07ee3f02821c01100c541061cf8f150c313fd603783f702e23fd23e3c8450f8d01b6127806b80d60014036503f87de14fc21e4eb585ee1a6c75a8836813f01c402482ab013d40f60d783049c5b126c3544dfd9bfa10142038e2ca0770944182483d85ee213c41e47f791de1fda81cc5e70bca155c2d850378dba1eaa808c071094a06cc8085035a0662f4c5e2815117e940ce819814f02ba34a2819cd6f2063055c68a502f8f861f2e47787caa05b0e5c1f64fc586e237b2463c0731f89225e44b88c710ad40ae24c84d8a02340440a150078e121d6a40cd007103140a6070817ca04f00fc812c02700c5408e3a682ad0cbd0d061b18340a0430fcc21e501f94ba29443b68a58a03b14b42604f3b8d523cec1cc83ec91572394455482b908a20aa80dc7a70e6a1afc3d450198dc20c1280bc6e10f4940561208ec891af235c34d50138052059c05980e2a023004404e4801914a2002807c4570739403607b8fa0917322e44778874a01722dc476881904c13db61808388888311042b58f6ca013040c23e47e791ba1f9a3fac7f5200f23b44284fdf8a663f7a443c8e5110d401610d82b09fa701c4289809d08963f4a7f1c3f700de3f8a801c7f511da200a404c84510113cee30286030d51028603880a09bfb384c6ff840b1bf9384e20083ff1c2521fe79d887ea0030fbc2a084389fff14ec21e4fe382e23f8a7fec10901b93ede29e8fb68eab1d5428b4ffb8e96197a7fcc705067d3fde1cc86a89feb00940414ff3864e0e227f8c52109813fbe77b88b69fdb0f347b84feb8a8a10f27f4c11b00c93f9e1f7854108793f9608e83049fc70a040434fe1851209827efc3ef08793f7601f8f069fb7)) (q (ReplayFast.packedGroup 6 0x19b494f48638b8e1edc431529fa47623ba94ec529253719c4214529988aa453a94bc5e90e2618d294ac51f0a524a4e34588cf252322ac44386998b261a64238528f842e0982946c5fd0c5d462e2fe918b07d948263e28ffca3c700d42429208a0e3478c838528b806a468c3e1885f10ea01541d3842b0216149c0e780771ed21f3465d88550d760e7a944c4af07394a1e0d581f8a50b0f9c319528382ca136624f84d8a5030f9c26c527f808e3c5a93ec6d724f73d541b95279814a1cda93bc02902e6022293ac4a502ce41c2939d26f1f124922938c46f218949be0ae8076a4db4914215526b82e245c2934c49f028d431620f90c4a4cf42f43e0526582c2068c838514f8c6e18cc380914ea4c710840d5809ca35b10848d652618e52150c26e925f87ce18ba92ec7cb24b709bc03c5259870e0b9292bc52b24ab060c929c403249a10aa928c7df10f9493e41b8872a49b21cc74e9068902709c440950bb815242ea925c183011d4926295842a902719e42f8856d0c32082c40988c0a48f19e48bf88ef248b1f1c43e5243800649063d787e0a47f08f4137880ca47b00d48d152378e52135a91acff90291454e1fe923522a648da91dc86110ed44ee2fe82a90846027c89d8632a46f00d43e1885f246d48e62108512a46f0ea42de8ec8a46b23bc919cf8900f148c6245883aa0c706ac831522f859e024c412ce9d104948b629a84dca45710340c58092a45317f432f52279032098a912c7df10e1488e20490691ede0e7a463c1b3118d488636782eea43f473416a80f7204d3b7e76f839ea3530a248d4521d8cf6110290dc5f1212d3b7e76f820aa39309b48e45219869e0a7a90bc22d05bd48562b18ed8a27f101c89f5213a37248460da809c80a70004029520f8aae1aa2906c83d11d5482e2ba83a09ffb0e747fe8054a413122424383a700aa03b49044ffd88ae3ff2904c39d073e0e9c1d4845b0aa63ae2903c5f1107548162fe874b0cb1480e7e383671fb9480621081b71f8d47fe27b846f076947f61488092a3f717c41368260a3f317c41305181828e46040a148f5883a01141db88f507693b4e2078ed2a3ef0fdc0b58082a3eb1174882889721cd47ce38c852d098947c618786d6a3df0a6475451ed86060ac28d8d1b10e6d47ae42b885b0fd21f1c8d3d1a70195479e01a91e6a34f000402a470b8152469a1b2c70b06ca1d628f4c02f23cf45dc8f2d0592209478e1b18146a3c310840d98fc6a3bf223c38e51dd84fa021285ac29921691f6e0c585230fb546b60d984a5013a02841f68011054a46b40a451db806a41d48699176a3b3439c8c691d78fbe22628c8c02f2321475601791770f861f043fb8e9d232140368068064a3a7060c83450bb8076060c00190baa3a3088c2ae81fe9d6715d475951cd807e46e473791cca39f0c148e6c11f204d472e081847e9d6717ac759503b849240ea8e4c5f11df1471e2058836a37302748dc8f06a2af455c03e51c58952470e1b0833ea3830aac1568304a37f118c8a851bd836a06dc18251bb88de0e928dcc36720a546de228847ca1cf148c87351b582d246ce0598146a36306c48d7c3ed028e46b6386833ea357126426b51a98302028a05ac0b508ea1152421c8430d35469e0c291a5892204d28d1c159223e45da8d0c5f704c1467e211809ca0eb101c83a4495836240f2249c493092a11848cec88110d132ee221847108c232ec442519b9fa6146a801c83d111a11c47448487097d075e80181d6a333047c8235197907a22328cace95012545ce1ca91728fb746340eb88070fb5464e0278304a31b10348c6519183063fb67f6808ea31f02a4065518d8316023a8c5c3992249462601d84090306053c8c3c08f1d3e01da8c2c3f50e56119426f51838bfa3b3e0398ecea3030d8c7fc517f847a3b228bec02f00a945ee2b59179a2ae01da8bbc10d00a93bee20d8efa9d470a2c7514eb5804a020a3dac81f0f690ce619a83391d6945d62cf85e2a2e717f482b517187f209f4043516f9eca41ea8b6c7291d8944ce3629132a2d745547545169864a09528b3c079145e08044fb5165881a064c04946d181b61b4406e43418e0a0d028b1c1ab08423f228b0c423013e3e7c7e4515f8a8613728aec46f0b120ee2836c42320d9456e13a91598ae23b828abcf65073d45563eb91538f9601e28a8c601229f17fc354514d81b6037436882eea2971b3c17851498152054c7ba514787520a242c4865ca28b09bc749c5f71d25450e1358078a28338b4354860107d944fe2fb883aa27b158c1cf50d9880e436289dcf370cb944e61168056a26f17f47df5135a12a1f540295115881a4452899c3230dcd03961d48f611d51037e072800901bd44c613a82371f0944be11e90df225b416402b512b833e028a894c4a70d51449e83182a9013e06a40d28f9f1ce60e04171512587ea18bc816c72b0e4638b481686a8a247067c846512186c23fe288fd02f00ed447613a8ecb223740bc03c511982be11747b451178f96214c3e290dda1ba01e288ac193011d444e74e90f8a223108c7e3510f8c962314886c81b1d8d442e7378062a2131c94354510787ea1ca4317510588ba0e72881c44f0a1611ea880c7130c5d421e77b9086a1ff1eac3d490fd8dfe1d7a87dc3650e161d7a7adc57b1eb543e61458ea8a1ef3a8482f50f5881e) (ReplayFast.packedGroup 6 0x501c62781851909501e0c981831b0d501622e8d3ca80721544334929925624a40115401833e058c7cb808300220f5404e410186ce01940338101201a047c10d8304a7ff05ac0dd53fd9ec241d2450c8a109ed3dd60c98f751d2e02529fdc32b06093c2e2368f0b00c54fe644984c0a7ef067c888407b82ba01ea952d2a511dd4fd6167831105a14fce0b5808885a708dc13a82d2a6df00c49b753f182ce3c6a7dbce9d1f6d4d5e2069356904b4efc41282cea7df0fcc78e53ed8a5610ba9f5c7210d514f3e01a93cf11dd3f3e21081ab1f9d4fa619082eca77707fc0114649809621ec9dd88c907a219229f3c04500cd4f9623783b8a7c700ec83a53e1807e427c0ef809aa0ef17dc83b53df8d4a1a7423553dd85524b02927d24f0851423601b8187011d1cde059908d094e1cdc368846701b94f6e0098393076d4f662039394a7af10441de93d5808a0eda450c8a10fbe023a9e9c1090a3a07e29e8c403005e10b49e7d24500ad4f3601f8e8aa797009474753c9806a3b248699074a78f00fc12582451f3e026a9e2c3f702d63ad29e1c04b1df54f06058811701c14efe1458090a77b108404e53bb883a21ec43988c910d613e427a818108de028c1dc82890b12193a9dcc1e31c254ede28f93b587fe10ba9d9c29926814a2e1fe928aa50b0f6494253b1879610441e4529d880244147c7929ca75f0d4441e53ad8316499a9d5c18920d14ea6211804b0b4a0eda9d3c4010cce10ba9d2c68708614bbe20492eea7470eec21b850321594e861f8843aa43b17c490e539f880210b29cec5fd07ea4aac80383eca73723f43a05399a65e3bca8a3c03b1d3a21748a38090a62b122c0a88134a3ff12144358e9d0a4646340c5802d23fd4bbe42e8e9d00764bbc047846f26294a3e9478e6ca72f00bc8975395806a0ea221cc5330871416e0a5905a897b0e7444b84bca72702740fc804700923ec29c8c10308f54e3e1f992e69f4301941da80fb1f414e360ae90e18982438444c538b87e214e421b53898356384a91bc4990a6a48da985d30b00f5486690c8262a70f1a1c77e538587ea48da95dc30d25754e0e0788e88a7030c3c36c537f87e63ad28c9c04d232513660b584d8a6fb21e43e4537b91d61b6a9bcc68308614dde01784030f921f3474e87c526eb0244047805700aa03ac1aa8213062e3aba9b9d26d00a94dc601a8054a6df00cc799505787fa17b2558c44308c12a961ae81bd05fa0e3254dcab1153603145524f8b9f1601da56fc68908612a960618ade95372a9454d4835872a415a119c5c3046620d27c9cf9320d12a9655280c9154d4db60a78076a6d7012c20e83b4a15b106c8565369864e0e329b3c30105f204a29b2c40126c719d421653619dee097a9afc52708554d7620492eea6b73e7c82e4ab5935a271406389ca95632a6c55880c715694d66201842aa6af064c8345355882e02729a9c3f702e2021a9a8c41723714d3e35886d8a69b14241b5875ca69715c42ba8c9aa6930c6c07587e2a4cf00bc9338056a06f167c32e82af009611ec1dc47278e4e40da9a3d0a100a903d607c80f500454d167c7842aa687100c0485341880600bc7c980909f6f21cc21648799d323a742068fb68ff71fec43c533f8af238b299ec5a507714cee07e8022a67315d460e53378e4e1b3426d5335805e02323dec7bd0d354cce2018092812b00ec2048094a663100c216532f9f1e10b296ad2d5085947c635991f0a65b238c467532b8f660e72994c02f00ad4c9e02683b6a64b3dbc75453239d2e3dd2990c5cd1e6d4c7e3e48078a63b105421b531b8bd6100441b53198d0210ba85ec02f217a1f2298bc1b320b94c560c08512a6273e9409a531182ae122c09a530f804a0192986c15f0bde4c2e77884bea613492443a930790a64412982c48507fe20ea981c7cd0f96215443a839d0856115c28e84da89c300ec1d444db89b60f64270530186ce0ac297fc3f3010547560a691d4a5fb0fcc21d4101820203dc0324ebb80ca019c10d8ebaa5f73bbc26251ad836646b400a809ca5f300948ee52f7882e10e297ac40b0e7613e2979c32b04b14bc60b28736a5df00ec1d352ed9d36442a861c48b21854bae2118fc8a5d3225c26152e7877a10e23fec7fd11314b961ce92e3912e12fa823c11b004e0dec1c0914d208e02c488552e1833e027296fc19f20b94b761fc8f1aa5b73e2421750b9a172050a96cc7d100f14b5e2f882628bdf057c03b45ed806a0e9a0c7c48b10ea21cc43b885310763a743e2839d0bda17bc047805500ae116c22c889b031e064418b82130fc14b567c7839ca323055c03b47e5821a053405480cb0fca3a7474c9190a13f009484f8fdca3bb0fe48ee52d388463f7231bc69d0dcd18c631883db0c6d3c8e37f85031e4505162528144a5a3008c1108304a59f1c0438183eca59b0d5c39f52cb8b6e39b2964c2ad03520282963c3bf008a3bea962c7a90f4e1afc78652c383de0e32960c04b083a3c1a95fc6ef0e7d4af634e86a10a0611ec180875aa577031c08848f787fe10a447b84f4a5730f3c43b842ca56f1a0447752b5880610b4959d25101214ac62fe8634a55f1bfc3ad52ad87e210da7f8c4851fe148960c98491244a023a955c499083e0fb2954c27b00f14a9e200866d08594a969288ea8a52b10ac11880ed25294a8e01a92a1a0ea))) (q (q (ReplayFast.packedGroup 6 0x4c062ba82770c31308670993012581230ea9b8c211186100433a910f8bee0a34887553784ee302c7598fef1d8d54d6146864aaa67059ca2050518bfa41428dac49f2369346601f804b079132e615280a106ba0b823f8c7f1197205640af8d1899731fc465c8ca8aa6339e41dd85aaaa5f54bc0a34f4f82b23d3aa97c0b922a154b60bf94e502f53bc60ab952b1de201f2908c047242154ae2458157098154a60088148aa4f0e541e38922aa4b0f641f38634aa470c0c02491b8aa430a94050551f9ade057c65a52e388ba4b8c8824f679ece01f2a8ec2a50352026a3fad1050fea430aa8dce9b00d554661c38decaa2f0e0412682e4aa2b046c8134f659eca4412919d2330859537e28f85291b394cee2b88ede9d070e4c96082a5083a53548e64393a5820a94709841d007e092c1c9805f076e0ed40818e828727092c12792c1054a0a84709841d072a510c01f88f529be0ee41c9933aaa2700fc01395118786019aa87d1a11b2d45061fa9140aa1b2e143388b86aa170574873550987ea18bc1f384d6a98b0f54a625507880219b42145505880e17b27fdc421055217f47fd5503a96a51aaa80c491106d471e24285f7238d484e210803f242504de2488185026d3afe01f80271d7d53fe2008cf4a9fb158c31754fb884253e60d9809c9273147449c54f780220272876c27521da3b0a894c4a9225153d601f8fe8a9e70e7c42d87d322854ed629393b4a9e30e74a77cf8f086153b69db8f89228553ae43a93b6a9d3089c76285e09043208443e54e7884206ac05054e581660522877c69d0d46160a7cfcf9f21dd538e519863d1475538643b946ca9bf040c18250518b3e4142a6ec2df05c20c9412c533b807e01c4737805f2675536e3638582a9b3105ca6bc3c12741535608b9026a9a752d447754d1a8ba21caa67cf8f28d952862b894a0a99b03dc092473782c21cda9d1c411274548962069224a177102485d50cf84e2433a5f7ce1317dd49f6165927ca32b0a648ca53ad881a4eb2a65c3fd249149861fa9260a193107c8644f198cd23c62a1ac3c11d7d3fae1f98feaa5871ddca1a521d84da4872872c31d2585013602690e48cc30d74330543b8b6a50ea9e0c0272781138620484e08e830d4c3a0538f88224e3a9c5c41327154cf620d933ca9930fcc04352c988464b2283ec1a320f93e762dc8f9ca4ef0fdc93b54c78f363df2372c6c10dc953161f08634a9871fd41cf54c187e218caa5fc5f704c552f654b8a5d0ef62a62a5dd4b5085952e63d687c100ad52de1ca83eca96b3e3c1cf54a587765292a59c2990316465296cd145103e4b62a58c0f7038152be2099472a95b104c29d9472a95710441de843aa953127c0b284dca94f3df42f354a588224e82a51c37105a152861cf8f8f254d527e45b861ca93b121427b549b88220ef49d054998f621f62a4bc02700c95036a069011804e046c8084c27984e1962a4ac411077a4002a49c5570b9e39daa48d16f0bdd4e6633c9398a0b70e7482d80769f9705a47e5548f87fa4e52759c2771d655236200866d2846437a8fac15b23e904be054885910a2215c40f88370fd2099409780caa917148c242930ca7fb15c48bc4fe9804e3fa276ac03b08124ff476a5489a0ba4c049e6548785223bfa7b2cf6520fd5216373869f0d8216c42f15483865e1b9aa40c58b116951fe13f8ed8a54b1a1c952547d804e4112a3dc41107691feea3587fb0e153e86012804508220ef47d0547990ea51de40d828b23f551d60a183df01393a36746881ca8e70fc421e5471a05e0162825c02f209551be26383eca8db0ffc28f842aa8d70ffc9af5469805e4632a33c485098148fe2b8923ea3630fb47fbc3971fed44b6120912d1de5469e8f681bc9f5305ac24f83f300de105c97f8009001a46c2385c14d0e151fae295845d021a056c7d487c70fd6469aa32c167118d463e0a6918ea8c708dc9e75461a8221f02a2fc4010cce10b290bc289242d405680a902f20cd51762428405106d516e32e865b06d61814a2cc5090eb549962529264a8af12142615455881a47faa29c23d27a14936201924d24915146428885b10aa3a743e388770122015c160842c89b30fdc26c4ea3846e09a40178ea300ad513e11b93d0a89b441408848a18316103429184851141512e20192489d471f0474e87c310363a8aa24c4130879511e0f38064a88b12148e35443807e41b27bac0a91ee919860f293688cb719841f0865aa13b4bfc20b909ca88302cc0a0543f8ca6195c1f646b58d6a1bd4308871c8d7b1af4175543d89d64e0aa1dc2170c7e39b2a1cc6af0b860c6436b541586a65052906c0eb241950de75591f8a4fb0c442e286b30f0a49f2a1ac6ad0b8a1b5aa19c31d281150c63ce83291d8950be1388bdea7031acc9c0542d8c821dcc37c92cc8ebb0da43ae542b86c2197a85ed0bd00ed50a67bb873ea84f223c4705195881e4654749542584e23022a11cf8f085d50862b1845707411d0637c8740a83f062c69f511f805e447c02b541d84d636a2a0dc56322f1505637c84ed0e811b161dd8efa80731b14a0a4037806e00e43f1541986ba0e3287bc7c91d3a1f4440f90f6a82f1a1c216541586461ba2a09c3230d8a0bbaa08c409228d503e14482e2a81b115c137932aa817502c0a78153196d502e65381591a2d502636582eea80f) (ReplayFast.packedGroup 6 0x4eda6aac6812b0d33965c1809f259200fc0128ff522220694ae68ce50d0e35549fbce9b2076018a6aac02527ee44440c08d550fea3424ae7c16d05020202672d5cd2b9e147c1ff92c9085221d4429956b2ba2574c9638ce520765452ae9c03f013e4b2474d8063045a570472155d1807e027c96483a319e60c14a8a8fe904a20f0aae7c03f22c6027c9648e9b060a018c11682512b82397aae6c03f013e4b2474d830500c608b412895c11ca9572e0958a82ab9308b44098dc8ab8f027c9648423063a3e7aae2c28d0bee425aae1c87528d957062b882691dbd06a620e83b71c26168c0d481a52a3740eca8d5403a8063ba2adfc5290861223644687f3289956f67f280dc9e573e74795944cab4300d4ad055bb90ee1f1476555a1ab42015a440cab111023e72adcc491240d56862f683a926e203b4ad042b58f260ad2a11d423220956ce352875e91870d6c15841b5918606d4ad98db6ab6f17aca2255b5889639d406d55b396f2567470f55b18b9a0ee2ad6c85d23c620daad1c59b0cb1567e2f58407107556762ba8277046e3b7a947c88b27053ae622d84591d7147ae086910508ba056c8f541b59186563cacf81b5251e10046e1528fab3e56b40da954f251d563628f8429260a21d2947c42d10d3199c6e14497892e21a20dad59f1aba567cad681b52b19424e90388749d0b51ac6e34d69890a481a0dad5b12b5a567c0da8d5d1d0a2404774885910aa207c43b84310cf219f46b44e85872a01c41fb92ab0bd23ba442c885110aa207c74c88771d0a0f34849867d1b8a21140c081b31a3a56747b88cc2a12715d413890409d0b4e64215852f1ad336fc6e28e852aad184e144865a836b108c0da8d5907fa3ba4428885510ba21dc2f6939508de16241fe88ef085619f428e8d690e96424a0dacee910aa21dc0da89010c2610aa938c035021a4d1a480c52b1b7506d60da861387fa36b20dacdad09c618e401a85f10c2610ac28e852f1b8a211493881b522ee24046615093a1264312309c5f110ea214c1cf839d10ee1f14439885d10364e64ad185ed272a4dc430980ed1d123d0494752718f861f0441d885d090649c42f655b1ab3e2d5297dd2fb10ad56be3868342ab5b567c6e055ab876a0ee42cf83caab53169c1dc55a788ba3612ad2c0b30379568e43a8853073e0e7443b87c510e621741fe93cf26e217b49ca810b2b433a247a08f9c81830304104559fa57237a2787cf3f01c603741908f0eab3b0a0493b418d831a13e2acdc5f104da186a5a5c51f169548b624c922cab33110c8ced19d1561565e2f5861aab2b0a243265591817e1eb28d9c1672365563e5f392b91811562e44d88a91f3923d68bb8bb69103220445748c3918636dc47a9585ab0a3ba2aa1d54310b1561642c8db58aea550a47ace1f1187230c47a8de91b6a56146ae558989164c6aac2cdb50d02554c6c695838bd65612aa9c6812aa64b4a8f6c30123d9187e42c88bf0c3d55f62ba8edeaaf30a345115569a8463ba26dad2b92b1255f43338db52ad2047c08b8dc30846444404f84952af155a695c95892afa199c6da8dc30846444490180f72b2136d6abe86672b124ae421091e1240248447ee82892ad2208c08f8305055617c46da8d251b9a09c41fe95818916425aab4c4211f8e06048f09568aaff1d2c29a87a8aafb562495c958f2afe562cac195812a9e55f2ac0c02507ee5602ac1c025007e01c4969911101ee06f4aca81670166047cac15595824a0be4ac8c1bd278a36f466191f51b75563e95c9589004a00fc038842123c248049088fc71fba0604ac89569056217c4110909b04ce020404283d701a555a6ab4958eab2715d4aa65591813e55a4ab6958f9a3a36ec3fa8cc2ab134ae4012803f00c601941e195892b1b15d4a818dbcab17009490183d50846560604282672b0156262109201242240eaac3c3cf2b0b15d413b9040ab073ad41eb92d0ab033ba42ba8855208221dc2f593b51ba555fe1fe83ff1b6155f621493b52af714ac6e35579a40606f47e3557787fa4c22abad56b19e555ce9248e34aae319d4724556f87fa381aab6c11f060955ae8828e34aad300941fb956785020212a9ac58b2a69559634494a2aac71a1cab0c8ef1f1f3e3c86f48f5981223d45f34beba8d62faa47ac8f507fa1a04aafd54f085955764458e88a74b03dc18248f597f2230e20e88c31fba556c6e0841d1fba009447a83bf2ab6362c0958e43047215c44fe839f00c2086c12a832510aa26d4529887703a64e92aadc2892ab33ba442c881f2aaf17c41388260aaab1a04aa9c2892015230e4618c08aaa321ec464953491872f9caa8841d007e0efc1db8589258e230aaa8cc070ad61a0413b9399079e4102aa7cf8f1dd14ae63408ee90aea09dc42a92b9208155362f59040aa9719e43338dd6a3f71a1c7214fefa3923fbc8fd55498a4e3ebaaa3c361056154d62fb9534aa8b06dc1569022aa8709dc45f85f12a863ac2a7bc421036653dc0a44eb184da3ac27b8c14d1ee1550e40f881104160b04130553f891654faaa0c289258154fe0a884bea7e70fdc9f9500b84ee17c48055099890a148c0ad845d213154f624593ed263621ca805d00b26013ace146826d1d6554ee7c08826907f0cec41f87e0aa6f056ca9b55398166059c06e553788ba439a759d1a11fde3acaa72c4a529c9)) (q (ReplayFast.packedGroup 6 0x118443f8110acaf01e40e280bd209a4ddc70f4f93881a3e4aa0dc14b283540ae299902aacab413464454e98166058406d42b99db218c4a7482b8aca7089c2f056518812103c6be91751b494a669429298ac9f158ca8155739c3e100cab9564d877e0ed2b25d63921e159268268de8a9df53bc1cf564780c6413c17256458e3e1aa290bc02f2652100c90b8090a73f19c49cf5199804e019c8cc806aa87b0cbc09246138b12184a878c4e126ba3bac75482171cda3d04a1e4c75a1e231d2b21c30505460b8cb20c35f0cbd58f614282dea28f102420f914685470a8cb1e563f8a7210faa89ce832a254f9e1de93e6ac7b0a9c182563ba8963e267c4926eac733aa431f84e0ac6f39cc16f5635847a082ab19c3ef2c630f2421d562f801200348d7562d8776104421d562b81da0152b14d0f519e9589e0768cbaac4b104c29983bb086d41a603c87cb10ea1f2474e8403205e41a40e59358ac47100c9cc562190aa44f2b0fc3a5075200f465d561d8dc246f2b0dc739203e1dbc3ba8a7cac33181c1f65617a1fe4b14786869d0ebd585625583ecac270cbc81c561190324682867c5f10e32433ab07c2a11d3558362489096ac1742240f2809aac131494214516fa2de41fab03c479020d3c062cf90ad264e19646138f00ac0b103441b55978e32565ab01ce47170e4b1c70556018a061962261ceef098542ae8559104a327464c23b83b88ccb17ac3328616abff15041f784dcabfb17ac33186169f2700bc7c955fb882a3f9a821c11b004e07ec1c082db20864532aaed55d115d57e6201933124a2024aafbc3df07b210ea8bac3bb22e957d624c92eea08b05bc82255f38a7610faa07d557281e082aaf8c11b00d9187e2ba861f1dd1565e3329596abdf15047f3816f20a95536332954ca05f01e4817917cabdb158c77055eb880648caaefc1fb01ee07da220c5eb0cc6110277dc41b0b3e3bec99395df1ce5186e2f586670c3557a62f586670c3143c614c90f100f1579e8948148abcb151421f5079881a41e2a1bd43700f1578e2f1858909c157861df93e69df7106c2cf8efb0bca4c9c02786e1060a577e153874d0cb557762f385e50aae1612aedc8130f5157663e5885320b5503e116940eabaf052c0fb408d8512060404655d587ba0f5c21e55d387de14fc98e55d180960ed280ec71920393d9e26b84dd08ae052c7b34101807e4f34080905cab9b0fbc29f8436a3570fbc29991aaab4b054c03b41b5ab4a370482681b4ab93199caa6532f8cce10049975471846e51c48a14d818aea3602ad2c1b52b4a36d470f54678a46519a864c1ab2191570e88e8e06ab7b09ac91955a5836a37a483387d1117e1a04758c5751d6136d68338db50fa1564e0b488c6ab2315c472144938916124aac7c0b12b49561e0b784da9d23057c38c8e90ab0b564402a557582ba07620eec37103b9528e33f94a2aadf17d42478836a8eb089c2d7540191f21cfa326c4010c99125e05580a9092d4f9642e948e9563044443f8ab0a163215486f506f8cf21102820c5271f193f0e2ba8d55891642c2672c04b083a0edc434d2c1044e3082433d475280106d60da88672b0a36da2c0cf110b01219e0da8e1e8eab14dc24c8754902719542f047fdaaa61ff4861464d8bd6192a0dac1b52b1e204c6728d5510ce1934002947524c641041ff8868918b199cac948699a3a370c24885eb280519366728d5510ce50047e188691f8650046728d5510ce06ac9c494e7051234746e18dbb1b5a122c33384010bd65624acf887310be231421485ed0c9a147483748678846219c002955b1e0d219e4338dbd280234741ff85f12a02561a433c42324224e240d58fc32802027c9648dbb1a3a36b4182848b07fa17c44338855220a330c0b68fe52aa9355695c8ce59b823394002802928ea3554724936510ea214c7f195749aab108c04e81811aaa33cc3fa8d429aab3f8c71a4ce599ca0ffcab795bd0a3e51b46aa8873009621ac9f2556f99ca138ca00805108464b2404f95bd0a3e51b443a95bb1a86224c4298e072aa60e7402595ab19e6115cab755bd9f8638d2ab7cf3f02da56f2672cce51aaa4e2471e4d559c0e3924add936499cb3f0c71a8e3d271255bc931802d084648449c481ab013e381ca3195bb0d1210ac28e8ce51aa9561e4288ee8a083374c6908ee90aea199c2f588512082562413393531b8d560e28f949da20a225caa95475800a00240cf816328e94f9620e8e13258230840c0822727ca5272aaac09d0022036c18e81f2aaa7122c22e8155097d35563e0885100aa441408481f903ea05b47d88d1099cb06ac42e85ed08de14543a58dec902706d4ac7881319ca35545aa881319ca3554340958317094ede3528dab88fa146a6aad163004a3fd4a008d5510d336ec6de8869276e21cc68e95891b85355601294011aaa1a048b195cd1c7e34fc200828d0916574a6aacff51d6638da672c813170637047fa91631c6a38f428f83ff19ca55c42144ce590e6471c724481399ca36ac5aa92c9013e009401f9111034a204c7fa8d55090a0ffc90395c29aab3a6c9fb95c900c5204e8b1803f1d364fdc0318dcf045a204a672c42319ca355400295551e0d3556aa986811f863554ae8958716f95746a0095d116fe539c14495d309162cdaae9c26d243557467e18b7cab9b0ffcac3c4852126) (q (ReplayFast.packedGroup 6 0x40e4aee95d10d42141423d508782b2421a755c07d1d56468263ac52718e9545e01f91b89ae335c46f054c7a5b601e2397c3df07aa415439784dc8c4703dc0928327065e0b942f386230c560fb4227850d08f552de24f8174a95f00fca574e21a3423882a57c09b05c603dc1938124a94f399c72f91c71ca9521629c94aea8f71b3423386a70b05506e2fd8836a7d701b49e9c26f22b14c5622e8e34a1b300ec86c5069a09a362a82dc3ef20d214cc3e4885120b5459e3418dec9f4b060c7d293148bcb17946784d3ba20a215c77787e908ba1fd4054955303024f4c06545e5a23238ca036c06d1bcd03a602283bd28f502be1cf85630c6101b6b2480e9049e01b41f883c12c5a4e84753843f00d60f8405782672bda179256ac30305f604922f2c3f10c5e531c2f340af85be43cca628579298e39e42f2406d81d202bc636806d15aa09bc9f591191c3244648b38d3aa7d733a465b963b19d92b560368c6d01d259241378de100f21f3442a839f0ac61f2c43a932b08ae4d6428e95090e5201e43e5887526b241143e8881f00a22b54297960325b2393256acd79258e45146c642b9aa121ca415c4abd957a081456a42b9996e14bc67b406d815e01b415c8cd0a2cf4b1c96c8e36857344646f1406dac9203a463680af0572378403c87cd10aa0e7c2b187cb10ea4cac22b904526b21474a84872927d601b215cc24f04ce545c16f82b905da0a242b1839f10a2216c74e87d31d52459c9f5c3bf1bb50ae61fa95170c620b7c172872906f60ae2947c3fd085546d664b92c718f501b612794a700d902e605c846aa22f4b4411283049d9b44645be40e998da03a4137932b1d9a2d8a074cc6d222e02bc1378b2700f21f3442a839f0ac61f143e4885d1d3a4cac817932901d208b48da917519b946d674e9628a22f445c5bc91b5222e09bc99580af1d9a33a28dacc7f222f09bc6368b6326563b340c850f78e52150ca844ecd9d9a01e2844c3f50c625494a0d84dca09f0ff4215904990ea445c43b5043a346362a766c7cd0f8a1f2401795849b07413467948db808a0ef47f443eb82ae21e2057c0af1bcd0cde9d894b7079102be057826f1d9a009c12790431d9a31b4137833707d6236c6f08d3b80f21f2c43a90451c02512c6bc48db849e009caf043eb849e009c08d8063005a578403c87c91d3a413c84482891d5202442018dfa866f09bcaf680af1d9a093c1fa826f07d637fc19b91b518da236c2fe862f0e5234ec8228de09a7735ac6f080790f9621d49ac852f1c15236e03c87c91d3a236c82291ef1b06462469d4dff8c6218cc76c82e505be17fca188e790bc131d62978e4091b701e43e5887507ea236c31787291bf638249cf8e0a91b701e43e588752656115c2f486252a1214749ac8c751bfd0fae1fa824f004e0e541df80450bc6179c03488db0b3a168c99581ff08ae45b4a84862f20920fac0694ecd815e31b413790f7251e529403c87c916de3a7442e8ea909c20a242c493ab0bfa3b329d5d1ef170941a620985332be9412683494c720913df67be943103f54a3e87b8c6d04de02f49d5902f265601e43e48e9d10ba1f343e28ddb01d34ca418b802f08124d749ca8eeb1d5203b410a835501d20bdc8c6928ea757529405750f7815e31b413793ab21ee2de2074c317005e03a287bc0790f921f343e28855073e158c994822d10ba43dc1e295e31bf543de03c87c91d3a43d471085fd1f7e0a2487b53ab98da09bc05e819116c535c66f6852f0a4a35c2821c3f1078250d4af08ea52be24e8403595f7087e0044021903907c2104c08f94c70dba18bc2a585630f420e7c171885b1db61f4c1b0836700fa0524819433782de009c08d824f066e118c23283f52c8e454482184cb0c5d490647783fd291e568431d95aca36b0fd48da8fcb06c64902482c3f509be2704482862507d9490619f8ff90c0218ba8e9c533295d41a6a0980dea09318bc1f384de876b100464b40af84de413405796551c86009c826824f076a0f04a1a93e72be201ac0218e071b16047c36e80791c6a1f240ae885d22f213846c0c56320910ed6826807926561f2c1da88752ae641346c08e071c3e411603c87cd10aa0e7c3e588750f92217474e932b2bd6592c9ac4d81877e57c46c543b5849e413422b83371b16387c03c87cd10aa0e7c35d85630f9621d43e4885d1d3a12b405e904d08064d64a35908d0a3a14bc65d935d1c0e093c01383bf008a179c2f1806911b616742d18e3d1c96045c18284190e9e3c5c1da487f86b20b8a36ec43f07de14fc752948520710ed636e83b50f4e11d49f54337804e4112057d04d015e390a0c8c07920d24dda057c26f2caa360443f80bd209a40bc03c87c90f9a4cac74e87c510aa4ca41cf83170ac602bc19b81910216158c1168e9d005e38d411884590f5a474c204840f1c0e45d472451d3a3a64eac9204337a05e4cac03c87c91d3a21743e688550f8a4ca41cf86bb0ac600bc05e84ad0322042c8c68cbb26ba0fbc71e96251c0d064618b822d005e5944074c2310122023c07583551d5d02be1cf86bb062e115c74c802f017a41340e295ef1c6a08c42b484590f5a03a408887ed1e6602bc3df819102ae0cdc8414d81acaa09bc8269657170602f482680790f9a21541cf8d8120d2387a6c0d3771b01595e8269657170521fe8268b8288c3) (ReplayFast.packedGroup 6 0x510c9e682890c461cbc8d08cf48e5f207442a90df19ad188e397862280c309bc04c93cd10320a94150905d00c203dcab640619032009c030809907de11549e682a50512105c82e904d2886409c125843d0a66563c8a6814b09a6132403e8ef50f9a3bdc42a8f4e9033018404c8455279a0a248269443103241046878e211a11018604c806120ba4f3415291d32b1e105ca398ab501ee047ca8b4ab5804e409c12582d5229a53f426680e088ab0f04ab940618132105c9d091d329b240fc1f7905d279a0a94144944300e2115403080f70cc20b940de849f23623bd477b91a119ea188e31190df1c891cbe31190df2342421c6c4462390b2216c40f87d300fa056475f44558132105ca3983ef279a0a24a21845503ca127c311814b09a601f477a87cd1dee21541cf85630c5e17a413041e599b607947d6445581324f3420b83ef28e60a2422a849f0c46134c77a8ef72341188e04c93cd054a105c01f80710c46092cb1780628c47026482e93cd0542125222ad40b1d550e0639793df20a90266b2484550c460264741903d2a290bb6341960883cb054c69641078d4232aa04cc26f1bc2115431180990786384c9608289033e458ca21810729fe2ad2083ce131f764b0204cc26f08aa02641278107054200fca8e8e9a820f00fc04d81e505c50266a21845522c6188c1df884f05da0a241c08ab50542093c01f806300120efca8e9163033e02741ea83df07c202648b68ff90d4a1a7431a862f08f20bc416b85d7020e405e1988304956b329466a8cdb0bee5832530c3870a8607ea1c0c2ed049e00fc0318009288611548b18623077e547455a83811f7602740f981f907be29840b2916d0132151c38f90fb202d3eee1449443033e15447d6c07d0fa2207c68ad1a11bd52ad6150824f007e018c004951d22c6345404e83df14c245b43529607060929861f083d500ea154403e87cd10aa0e7c2b190f30c5e0b5c0f981f909a605f2176c24f007e115404d82e3033e0e040f082ed19a215449958457156915460a98d2688ab29842a8845505124134a2195a09e9f437c8d08e66903309bc6cf8819138d29867418455054a0a8431183c3049e35f24e3d1a11b49241642980ae8aa309bc482803f084202740d985511ada1154311944307860e4c741828900ea3d3c0ba807d0fa245e44df881f13a617044e0d1a11c8924162a88d6d2886378403c87cb10ea51ac7d692331c7619b471f455194c200fc210809d0366484431183bf049e35b422a82a50542510c8e7833d00ea0aec6f08f4f02ea4cac4e391791382115c16b89c9120a0c149af8551139a14ac7dd535f8ac626fc3b086e10bc227542d894390d3e23ac1788f45114a2712482c90709322412530c24f08aa0a941508a611afb53548e74c758e525312530d44308aa35b431183bf26be0fd442782a5007e37845308c7505ae3e34394851d1af94d7e42793e894c337849af8c7507ea1ca4530809d00ea4cac03c8f8d08ae4c0c28e84d7027a05d2a7ed221281218c290fc2a5243d277e24c83f50a6a277a8d8c6250e461cac8d848199032437a04cc3df013205227c4d5a7196d35f6a928f6694c30f841ef83d51afa1ca431784df0af6175c23595b30f491ece7c494ca88ab09bc9608623207a298403a963d204e047c01f8f0708424b04a6a847f00e20f7401383e107be0f5404d82e306ba0e340de80b300461ecc1cf839d0ac6115c31784550e4a1c7c24a81fd0d512986960862314c240f612783c294c34b043118a61078532f607b81bc94c3188c01f8f0707f6108453083e107be0f5404d8075295e0b8c0318009001632f46b6903d0706378463acc751f1940f61ae842107c20f541fd838d207a3d3c03e87cd10aa0e7c2b1862f0e524fa66f0935faa923e326bec3e107aa01d40a5817f00fa1ca43e68cebac4218ba65ec35d06060bec11581bd071a17343178ff90e5205fc0a34a61a09a32f4826906902b201f43e588751c3e4d7c71e4a2f8ae236945308d7c8c4709bc3118ceb145e4f1c16c82d5049600fca8e904d27d2345404e81f3029601f43e68855073e158c87995909a2b069468a53e9823239ba8b6c33f0291345601f8099237133ae1378ceb1a2a28be311951300d601e44fb87cd10aa0e7c9f48205145d3afe8d08d769c43584486f4d1585aa2822675c26f007e3c1c21083df07aa0fec6758e211a2a4cac7c684570a3a149c297954909ae1ca47204d158c463454116933b1b1138863118d15045a4cec70e4d158c46544ca57806a99d7188c826812b2b222992530c66d2901277e3948f668c4700fc127806b0c465474b078623049e01ac01f960a8c4700fc1278067001201ac75f904d288633ac14482a12b42188c1fd83d507c21074210809920720cbc09280fb29fa099c68a8e211bc23e344ef8a6109d633ba710cf6502b201f43e887cd0f96207c42a8875073e158c710862f22da51ac71854fd85ca50c4a624d159a2a32da311c24f007e019c006806b1d7e510c038809d01ee188c09295d12c2534567b282a105120f541ef83e1083a026481c832f29fa01f40a5815302863452a7ec7d10f9a207c42a950f073e45b4a7e55a19b1609bc679904182b201f43e8881f23423922675c24f00d63afca574cbd99d632f48208d04aae74f34150841727424174a218ebf049e01ac21f80f7287a))))) (q (q (q (ReplayFast.packedGroup 6 0x4672152c0a90916428a01ec03d1ad90a4e1fb816b23ee127c0048143028e0d8c85b403d9bc2018401e829305490ba698294ea854b5284150c06116d10a4e5598cd7021a36920c6d4fb02f103362c7810f0216101c89f80030916063201ec2a5007a0184592403d854a378420382a102b614ac22e8fad293a4b940ad910510ae1fa4243848307a2214442e8859103e47d422e803d04ca0ccc0308b3529ee2d9a01ec407052618fc14b83a9074a000401e80cd05d211c2150c2a1054a0ae60308b64854b378465582a1110a0a9415c88ef279e21d44398877045a206c42987c5073e080c22f84070bee56b222fccfd234209f475642b99bc20a841528035080e33b4924887510e621dc40d885310ba1f141cf948f00ae18ec31f820304c10a9601a840723d645dc3e187c10f8a214c42e8877073a523c216946b08be163431d863f103644fc13287ad0dfa125a150cafd110a37847dd8f4f006a0fdc1d182a110ea21dc42987c519b20e7c02b827d0ac608b46ff42a19bc222147dd8f4f006a0fdc203863900e210ac218946b0a3a0ae43e1885f00ae5414116846f19b209f404282df05ca003415082a5201a335424c8acb0a220fb43008f170eb140362108c751a0d0ae628e8853073a0e7c22b8563057233627ddc10d00c236927d6c52b28453bd60d980a29a5334a43e64ebf85423c5a247c48f08e13a0e25281b3247138be43a88770f96214c3e28077073a03149b84e278e261312442cde11c5e389c0308aff1e9e30242038035110a2edc3e187c5021a4c244298877268e300c1ce8ebf0856158c22b8c0d0a3a397e39495089c5f2f5c713c4070c7201848268e270f6638ac13792331f1a2e0c5be950d0a4e277e4ef8b7e9c571ecc01a923d25161f2c42990dd073a0e7c3e087c50aee217443b87ad2a0a51ac714c0ef1975389e0308b4704de00d499580790f921f343e29585196d38962b1950891eb1ca43184885806a23d23d7d4b709b51cf60308b78889354a405144318a5e19c4218418d88921ebc44287e108e21cf42918485031938860778eb89bf312940d981429beb06cca724da58746048c1e289b295fb01845b14ae180c22bf255bc48b02a24072559c23d27912abe138954c8ccb1c643324a2f806a3ba482c917690c7162c331823d0ada218c9ec49c7882e10f24b1c6cb05e10ba6174919692c3134ca6248198f9621d4311d46b1c751156335864a8727018c17d94cc825f2adc5578205156504864b0820512c5026e45c95e880c3026c090806108aa04bc3119443138e08b46fc85751dd2216440880cf84e2082a04dc0611f763ba442c881f102215d4090824f204e047ca6a8455004e00fc90991b907aa0f74041808502ce033c1338393013606f41ae940e88ab009ca8a816d213e0b54040412f80c211540978818938f048401f90272a26535408f9350896712cc1cd48199e9e048440c93cd20ba105c90f93ca90333ba442881211046544c12592131032471c7d68e2890333eb4712445580c211549e6905d082e4f2c90f812088ab04bc09095130496188c030882308aa389c717921321be3bd471544558c460484741812f2886544c116806108aa092c90981211046188c4e386230a4e52346fa4455945e367a097c0610242093c813811f29aa009c01f921323720f541ee8083019e059c1c9812f01350e4e03882a525a104be090824f29aa20640de412180c204bc0908025007e4f2c9bf93cd20ba0b540ef80628243048401f812f2a3a0184012845505422b841c98e9b00c52b861508025007e5474a88824b05aa02141ea8f9e88ab0184097803f004a4b049e39510824301840978025007e547412780630242046482993e0825f04bc03080250c4600fca21845527964dfc9e6905d082e0fcc16a8289054a018c21e80f71c423ea48f095591b4a343c72d91f51cc511566f0845515c240f422a812f00c20094a2183d5010a099c2f8906f1bed1156097862328863922097c061004a188c01f812f27964dfc9e6905d082e11541f9826705aa0a241528063087a03dc7108fa92ab233cc98a9611074244142b88e549c4305e429981bc825f04bc655cf4f1bc12b86aad8fdc9597108490849c79cbe32ac728412f80c2009401f903d2082421c80683c30726018ca6683210512188c70f8061004a00fc03181090c4604aca21840119e604bc8f093c508d255ac98a885910a2215440f94a710ee15c4336842915c22b2caa48201138d04be67985f708023884133808507ee55ac98a812f1a8538867108e42a10f009401f809d1c260f541e1808505aa019a820c03f2582026c1e1900ca07b093c7dd955b00c2009401f94af00c53eee3118de89f5b09c42204f4fa65e3ba277ad1c710a13afe297929a9d5715c4a404d2990aa0e82684c52b0a3e2f6a655c52b29192ad65db91051805270686f8c0680c301845f94819807e0a9404d835d05c5188e03092f917e5079620b8fe680c309bc03040998c6a18c42ff858280c3026403093cd05420794a8a824b26b5079604c8061082e3f9c96f93cd0512510c0f28eab1e923d946f141af82a634a2030c26f0132018422a93cd0512510c0d79317206601f43e887cd103e215486f89c0835f026482e8075279a0a940308623004e20640d7841723992066ac781bd02f60bf4397c0f72299188e137809908aa) (ReplayFast.packedGroup 6 0xd41fe83a708de523c2c487d910ee3aa477588ef08560a240c0863f0a3a13ac6f58de51f3252da2f1c46f07fa1f243e58e9d10ea529c775842b1bd6060428e84eb1bca3e648a345b990c2523c2c488550f8a10941d18051078a4ca41cf822d0ac616e42f18de6abdf463492893b4abdb19d49e7554b846e08e45b44cd382ba056466941d7830a075a8afc3f522bd03360e280ccaa931a04aa55531838a5522a6fc52b29bd4b0e11395309e33103c78c4ec784d23b1a838c3f31d493f7e059907088730fbc21c40b5894202d23aac4131fbd06b60d68754a3ef00148fb51b786324b0a07fc0ff236d40de20d9036a35f01cc8d7518b87ea462a324c40b0c9146b603991aca5171ecc945508f8f8a2154847839ea69b1c1c1f6475da69a1d7405055e982c64bfaa96c41107e654b28ffd1ff0f9201daaf1ce9d1dd9577674e885d21e157462758de4ab9300ec3a5841f01cb197c32c82890b120392ae2c53b25495706211809f25923e7a0ebc70b0a4e053408681d68c9b199c326418d8a660632ad9c5391bc956b6133903c9f4b21d47d28872a82f3e3ca0b55a7a5ca37b2ad0c6872b2715c4a77461b8af2186aac8c39f112e1302ac5c5291bd956262d2932eaae71ffc0cc556d846e4ca2aa6c42d248a45f265cd06d008e0aa465c9636a27741b4025913aa1b71f1442a90db265149fe836809f24fd38ae11b8e2aa6e70ff49b94a6d8cde29b2a9dc415087954b61e0843aaa530f04752551d984e0abaa8bc59f22e6544e32c8c27200d543ea308ecaaa1b0eec98e51fd881e47f2a85c1f503ee0c9c0935509a4ca3792259c56b0bd63e04429883b096657f2a7ec3c12bc953e638c8dec93db0b2c4f65447a0ba00fca235073a266036a331c47d0d4e16b227ac73909e9192e9f190730cc6162c2f584070c9553de42e935ca9e70da43ac54bda6060ac29afc57522dd2bde2ba959095d337b4573d4bd15d22b9c57b935e95d31dac3b9876515d153ae3538e7495ef1e143b7877b15ed4ce66dd845d1985438e2b893389a5334a403e43a1a1c60e82a6ac3f920a51cde01387368fb7056c3ed54cd8a3a4c329bac02f26e9194632882270a212266a8588990fa649ba8afc72922bd50de13c828b286d52de20f865c828b54b40a242659d2a09927d2c7f71d3a3e92a57c48b295d529e3eb885f10ea529aa57c8370f924642a53d63926615236a7d81b30fd252060249547014110e62098438a89306cc28b520f8942128c1f3841f0e964ac431986590e4a483aa21c5392639508e136828b215254eca51540f9c264bdc282936aa7d319d4200842ea46f0fd491b455d844615742d653e184d257129efc06100d94dee9d7937aa7b317148f853c786521b043d086e6a777154cac540f981ee03e404e4bc597ea2ecc0aa8bc4a6a34d4471c851f1c454d7e3b18a5aa6b7586c54053518a42149470c533f9c82386c2948e30a65f17fc2b052f18cfa37b27e5d05921bd32ae42f8cab10c92b7e6f6852915bd09ce13992d881734bc47e580b8a613105c81f53039e0e0d9c04e45078a0e13fc1f652e587ea1ca495852df82da3ad2952c3f32891077629681dc88a3114407f80baa53f1b0c373529b879257da91cc9ff13ea0b0c4f7521fa53e523a14fc0ed053d484e025841d076d48463fb8134a39f3a548d0510da6ca443443a505f8806417a8e6c56329e546e62c490c8a33b0fe478e51978472570285bd25123dd428e13592d8a13f17f41fa92aaa10f0954031506f80c206d2829c1631d694106017823d04de3e127ebc239041529b6763828d14cf3f5c167405d94ce18f4536405b80ba016c011503da2f201e40a593029f6b1a1c7da501d827a05ea7ddc03b1f7540360128084a0170a2c8054fbb8d023eb614592b49eff08dc4fa4f1785164efc756ce952aad26c608689b09c571a049e74dff87fa481a6f8c68704824f3a6d2c28b254935d643993a699b304344d74cd5a72e01b2655c7cb10a61f1c86e4b6b87ea45ca5b3c14f00ee1f2c43a946a95c300a48ee49df8552108c2fe865c910b04344d947e9894a53da3d3cf7f11491cf606e832101c51bce025841d072a01c4ae883b71e7e168c9dd461b8af645022c7c7c924dd1636025841d29f1159e3d587a70dc21d3c1824059847a016224bc4971c3514462ad85aa892f148c70c403d892e00f401491dd019a32ac6ba44e59f1a4cac25b9178892f01840668b47019a00f405e84e5092e3782272c0cd17ad125e1378035080e3e1403c92330f921f343e5885d0f8a21d4a47950500aa10ac31d80ed062e20dc088844709ca1fb4794847086c7562443940cd86c600f40668de1005247740308b6b080e199c03084970a5610a44399589166a471ca328b66892f208c15c4363819a0d8c39e84970f660ae21b1c0cd06c609bc570436380c200f40668de106c6101c24b8f8d0a5e149c4ef8dec892f0334570445f8af64cfa1b1cf4f00c22c0c13784ad017a101c9198f8d265601e429387c90f9a1f4c5ca885d10aa564c1cf8b3f0aee15a424988710c76587a066c035007a02f4203845f104600a48ee8de1019a0d8c6f840cda49221d4439887710ba21ac3e2948f2a0a03349b8445f9bc238ac5f9436384e20d8a1e9c6bb197504de24883d3026d0d8eae4945f0ae6159c43a88731f02214cacf885d0c360e74a8286f3088a)) (q (ReplayFast.packedGroup 6 0x1e3c3cd8a5d087a10fc37c8641082a10442ee81b90afe097452985b514a9035e411802923ba1ccc1f993f115ea3a3c21280d901ae0c1c18c830b281228dc3ce8a2c81b31ccc3b082bb13ea27fc4f9879305ae1e7450289ef14020d4c37c8641037216cc2df857f13f9035e411802923ba1ccc3b083f327e22bd404182bb27de109403780d714ae28f417180e714b2171406c88df11ce3ddc46881290d1e1e441b48639254a43fa094ca57123e1d842128a5d0f520d4c37c8539037218f452a91d10e82041452784f313ba06ec1b380972b1e008a082cf3f00460ec4082847e81b317149ec86d7145a1ac406c8a4c81cf295c399876107e610943c7879b14ba4a9421e8a512036105420b84110d4606ec73c89dd14aa50542de863d0251035e411802923ba1ccc3b083f327e22bd474793ef0f260b5c3cf94330f3a0e0c952843d082a105c0dd80d7151e279c54b8a2514fa19042768c971aa2060c6cd40d7a54a0fcc9f893ef087a105c0dd80d7142e288c4ed8a1d142a28a4a0a88f927b1035e15d842501ae29245218a2b0c82171442693d881af084c95283f327e24fbc21e841703760aec212834f01ce29ec4f28a93282a23f44719349269e26dc06b8a7081cf0d3c10985c501ce1be4123c64103731cfc094c68f11a223fa073c5c513d628ec9ec88df11ce3ccc40b80e701d6090c4dd80510251034601483f327e23a3c41182bb27de096454a8a91037203443b0876b0f0a1e0c54c8a5b14fe3f4c1af82d705b6291c1c68a2714060d3c17e82130f6906e618a831914b60b6c50140d181a22a441f9962d0b66096454a802901064fc474782bb27de109434688df11ce23443478639048e296c16b82db144e280c0dc85870c82084c5238a8b15320d3c1af8f3301ce0a7c4f4866101e21d7cafe8a78848f0aec21280d10b662a4401483f30106096454a868d11ce234434788eb1e8a205c46f8e8f048e2a2c31f863d144e2a6416a8fd31406291c10a88a5068e3ccc1218a3906ee042c9bd42478576109406885b3152200a41f9808304b22a5434688e711a21a3c4758f452c5a4fc47478247144e0b540dc8a47068e0dca123c36f0c722a4415d82890c820b8c54c8247049a3f4c2d88a470d3e2294b1240d184b22a5401483f301063a3c8ee82bb00de29ac54880d114060b5416d8a2714b60c543c285110b7e4392288ca91127610942c38a8b043e1a3447388d10d1e18e432085af0b56144454c83bd08221a8c1f68af3087a13fc3af468d8dae47c43588a3901b229d22c3c2170c7e1a32068ca6b1522096454a802907e6020c9f88e8f1046477415d93ef084a01bc11683190b8a034454582150372291c2c382d7144e18fc1a7868d0ec21dac3c18a9914fe0d7c1c682fd0f6b0a7c4f486610a951a3634788cf1156238c2c986950dad161e01483f327e229ac11681b9148e01bc9f791dd1d1e020c12c8a9501a22a2c54885c50632099c15d8a5b05c61e141448d2b068e37a41b985f11096211c40a87b483730cf41b0887e81a31a348e88319045a24ec15d842515222a1c2c3830305f60bfc1148227067a034c0118a2705c63a2c52389b901a20d3c1c681b914721d844f4920d27b1161e2c385ac950f24ec1d7812b00462a1c06882051471161e49d869f0aae2a1c1028a3901a20bbc011831d075e296c3c285868d1b0aec21282110426289c16b8a9114b617143c282310b0e0ef4aac8b968b0f171479b85af150e18e4426943884b329aca098a39283200a474791dd057610949b48a0305aa2a445138259151618fc2c38a870b6a50ec45388cd0aea1a3212cc32d043e09641de8f5d0d3e3c329b4d41326d150662ee85d714060814543537b81aa26e29b4ca39040a43960958a868cc3104c1f993f100520cf4523893b01063a3c9f7806f15224a9421d85390cc2296c6f687730f0a2a6454a85070e0e11b43ac865305c5198616b82db21ca4da41c68a27140628e44dc83070652084c0758a950d6617149bd45058a724a9214fca91037a06e4952808b0a72142428294190cc22a6453c83071372190414f562585de28e2b10c33d067e02cc25491aeac3f0bfc17c82529f4b100c7d2944a831f00bc201842d031e4ad2a72ceeb24a24a3a7eac4a51faa53927ffc4131ffd584e32f8659044e16b2904c853241158460cf8fc8a3ff10340ae91feac1f309c9ce4879829e21e265ed367197935d698d8d7490f321e43e4936c9d2f452474b93568137026c9d3560d806a4dcab05c3e7282110de2098436ac0f0fc4a9d4d2984f634a2a45c45d291539fe1568e7ea6fb46440ab937cac07214c86f536f9156233a426d32d0d1d1ad63bf8373109a1ad23dac21504863ccc130936f015a1ed2afec6a30d4a120418185b0a1fb0c7ca044f05863e0c121bcc36921f90dd62e68f0485e70de41798374abeb349caf8c1851ad953de6f487191bc506fe35981bf23e13d561b98f5523e152e61388de8a96f0bec1818128a94f00eca26d46b24a2463297ad1d31bca105ca39851d261237b44118fa923ba334469380050e160614248906d0fee37ac44e92f4a28f00d4a5c45e38f86015a2dcc3fd006a178c5f985b90fb221dc8a38ea91dd610ac42f886506aa060428e88530f8e0154994810901d6072c18b82131ada3ccc3f681f5289a05c46f145e3a4b61f242f194f6a28f) (q (ReplayFast.packedGroup 6 0x1c6a446ce6f233121fe6f492f11bc117062b185c10b8616fc4ac45c192b6268c2e08998897312ec25c8a6e909b01249aa45b998da376c2dc8b628b4312dc4e684b5139512de4eb8a75096e29fa115c22b0b42169ca88421d8632220a10cc21d04312126242851f08fd1cde08d87368ca70f9c28d8f990ca60da429c8758906318141f6481782b6476240ac7191fe11926025841d0a4a1cec9cf867111ee457432447b58a9e1ca448247a7805e228239ac7df28d11c5e0c58f928e033a7c8c646e388124d74ae4846f07ce4312369c49920b518ee31d93948d670ff401a928f26e621d4439887710a621743e2839d0bda015c22c80ed062e223423846ab984e4aba349c5fd013e0aa44ef93210142197c743862e81cb00ec20480e48d1b1b8c78186bf0c5d198620b94728c97100ca3c93188c0f17f41fb816b093e09f47d391810c6916be0c591fc8b57108c01f809f00ca019c98180f927f5161e201885110aa3a7442e88771dd64d74275842a8b0312d41cd457f87fa4e6210cc2190045157e35785bf0dad0d5e320876b06ae1b5c47c87428ab31c1c3ab451187ea1264394923709ba115c0a58f6889e715d4694447f88ba4c3215bc21b056d10ce03884231dc910160aa8d3a87631d3c1b38516871b0f6c94043839c260274023847e86f3501c68b941f18850dde35991f123be238219ac33522a21c942bd8630866b18cc31a857b0af25912185c2f926ce4532123c2471b9208dc5c54247847208f45ab41378bee42d202ed3ef1ada208c6f1802907e64fc402e91dd1bd20ddc693830b0106052c747826705761c6438b8ded0a0a37942918185091610946f3962d0be2376ca2e8405116e481c09b921b0c32227419a824709f10dde01491dd1bd2017441183771bc61c646f685051bca376c2f890df28ba21421bbc02923ba37a4747826707e6104421d83bd16c608f4abe436d8532192a185c02923ba15d46f44309872a0f2214fc55903fd097635386a3095509662ba85711b3d04a601081ff0d4e1a8c2af961481cf1a9c34f846681b34b1417140d78316060c6a740d1909a1b5a02ec3f327e200a4747882323ba0aec9f780bd00de03443998af50ec2035c02e81290e6a1bfc06c8933151e2a4c967879b0826105c53d81bb13ca13b46f240d985761ccc3b081290e6a099c06c82d501cd04a636386bf061629145428309053d039e39986a30dfe039c12c8129072a104496742598dfe1bb4351836d0ec2109412c8247127a4b3c20a841104b9096637f86ed0d46109448a8a29259e0354208825886db0d1c1a48a1684bb1d84212825901aa2a5c514879b0c7e10fc2ee8df684b309641238a250372288212cca97151a06e62e98f5c82531ccc3b085b30afe3d740dc85b5148228840948a8c837328fc50f8a89025322947bc942c81cf1bfc37690fd0e661d842128a15122e039c51d8349259a4b3c0dc88fd082a10442d988ab04ba15fc519943b146103661b787330ec20aec171812906161cd435180d9068e0db43cd9413087a10fc4f88259082a4b0c2de8a3286db24dc51b92cf28120bec17c8eda86171afc3658a3682531ccc3b0830902521cd436386bf148a2a1414fc8a510921af2094c30905121ccc3b080d9114a212c6f488310d7a47e42f88ef7293d036637f86ed0d461d8421289f3148a246c524879b259e0d3421f8415258629042de80d58c7a06e202ec0d706de208c01491dd0e661d841f993f115ea020c15d80bd00de017417180d501b227cc1028a3f0d8e1cd4351858481ab02f457a8129062a03541a3834d1456292436586ff0e6903563998761084a03544f889170b8a096439a86a10d561a7c36b88e711a21a3c31c8607053e10f41f6853909550a7e31c841308220de473c94e284b3245c21286a30dda1bfc9678a3b082a10440dc8e790c7a28ca06ac6d30e661d8421280d50d96502439a82fb05f21a8c37687030e021bfc76d83ed08760e5400a893d121e018c2c285c5066e17840dc824d8c7239e2094c7330ec2290c49980d9146a1b2ca04873505f60be476d92ce81b30c5406c405d81ae0c54411802923ba1ccc3b083f327e22bd415d80bd21fa017452180d91469017687e80d7062a208c01491dd0e661d841f993f115ea0aec05e805d0b6616fc2bf8a3f1462036635987a680bb43f40148e8f05aa035c18a882323ba1ccc3b083f327e22bd415d8425017a017406c87910dfe10fc39a85d50d561b5c4758f450252229450a8587146504a650b85871481036618a80d9037e039e50a86411475036634788cf119a238c7bb86d723e21a4c50a92cd1475017687e80d706de208c01491dd0e661b4c18a8761057610942bf80d90f52017434788cf11c61b5c8f886af14610176411802923ba1ccc29c83f327e201bc31c805d072a104496787350d421a7c255961880bb208c01491dd0e6614e487e8e8f05aa035c1b783f327e22bd49f7805d08760f2403081bb06da39bc2c093c080bb18e412e843300b9036618a86d306de1ccc3b083f30f221bfc952843d0e6a105435590ff0dae0d1493d40d7904600a48ee87330ec20fcc9f88af51d1e0aec21280d705aa0b6c87e8a1914ae28f451680d914b20c3c07391f10b0e239c52a88d10d1e18e43208a5d0f2210f421f84110baa0972073c5b30b7e15fc52940d9869e295c3998761084a) (ReplayFast.packedGroup 6 0x109415e81b507f236a40388867233a349c668818f0152378c11b91971f823f3c8a38de7000a37946ed83ff0922107470993e1260606946f5809f0bfa45cc24d9036857b031463682bd1ada219c693818f1bc63f049359353000a37a4133906d118a37aa15ec051084a071415e83c50b72378c4118cd10246221215ec1c5018a31b4028841d00964b0483682891bd65564a508de91bce0fe413e91dd010e00a466881230fd604344d98de3136e05ac3388d271bda075c19a87291bca11d4ad88630818b0af47518da9018a00bc20187e110a2216c42a8e9d0f8e21dc047809122fa4ca49ac8289045a072c6b682df05c609f4a8c867d1bd11f867518da9018a00bc1cf8ee90ac637a41fc827d1db237ac1fdc29926863a548e742bd9d4636a4062802f080628949e8842d062e21d443988531d3a0e741cf808f01221aec0758355042620f43f088eb105e3d7c2ba90df040637a436d827d15b6504c56b41919d3a4efa062cbf303220fec79c8da915be0e740629341205e0af45124f3997e600bc045912f00d90fee5f983fb1bc600bc0c891a31ada3ce46938165080601dc7c587cb1f2714748254f39805e100c04581532b4a447c3e487cd0f963a7443a80912662423c160806d1b5106460c8802f0806022c86d87d910ee024499882bd27d636a25e2d0db0fb10fee0c7963b2232349c6b68cd124ca3794a36887310ee3a743e28bc4831f0fec6369257031e2fcc792d19122324dda0c7c3fb18da063c7518da895bf00bc2019450831f0fec63692571ada063c6f483f91e3a3344202949d070e562a0c7c3fb18da495c6b6802f080616e40c793990cce19f46f38deb1bda54642028cd10be23c749128fb30e9637921fdc5b907f637a4aad92c08b7301446ed85b907fa2b7c693848b07f637a476dc5f128052b7e6ed8adf17e644643d9904f19a235b428f950895bf376c01a80510b72219c6b687eb2996334443a88770166059c014920887f72b7c1fd8f251b52376c01a91dd00523b6c6684adf97e646440ab91790f921f343e58f690f8a215443a946d1bca10847bc8ddb1e7236a49609365051237ac2fe941d270e379c2cf86590e962b7a79ccbf302ae45e48c887c91ed21f343e288550f9621d47bc8f391bb53de6a36885d24813ce6a368de500964e248368d6d1bd610049244f2587f636a48ee8e13005206043fa8cd087f70fe41fd8f251e7217dc6f5823704d2485476f4f2587f63ce42fb8deb084617a402884ad025a0fe4037842504ce465c11b8de71dbe158c3178f251bb60e5441a92cf1ef13c9611b91471d9602a43e28cd110ee3c927bcc4230096167cad586591e9b113c28584aa87f701441fc806f084a0fec1ff840107fa37946f58ddb22e6012cad58f498a1a384a7a1c2bb1bda0e3c344837115c53ce624590ab106e33444398f25a33a49246b64f198f2e1d62786c3250436094a781c26f285d3b9690887d69db702a486591049da7214442a92ef10ee14749474ead882612841f64e9f8a6a144274ac02f21b61f649a14dfda60606f26b0c3f11db1356e017912c9a9f0a2c7f74d3ba1424ca2695c04f0b4e0eda533d411263d23062b191068b2b17cc2ca48b794ce3b1a436c02f26521f54769403785221a0445b88c1117e00dc436882b10f63c641688775274d34a61e09070997303d40924c97884632e263ad11b22fd156e32f855b0b592fb624192e28d2710541f886611da20aa4960869297ab00d4a308056979714a49bc4bc588064dd25dcc5bd11dd2eb61e5936a95f726fc4e982cb13912ac6076854f0a8e07142568ab08f77030c08887bb2701133e267946e95eb1e3c9574a9586ce4302546c36727492a2e361948288e703b422180c708e63ce40894a878d863c92542cc75207d24762ac891d0c6929f61cf8f6f268529e620892e694eb29d402180412a3529d6032806704923a6a537c40308022eaa535c0770f9a215486f806c94ab115c2b190f694a709f48794a4f88de1e9a51dc7f113a526f613792d88f63053c0c189bc826309c48528a3b0f621f5c40e808f02624b5a526c3c12be529268a28e9521e920966fe80788def0ac405044f18076209201bc401116e21b4460882b1d3a0a4478c8ed301260b449fa834d263613c401b86f72735291e3e8881f1d8d291674a93429483100ca3c842c917322e498c4a3f85163ab487c4a3d86aa03ac7994a3b9036481c001813382664b5a51cc02f268d28de285900691f3358447c8d5e8e231c447fb4099813204aa51ac6cf0b0927f613789fc94630d7c3cb83908fe31fc45188bcb177205345ec49f3884227ca519c5f1284528c65188f4d175d28c60ad8151175928b60aa8bc2945700940404a2984f64d7a513c3f301112896201954c944309dc6094a1f84de509250ec57114c9285e1ff9416942b3d0c6a0815102ae2f722d0cafb047a2fb225bc4b70b4127f61348be893e7012404e49ef92662454160890e93d700ec7d6476d8d0236ea21bc9bb086d190632092cc8e831db43a049e9850202222e1c9cf13aa170c4df48f98a46147c6ad47418daa23e43a049e787f218ba4ebc609050112e6a988d84896f052c25c84b693770f541ec851693730abc8cf82b092b74d4499f4905809e106cad448ff82a230fa47bcbc51e9206be0af81ae86430c84a0448cd97c200f45ea48a1a84e)))) (q (q (ReplayFast.packedGroup 6 0x2fd25e9d51f17a53836252842128910a861508c869a2b32240308b8297df11342334bed86ba0d6c0504bb381d60d2c7994b6785b23c321a0c77f05960dca07ac32b01ea016c093413b82760d02578c1eb1fe52bbe18e83888d1f18fca1d936f0d1d2b8e24c84dc95b7005c00380da95af04346c24a3d842e28f255ec0eb275d089e32c82270cbd2ac60ad8bb28abb15742d6839900452a362fe865888c7118c2328f3a94ab4f3410d9488948338347b58cde917314a445c90b2944b0fd47fb8e2d086526de1f48432936706ac5f749af84362a3249fc403298d24765778af10ef62b8a44ec89d22bd231e96d9142913b117c930415382a63472442c58721bd21be11c8eaa908710441dd92ac908310940da462785fa0be40e046218c42189c1f643e989360fa41ef861a861f0b2c76f41bf861e06fa41cc71f0e4a3fda40ac68114811fae134910e8fc308dc43646478c6a18cc38985632b211436286939086a3085c3238e6c86770d4419d8199100221023edc5fd07e21a323dac403011e4944a25478b90b61f1c4288e9d242d1876449883b252e1302202d41315790af601a80570b7a523a098c0a9026106362028deb031a378405a8b63057a2fcc97c8f4f1bd110160c68de1016a2d8c15e8bf3080a379c97c8de900c2588c6364405831a378405a8b63057a2fcc97c8de9049e10146b68ff51bc63ba442c88bf0aea17c413895590c3a0a2484094f88e77161c246c30b1bc910160c68de1016a2d8c12782bd17e60094af08ddb25f237a40308c6d294e37941a7cee90617107c428960b1da50af60c68de1016a2d8c0308075057a379c636830b1bb64b1c4de8dea831b06346f4834f209a2fca1a7c34f080a1d546f24405869e06346f4857500ba3344202816b02e2349cafa8d6d0922530c7b84405831a37a42ba840510a20e7a202c3f3010600149bf8b63069e06346f48e9d1dee555c144848d1d1637ac63695fb28d235b21a7c18d1bd215d402e8cd107e6378c83d885910a222fc408834f26fe53245b182670be258d430e8de729ee58b46f68ddb0a0a51746f2434f80ba33440c68de90aea378c83d88571dde11741f9814b069e37942828ded23e63ffc6b6434f82960174668818d1bd215d483d88571dde117440a90e71bda35b41c38163054b1014693418d87e20d3c5f9806f00ba09f466891dd299200340a5818d054a37ac20a85fd2a764ac426783ed0c8714745f68de2831b0d3c5f991dd000a09f4a6492f916c6017466883f11ffe1d549528d6d031a378c8f48c6c854b0d3c5f9827d2992017497c8de50816190c2fb82a48c870d3c5f991dd000a09f4a64805d19a2105c330809d03c635b497a91f51bc50a966f28b6319a231b401782a51ada048c086818b0fb626bc9ff8de2854b058c9a98d27054a378a246c28905323a2c636434f87e21e3463684170d2619846f5851d0bee1ed432191d31bca102c39d826700f24cac3e487cd1dee5404ab7883710aa52fc3c5848d073e0d3c19d86bb0ad2210a39dc78d18da1a4c6f583f1082e198428e87b50c86474c6f293091bda1cec48e826f1425190e6b68deb0bee01d46f1926f02ba1f443e487cf22f2207c8e38eef0ac637948d68d2702f652bca9589d30c861c4c3c586308f6b1e3463686931bd617dc330851d082e52b42a285411bca37b46f1840b0e76121441d8839113a207c27c818101420a241378d148f1b022c9f5478b84ce3452324d26f1bc516e613a828b22d50cd627c82890e72197a185c30b27be36a2185c2bb283a4112034c045077e01a215ed3d317e5063e13b8da8818b206c76340b5818a31b415e8bf32c9202d46b6830b1bc616e40c79119083a012c6938cd12256067c0b09123238a5102185c0c518da0af45f99649016a35b421283f5061637941ff833510ea21ec43988770f96214c464886f10ba1f1403c839d073e099c35d80af0e261c8c394872b1bda3fdc29287b52bb210cc6f586710e761e343c583150c92376c9b885ed1c5e2ac2324c73b0ce20ffc20e804b0c923c1c1e895948f6b031463682bd17e6592405a8d6d0616379419a88750f9601e41338853015e1ca46f6839f0ac60fd424190491bb6192476c8dea8a230f2c9d4433587fe10ac28e85251bda1ca484482672656295481e430b818a31b415e8bf32c920fd405a8d6d00e23eac29b849908de1444aec8ded10be21d49cf8deb16d6415c6ed40b5838a0af45f980c518da01c402887b5016a334409187eb1f4604340ac893f1bc61f2c7b4833510ea115c18547b5838a0af45f980c518da01c40a58f6900ee115c3e58875251651ac6ed8de5072a012c18594fb02f50c2e91b909f1bda4e7c6f540b5857a2fcc0628c6d00e20c2c6f183f5066a108446384991a4e46140a7936d1ed245e43e584570ac64a2c26f8ddb236202d48a7433587ea071415e8bf3084a37941ff8b670a4e51ac6938f8d10ea127c13387b52bb10c2e15e8bf3018a31b40c792731a4e0ffc4638de4857b0314636807100a2109415e81b507f20cd46b687e11bc616e40c787eb072a10740258d2719a2519401481670166008c18591d1235e58841dc844f272205023f0c3351ada03146368425057a06d41fc8da9046e09a476f85630fc237ac410cec710424d923f0c071084a108c2fe918b0c5e441c24c84c71ae23d0a19ac0c518da) (ReplayFast.packedGroup 6 0x4843b08399072a24b42ef86110b6218e434542138b660484499876105760f5c1ee84250876176c2ee85d5125a24dc49886110d1e1a4448a88cf05b2238c48f83150abd03561eb83dd072a0354b18952681ab0e541cc80391eba24c449980d50b7616d449b90b5125903560308039072a0e647ae893b12660f941eb800d01aa0b5448980850c6a18540368c1c81ab24c449983e5001a0f7448a865d0c7e01b460f91dd0256399c308892c80730aec487893b0072034649b893307ae0f741ca91b70b8a237c7bb80d50486014481b843b01a20f2206ac1210ec20e641ca82f5042608543bd8915126224f473c8639257d03468db88eb1e8a239c46885c50d5a0c64090876107ae0f7421295d50876034434885390c72184449685cd21421e6487d891f0622246a01cc1210ec20aec1eb83dd007216cc499894b206e1094aea843b0f421e542e8891f127a0354498494b921e003400a80670bae24b41029413122d00e60068015072a080401c8917121e0f5c006801507ba0e5421d83c900c63c24360902e8ef70e641ca8213042a245473d8930868347d45be42438632090c7a891b686230c441a3834081ab1bbc1a680d482031dec080435986be0d624a3c06114a920b61cb8eac8ef7511c21f4779865228c23b8c41725c11d8e1f7902a8e2300a4a9c46b7831a36a2286c44f0a190f3620d8d2a856b0d7c15a41218e26048211fc3cd23c508ce11f82328c6f1024ae445cb88363c0225dc11d2aa90e2e333953c86bb0f6490742db85fa464a0f0c3e72a5d06e61cc8395037104866f6898f08f20ca40f086b707ca0f744918ca108da17442eb91330dce1a7416d835f14623c6432e82d70242255c4aa820712a50b6e4af899d040a25c20f5c1931a2d078623c876307c60f5c0f084bb03de137c0f7801f001a07c406e83d701060f8c0f481430a3a23dc38841e18d6e0f8c1cb83dd072a0784180835f06ba264c4a88517090257444c541e183c21d8c194838a83c337b40068015072a0784840896f05b607acaea8063078a26020f0cded0d6e1dc41bd87630652078431b8f1883c31d8c1f283d707ba0e540f082d70cba172c317828503c11dc64d3877d132507861f283d70c6a1d8c19486b707c6007ca09877b1fa61dc40f581e102924a7c1f183d7001a007c41647718d6e0f941eb86350ec6504c3bd8fd307c613743bc8770905b038426b817c8ef752e44b2477187c6007c0a394b911ee251a23cc479123d1d8e49b8ded0eee24ca388cf0b03de241a35bc6b712761d8c6f6435987ca0f8c1ac87108dcb1dac3b289a88d6f37b435b86e522661dec9e3877113091dee6f686e50eca1adc9e389830ee311b46f6895d0eca448a372c6e50eca1d9c4c646e5934a1dc44c846b788f237b44bf876512f511e623c893a899b229c7ce44bb801a0e5c00f8a8b0d864a7c266832312d111e66f69145097625343bd84791bda1dfc4a5899688f337b43bf836f07320e5c1ca86e50d82172ca4189ab130e25644a1899f08f23cb435b8311042a26244b980ed068e3ccc4168f5f12d644ac79e477b872e1b0c266877b08cd252e4c1846d12b244cc88744cd872e13344a544bb9bda0dbc25d90ff0296003400f9073151644cc07150738296003400f9072a28f0daca2c44bb9bda0dbc25d90fea247448c4cb4ca199420c2225dd14f0296451c2348ded0efe454425d8986a2a3052c8a38ceca29f453c899894ca29f052c6f6836f229e451c87f514f9bda1dfc2348987019225aa8a3c3e307ae0e5c26f86c308d545168a289a50f1226428a2c77f0f022632789c39708cd25367898dec88f30e5c1ca847892971b0c233472d8d7e1bfc396477b9bda0f8c1eb800d072e007c4a684df0ef6252c54591330d8625a23bccded001a007c06d80e303e22a2c3bc505b87ca0f744cdc35b2c8125be1eb800d010525764ae899b040a25ba2e0c5c120b525a606d846a84035444a934121824208041018968a25743fc2eb89829e271dec49b49a185f63c4a23cc50308f126564d085bf13293fde37f8ff68ec71d8c49b50b5873242d2891c959221f08144b550ffa21e26944d1877b12f5263e87f89328ef31de44c789910eee26323bcc779134a1e0c4d447798efa1de44d14981930226143be89829357448c3b9877f1355448e4d387691349446e3b9893ca21f443c4bf877712f9443e3c2877f135143fe49b8777127543f601a912ea1ef062c8c350f58d9a2492861d553231e072c86150e79eb618ba872c6752465430674e885d2c7142d63608582a167087c2d850a1926218f449e508f90a23a748f7508187ae0034042505b932e255c2e28998a0af245c4968205121d413e2b894baa09308dc8a35037872a0f14491502f840a24b2735c6870cea39aa785c021001a005400f89289943003400a8f0a9063108403884a310611b66076831b19421b6224bd531092d3fce022964c9f6701cc24f8b6a9f5b17f420a865e9ee30fc47b84f999f9a49449b24f8b805e43a27b8c545138d3d0e242852109793cee1ff960885db0ffc1764f398d063712786c2271e6e196277bc45d25f641ea755c2bd11dd38be974907a93db27b45064cd385fe16b46134a2d881a3c5a380c7011f4526be19589ae835f06bc5168be897eb0dbc165923897632ec40ad8be897a70be417d82fd25d92ac65e98cd31562)) (q (ReplayFast.packedGroup 6 0xd3406882430df224cc48b90a10b7607c2068c1b9069a008400f8589001a00e43cd8761122e0c541cc8f550b66536c23c4021801a00e43cd8936803f003401c879b126e24cc010801f1262034409081b9001a00e43c8893d122e243c1a6927c82430344090800d00721e441f283dd0692173c32f813b122e081c496413b85aa36a2090c1b9001a00e43c8876100360c3c1a48243127a245c31c834706b1034600680390f2206e43658399072e1aa4382821f0dda1d841ca80d111be3ddc49e86410e7e093448a40d180721b2c1cc83970d521c840dc83150ec21b5c3588f111249007e00680390f22007a010c00d00721e442d9801f824224c2006c01b00720e641cb82830576247c00686bf01a237b43c795d5126624f41a686a910721bb4382891b056e245c19182ee802b084c496400d8042007c00680151252006c48f82bb007224dc3c38ded0276245c365821c8277006c48f8937062a1e1c01c938111d63d1473e88a51216246c09d890703a20bca15bc8a51bc237a4423866728510a0e0688ded2baa00e46d48de112661a0441c8de8848700e448d893322420b0c48a421f869a0d1c4ba40d181a224aa10ecff70f51081e10389128373006c48f41478d5e16dc36b40d18036247c3c48932803700e406889250d9208740a383d7001a020c1f2839900360f74789902d0505051e1eb800d043a020c068803907320e5c0dc8387124a241c36486a907c6007c3828721028e40d20dcc039043e1b247fb81b8843f0344492421d807203441cb89250d921354233412187320e5418885a881a300e41cc8021001a0e5c00a801f01a237b410f86ff024224a449987830d521afc49b41218072087c743890b1e46249c078835f01a24abc27186ff024208b41cc83970d521b1c35f85c1043a24da10fc0d1037337b401c893d12661daca18893681a3048401c8021001a005400f87930f3e1e74499893d125224dc2e283190d6203441ab8741122a246c1ad8ff881a3034418f412180720e64010800d002a007c4878121056a0d2449e8931126642840dc87610f3e1e7449489370d6216ec36a88df114e3ddc10f892d0d8e248c2ed88390af9087e1a4893100720ad449e801507ba0d44965891505ea0b641ad82b70e86034404e41b9807237b43b589371e6217744914121921e0f941ee812106221ad432c4121a0b60484192803907ca0e6400a83dd072a1e4c957839124c63d6410f412187ca0e641ee839505b2087a06ac5751b81034627184e90902249a01cc0391b5224ec06881b9061e0c741f283d7244218bc2988de881a306e44878243126e034449d891701aa16cc090876112660b1c489830f00720c2448d86f506ee19a434083731bc224f43cc95d4861304843b08fd3127a0a04377860906ed08060da8c6881a3090c0dc890f01a224ea06ac93b024212d40dc830f001a00541008063064e035401c838906b627ba100c3d707ba0c2206ac00d002a0e5406a8200896b00e46df8933096a090c49b44b5837217144874309861210eca934243896a1b041cc83970d5243bc25a81b90aba0f5c1ee85d704851576360800d002a019c03185d71e1112d60dc9056863f13b4485431187ca003400d801507ba007c1ca82270aba1962187c90f12660b2c48f4243887640da0dcc1b90c1224ec01c830f050e090a187c1b90c1200e41eb800d2acd090e49986151225084e1cc8a3483730f941eb8de90c5e06e418f9220837300e46d4893b07ca0f5c6f4862f04861a4418881b902421e941b4863504ce158c3b0821b07320e5c00a89b9200a160410987451eb61aa412b86cd00a212d4187894112ce25f44bc86b912ed0c460dc821b00720c9412a8b6707ca0f5c6f4862f0c6a176c1ad800d002a0194347827e85070a0c1884581843600544d789b8896b268c4c4894312d61ae44c3447988f212d44d14531925a184449944b588f2267c2db899688f326542da85bb13310dce372835306b31be40f8d40123e106e61ee83e50372197c1a48039127624f448a8933126204843b28f9511fa22ac471943b125a090c3d287a3126e1ab42dd86d723e20c6c48b89030d9e07c41ac8aee8487176485a41b986e60d7c23c874f03721e5449d8243123d06e61b98399072e0d7c23c87490d521d3449d81b912290dce01c893b02421b643cc879702421d841ee80151e0e0f8c010800d003e24544998929126e1ab42d6834906e624c427187470c7e085c2dd86d511be238447488a7111e228ca1d85930b2e24b434b84b51246176c64e95491da6160438d44b582421d841cc83970a621aa425a90f48b5b0f941cc83dd072a087e32e821f0b5a1ad62ea892286e71ab409087610ebe0d2449885bb0daa237c453943b125a43bc2ed892286930e641ca90b28487245449982c3069204843b083e507320f741ca89370d5a0c541b9865d043e16b42d985d50b9e1b5c996824286e70c5435681210ec243ec48d86b506e624b4425949311c624c42dd86d68373247c49982c3024200e41f183d70042003400a801f0f5624a40dc86c31262135c492863f096a373236cc915123e24cc16180391b511ae606386d889030e5c1ca810309011a4635c86ad12d91a3e1eb800d15e2020a2afc6cf0b050c4650f891284270e5c1ca900881ab1514aea4039807224ec06a824f042640da121c5b31266) (q (ReplayFast.packedGroup 6 0x2bc17b878b227a17f401a863121e6504407287c100ae08b416f82e52862204a057c0350552108c4ef92290b12523c42f88650f96214c3e3805700aa08b408482dd015e0d7c3c986ff28661d6c1a48ab100ee2f648828bae86931bfc86a80df02f63f4c6fa431b8b6609641918d79006a111417b831b064a0ad63c5913d006a18c41a490c10f82015c11682df05ca0a2415a93430fb22184a47863d1426080c5444349a79e28341018a82863701b45f042f780da2e7a12cc31b1af20d2412c800d07ee01bc1918d7904fa11e417b92b11db217f484f92e50e46158c24742f787fa0bdc274842d273e2acc8608da310a21ca40574479864609f41fb847925623b6439585830aae277c62644799af21114240434986360d246c5444790ea21cc43b88530f8a56141ce4349801a0c8c13e83f700de35e41fe834925623b642fe909f25ca1b1c39185630af22894223842b08f2123e1cf8d3b10a208b41f294110cae3c8416e447998a6149462d444784fa3b642b194b486930c8c13e8d7907fa111462782f7085a3634860939f10a244f447a8dec85ef00d41fe887510e621dc4298e9d10ba1f147548eeb291e17b402b821706aa03c411d82f7107a222c45883490c8a20dc22384ef08e10d267ce839e85370ff443a88731d3a21748608ea91dd6523c2f693cf0536191414e80f1047620eca22848e86370c6c6bc834904b3367c12c8347868e0e7a1a4c31b00de0c8c15d8d7907fa09f41fc83490c724ac476c85fd0d8e158c2c1855713be11e429884d5085a4e5c25a4531a1fa315223ccd93272e31421a4cd79069211e424084e91566362211fc3fd10ea21cc43b88531d3a21743e28ea9291e08fc322883689d34e5c6d0448198aa2acc62c4479864635e416c8481068e36821a8c03507fa21d443988771d3a21743e28ea91dd6523c2f68057042e0d54078823b0fc620f43ff88b10b26155441d93050916066218dcd7906460c6c6c5863906a216cc15d827d07f23b642b184b508f11356006803510e621dca0883e50f8a0f7c20f943f0dfe015c11684d4896b00d41fe839f268e214442d885510ba1f1c43b948f0bda4a5402b447984fa0fe476c8563073e325c628830b0b0e364218dcd79064611e46c585b3064635e401a83fd0636015c3e187c10f8a214c74e885d10ee1204215831f18b20e7c1fdd0f107390c6e6bc803506360fec6c6431b845a0c8c13e8d7907fa0c6c215946d0a52313c16c8d9b1b4e0b7c1728acb1d7d0c6e1918d7910ea21cc43b885310ba1f14240831b18b112061fc827d05b202148828029197d11e62128d97007a314401a8479178a0c3a1a8c035243e23bc9e7887510e621dc11d88530f8a0154240863907fa21742f680ed06a212d226ac2dd0f263c8225acd95297609f41fc9214891f1f8c245957289030ff4477887310ba17b401a88770f8a01540768e9d10ea214c90f93cf084a11e418d835088f3365c01e91ef18a10af6439887710ba1f1415e446786be1e4c957444586460b646c643e5806a3a7442e93430c26523a1f1c5b5291d0f76422961d2afd0f5e1fe88ef243e52ec96a93cf10ea21cc43b85530ae63e74903885d0f8a22a445784450bda4dc444d888b01da123a1ccc8532512481a1cbc051084a21d4439885310ba0e7ca4783c51b010e563ff888708e10c8e6ae83950d020c8c6c54395a8c635e2191c3231ab90dce1338372869b09fc94243239af23b2c3e288770f86214c88e8323072a0e7c477834d0ac61a242fe910717c50e566bc832300de3b2c3e0885d291e16243e288771d3a1f0c429823707fa37c49e7936508561a24006851d073e0e742b190f108ae397c6d38c5b0bfa108cb078a8c86e74b946e24323864635e41b98d5c86ef09c42f892192aad0a5e40d8271234252fc89f82970dfa20fa1b9c23706ae4f3a1acc85d0f8a08fa1abc6811b150d4679594ba869b447411b95ed17c10c8e6bc83231b0a35741fe8ecb046e1f043e293cf10ba21dc344948f28da10ac2c48faf1b1e107c9024323864635e21a4cd971566364a191cd8d06464f3c11b8d5c868f41648bf4327873e4304428432584ce0c3a191c6751ab90c7e4299289227d0c6e11f913e86334914a3643158cfa56fa188c00d0bfa108c03883f5136e4492187c299148a3a4a184c6a109550bd613590e485e71c7c88442d9884a00f46bc42d5851a08dc13488b6858f0584a20425384360b5412942c38e520fd484482671ece40f41f388c0856f1a0c7ec4283832610340ab9186849b02d45b142439b760174601422989163ee2099c5f11dd22164428881f106e04cc3d64223836a318a0e0c0b30052050c7ef81c10c4e1cba10fd2510b5d087600682230452008a109c00d200e4d343ad420786262ecc46a41f183e2053c7bd41f197a2345a0e8cbb909c1073e11b823d1b9d00de2f580370c3106e60ae90f6828f147ca72413ba0de3222090c3fd251e48ec1d440d190e623ba01cc31b039e1eea010d31519e5007e17e8f6c803712149f04015a4163c54980400d801a37b400d8039123e24cc00a8785126e1afc7fb4015801a37b400d891f223624ca006c00d00720e641cb87610f2206e400f858900420c5406886cb126624f4850834d10721aa4376873f11fa238c0a3801481a3003401c8791127a008400f85890372003401c87910ec2) (ReplayFast.packedGroup 6 0x1ac46f18bf31ada532c43a88530c7210941a483c3073e0e746df828f0c7e16ac64343499ada09341a483f9299621d4429889310e614acabb85fd0c720e7c1ce856308ae279c320803b289a5044147841f1b79166e2cd932e8d6b12e4a5a928e86930fe423c83488d6335b43588bf3299621ccabb83fd0d6a330c6e183f927e241dc68e46b5a99621d440d8ec71bd51ac66dd869710ea206c355cec71c6d0e5e43b87c5006a44e41cb4697a6ca38da348c15b19ad1a3e20f8edd07d9195eadd94ca85bb0b7421746418e2601bc32083211855190647f84c10906122c1f6841f28ce311a1e9c03b289a0ff443a887310a63a7442e839f073a42341e9935c8b5700942d5463f8c7a532c43b87c51d962da231ec257048e27da190c7110642404a147d4cb10e6217474e803b289a1ed475484e1051e4d72313c181030649d46a64621971e19d45ab461b9c521eb230cc0351d9645dc66244878d0e48ca1cac2a72c790a762f5866700760ff4a2f8363256a563443a8873053a567c74e885d090e3bac1d380f1072a066230ac5730955003600688308c27003431040f5801a03d2267c00d099d184600690be8bb3003454a45c1801a445a2ddc00d1971016e006805a8433003410c4433801a10ca082c00d020916de00691828a0f003428345af801a427a2d6c00d0c3516a600691408b030034a1f457d801a4e722b9c00d259d157600692aa8a63003496844ef801a46ba25ac00d1d9d0fb600683ec81a700340694023801a008a0bfc17f13a510a6340923287d35044428439b88ae147471243578cea0ff476393e1103a207c241885510f60e7449c8428869b3e247b4433b801a0fd421983e906990c6e2c490d685b34ba41cd40af8cea0cea056cd79015a12d430485311b5102b605683f705b23ad40a593c51a2e02bc18d8c4f09de0d5c6b24555a6464452277c00d104601bc84f8da9196a37941458f74863702b41fb82d9004a0214057831b1896359c01d8324815b02b46bc41318076100c09840ad85b212d405684ef05be00948ee8d8a89df0b6405684b51af200948ee8de90a6a35da1b1c36328bd02b66bc8d5d015a0d5c25a40ad9af235746b78555096a13bc0564555896a00ec16c802507f2021418d83251acd14d68f7925128bd0cee14892b4863702bc1fe831a86230ff418842638be20ff4215887510e6206c90393051d3a217413184891dd64d74078833a86af0d5c4f5428fa7060a3c7a08e6c8a633eec6f444ef896a13bc6bc44bf88ba12fa277c00d07f2460c6c2840309d251b47d7842a89d3444c43944b5815e313a247cfb721f112362fe8636815b345c87c83fd09161f5c41d85f90bf61f644308853007612049ae8003073a02b475c43e587fa0f92240c193028d0f9676f94bb073e0b04992431b989a35dc7e6925126c502be057831b00c22d1218dc31b084a0b641f281b501f300349e28423240600fc0129111013e01bc84f81bd05fa03e415a908687cb0c6c16c842507ca06d423cc00d22220fe4219813d1d690f9618d82d907ca109418d82d925a6009401f83c31d7511168cb8d7287cb10941a483f903690d2600692d30846480c0129111013e01bc75a81791afa09448de812915290d0e38783428647121428f84c0863736344108da886234d8c16ec0c510e90b660578b46856b00342fe83f90866108c037909f06220fa42cd89e7220e1aac54642598e26279a057c0af1af20ff416c8259056a2f5c13d92a924663e343e487cb0cfa3a7442e88750bda0c6c6278d8f1dd60b742758d86863736146278d8f28da0f943a58d8685ef03b41bb42d9815e35e412c82d905be313216ec0350932211429a82dd21890b7e39d8ee885b30b641918259015e35e4836827123ee345c01a83fd02650b6612c80af1af20ad416c42dd830211bc0478f610bd90b6631c9247189a35bc1a88ee928da123215ac32304b202bc6bc8271055218241fe84250aea3b7ca5d822d05c649fc43f4259815e09c44628d8c815f35e412c82b505ba0ad405782591af20ff416c8bd705be17f462682f718ea01e47c687c91d3a2174a088eeb0bda107c2758d9885ef099c9728d731bda1a0ca2942df85ee292424042d9856a09641918d7905b20b7c17b89df0b12523c92e885e85bf2f745f0917f13be1f042c493e4856b362c2d980af06460ad415e806d04b22f5a15ec9df0b360c4215ac259064635e41fe8445056a363415e807924661f248608c4e857b09bc15ac03517c22e7c19282b517c102be12c8d79015e0af416ecbdf1b3e3c0c8a942bd864635e41fe82df0bfa0b7418d8531069245fc11e945322a61f045ea9267057a1a0c133885d07ca107ca62842b0bda195c27582e10f2636721a4c63907fa364c1a8842b28da14a46cc86371b450c6e5ee8bd9173e45fca2982bd0d0651b43e08be317b61d2c1f242dd85be0c8c6bc803513be0b742c4948f10ca1f1c773826f17b90b7e6bc831b09020b7c5598a4917b90b7e6d082df17c10c6e6bc8323084a0b6446682f79b420b7e1379152815f362c19185b304b235e418d86390bfa02bc13382dd05ee0b7c1a4847900da342223cc06d17b10d261fe8f8d26b20d445ec42df87fa107c31b94110f9221cc03c842b17b214a45f142dd87fa277c2c4948f10be21843e5887700f210ac5ec8d090a523fec5f140af8b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca4644437786ee3452320c4250b7606ec64285272a06158c64485fd220e153c32b838f06f22aea2ddc2b50369164e31c84ad047e149c64282b51c790e6e6b6806f0b5e164c721806f0b5e0e6c68a459380de16bc1eec42507a706d4644439b80de16bc31c84ad084a08fc644852f036a392c04f927f07b90dde1fb806f0b5e09f435c92f91db2593c58a4357836a326a1a4c3f700de16bc1a480f918e10d265968b17172610cca35849f10ea2cf43fb870a864b0c94193d2b90d6d0c960c483f71ada0d2401d83271c920d5c5c1803b064a33cc08693b2864b0c9493b4357804a0c94042432783120d24193818d1f3236a2193cd6d031200eca2683270e520fdc71f9237245a115c0b5839d1a8a578c42843279ada04842978e4c830f0c9ca69412180765134a72928f0242061c43a887310a63a7442e839d073e3aa49ae8569042e3a247a0859286930d5c1a48c89084a0ddc03083d286ef0a041fb900d17050d2664484251c9200f41a48dc086af0ddc1cd827d1ada02d439483f706ae37ac63693c50b76191443a8853073e158c32083e1220d1916a3593651b790e6e1fb900d084a0e6c3258729073618c42b192771ada00d42129347021a33d401e8c2e87370fdc1cd872906af2e141ab8b54873735b439492770c8a1f0c3e2885310ee0e741cf839b251d191601a8ecb22ee330a1bbc3770c89195e7e28da886ef09f46b68425049a195c2a78377062236a21bbc38f06ee36a47e28a508caf09f463685bb804a01bc9008421104600fc7ee82b1200a0bec11085bb00c5192e5c2803d162119161fb900d049919067e38fdd2406469a31fc49908420fb2313c76915250dde29785271cc908fe01a83fd2c1a0484947810d10ea21cc43b864110a621743e29503073a17b402b8577110106266b6862706ee08fc0c48c028c4f08fc0c48c088c431d2c12f851b066603fc0a44297a87a40e20c4c1891ada0ddc14b461d8a56192a2f3d03b1af90e2e134828b1dad06266b6829703120e2c01d852b0d6a532ca728121289a21d4439818710a63a7442e839d1d524d74aae943a87170ff49f688731d3a4234754885d007657bc29586b5024253c49ae8569042e3a2475c8889091222b42f3924e8313062409dc42502750a5e14b8e3506b2199c16f8df286b30ff4aaf4297831210948378c82831335b41ac861d052e06241c542979ada0a5c1c5cb9706ef15d435a42979ada14ac1fe80352996195c43a88772c1a1f14087810b00ae08c46f4837707160a5a1bbc81b06ed18761ac8e32838f15d409583c714c90626a6588731d3a3aa442e948f042e0ff42f688770f8a21d4449924d030e062401d944d0a564ca48be823b038e400a30cc16709df02cc7ef84ee880b043438b43599ada0d64a65887510a63ba46f443d3807a2e621accd6d06b20aec202803b289a0f4c94786190aea3d3c774861d171e0c2c5c4461da446072c51c4619807651341e9928f0a5e23bc1fe8b8d0d621f04428917726e20e741cf810b039615dc7758cbb0fb221849ae44059ada101464183fd055241b401680470c3223bc71a8ee910a221741d485890cb618743a6927f20d51876212887e8c3321d44298ee9072e2e32202c2bb084a10142ba8f4f1dd22e3c42c885b006a207c3e393470beb015c087810b04620dda202ce5b007a324a1acc359299621cc42e8e9d10ea214c21281b507fa1ad47748569073a101401d944d1d524234270935d1d12085c75c8889091222b441d85e78bea164a202cb190cae319a1acc359051e00eca2683d3080a394495b8dc6880b4a3c1478639069e0c2c5c68dcb07f70e741cf8ecb2bba1f021acc28f007651341fe835907a623bc94786210c3210143e187c10396214c74e885d21820fec9a343d390ea19044298ee917190d66147803b289a0ff405e83d311de4a3c310840503960d649a385751ca1101691192670aea08dc6e543598396189c31f9370851f10940da8c932572318211fc28f080a08fc6b6806125f2532c43983590bfa2e8c01d944d2822107c6024359a99621cc42e8e9d10ea214c03092f907fa1ad42b4839d17460d64605423f9ada1014147823f0bce2c0401a94cb10e62174a4785890c3a307c2fe89df174e5134a08841f182d1876a6588731d3a109401e91ef174d179e1478405047e0ff46b6842529960f142f38afe86b300eca268ea9211a13849ae8eb90c8a122441d423f847e0fe413e8ed90ac61ad46b6423f9ada0d641fe9249084a55dc30e8c871c8a08fc5c0435987fa35b421294cb078a21cc74e83590bce4eac58845e790ee1f1401a91390bcd1ad6a5a94ca8c3b00f45708d0a86b30fe413e8425007a47740438029029614ac1fe957729962cc443a887310ee214c1ac861c880b0a3c20292f91805179e43a887310a621741cf8d81075110161478c03080a38cc1fc827d25623b6436385630bfa01bc2bc86c30d691016719827d1ada10942d583c519062df401d944d0c8238dc47790c10f822144994839f045a158c10184050bcd1b0e20f85730d1d1ae61fc827d192e44ea358ce9d10ba4304754908d09c24d7410b92928c8300d41fe887510e621dc429885d0f8a0e741cf85ed26e245dc2bb96268c7f43043e045ab884a00f45c791dd006a00140148cff22ee111c3e1946b0006394c05494fb1a990d2633a82d4851f) (ReplayFast.packedGroup 6 0x23bc947946d0a521824751868b119e221c661910508ba21443dc885d014e02ac238935c8c971914591864b211e4412325cb2316be4414185858716b1191601d90f9064e1f5c3ec8e9d0bf217ec429800310c221cc1ce935d28da388231ec8512209164e1cc928e85ef0a04806429d84ae08e44fb40ad8cf21a1c6e54081884a0bdc056829d20de31bc14e80ad010215fc274c03b2542396c86f858706163942040c0ad010237ba0b6d0df0b0e05b214ec0ad05ee01d41d183f925be048497c83fd282e36ea0b6c03b25420ff4a0b90df1b8e0c2c6e640ad85ee0204056816d084a41bc1d1812b26960f0c53241d1a82e4e64633416d85ee0ff414e80a502da28ac13390df10b2214442a881110ba21dc0e88ec0814b02946b644b787b20f541fe941721be161c76993991ba10a7617b80ad010201d41d1812125be0f6c1ea811b02da0a7425b851d208e07ea25bc11b29ca060482381f2853b12dc6ea829d1dd20fa46eb44b7a572390a056c2f700ea0e8c1fc92df02420e8c1fc92df25f204ec05643fb8256287217bc2f7084a02041d181c71bd10e6e3408e4287332b7c1fd42f7810200a417b91dd063b0e8c21283c70c790bde03a83a3233a051e0908d6d02770ff4052cf8f2491020603a83a30b66048405292df07f20f6c1ea808105ee04eca088873251e38d4a3685291c7a18dc72540a580ea0e8c2d9812101020c7417b8f1d07b60f54893816d22e200a40a38c89006a0ff4a0887c110a221cc7fe928f014a1474001904a828f01d41d185b30242020418e82f71e3a0f6c1ea912702da45c458c8b8d2822051c4398b95251e18dc2948b9a863b020417b863900ea0e8c2d9812102da07141cc803b1e3a4b741ea83db073613a41a8928f0a3a0394a0887c110a201541ce810908ae07ec25b80df0f260c747c344e99e3a0f6c0b692dd16ba051c5ca84e911de1a2431b8b9a828f05b496e80290902051c59f818101663e5a1f2d0f9064e1f5c3ec85f90bf60f9442988610aee0e74acc935c8b0b3a8c6e0439b810238d21ccc08100ea0e8c2d9812102da109496e83d28637319c7658b1881b7147c642408180ea0e8c2d9812102da00a41fe86090102046c1cc824f204a51f48238011005a039c0fd86d101b6161428e94130856178418d8872873301d41d185b3024205b404089d714550a568b082512a29020603a83a30b6604840b682f7052a00a40408f1d07aa0f6c16f912718de2c3c1cc85f10b2637921ccc3fd006a071427186b30a3a0e643e1885f00aa0ea4084858903f60b5c32e42958c8a0e6c40a8b5507fa00ec03a83a30b6604840e280bd072e4a3c1cc87c30fae217c02a80571dd63aa42708317042a03ac14a8eae8c8b191432546b1836a2c32325c609084a06d462f46458d020e6c03a83a30b66048417b83fd085a21d47158f810d02182421285f104da42a4ac69231036a2c2c2facb1d20fa2c521ebcee9069e161c6e3439b85ee0e6c40a8b570c721db41eb4593a9a251b21c5c41f071512c625183ec85ef01d41d185b3024217d425882f725be0fe472442f7896217d417b8593173112c62fa8075074616cc090816d096245c46f444b180ea0e8c2d981210c964b7c0b686450bea1ac435a82b323de0a643eb8e9d138644fc43984b1251d1ad696f83f902751ac61fc88408c9717d417b84250b262d740da8f99163119162fa8075074616cc09084250c8a4b7c1fc8dcb036a3e6464946458bea0bdc2c98b8c8beb17d403a83a30b6604840b68f4f0c120bdc2128b6d0236411c0fd81f30a3a0604a72906f18e517d63048425036a01d41d185b302420bdc7a785f5102a2d7c96f83d507b23ba4320c5871da6374a2fad2b918d10a760e2829c85ef01d41d185b3024205b401483fd006a17d432082bb0102099c3228df30c96022c2ba8ee9268e3b7c42c8851062e08c440f885d05ee17b2325c16d038a0ff46398ee906a2214c7c9928e8c8b0e8c02884250cce0f1453446418b2610940da85b30bea3d3c01a8075074604840e280bd07fa38ac63485751dd24d1c69d8851062e3a7442e8ea91dd617b4a4780f1147a2352302ce2b1b8517d66f4859380ea0e8c2d9919d0241118e2108ef488630dac914439b8c72182421281b51626318434083d68717128c30283ec864b466c3f441898bee48c2090cd6d03120a840908324867704345db412182420cec293838b180a0d3c5d1438b8c1210948378aff01163ba442d87c710b2207c95c8639006a17d49b8433baa9e4a3a090cc07024214bc2938c0506762e8c604848d18190cee03885af1811048631c84ad084a048411f838b174641bc030833a87172c0c57c82bd857a0cea1bbc0710b5e41ba192c2a1064a3d3c6054325864a0a840c48d6d181200eca268de5181642dc4778431218221441ce8457246e37b2192c2a106490d5e0308be6864b10946058ba3007a0c445f342a183120a841924327871643e2150cd6d05420c9c01d944d1bc90c9e1508d6d069e107c24c8ed3073a115c03785af0c72208c19384d90a3a0482193cd43217633ca150c32705410d2620f849907ee01bc2ae860502e6118c1c642a18c7212b46b6839b06ee164c15084ad0c720ddc2c9842506ae208c1a44593847e149c71d437787ee10942c983770b7619040b5849f190a51ac43a8853073a115c26c84df0a9e)) (q (ReplayFast.packedGroup 6 0xadc6a940bfabba02fc1b1c7c126e1085e14e821725f200f46a14217807a2cd2098c0750746491c150403d826200f40e28075074604ce2bf82a082630634212813100aa35b4056803d0c1204cc1118fcf18bd04ce0998425026201546b68ff5015a00f430486b1006a02a424883fd214904c601e8131026735b402a81711fea00f41fb808107fa021c1338b25006a04ca01ecde9007a0a740a3821706c60c2c57e436386164be41b18b10807b0a7497c8147042e071402a8081084a0f5c1f18471007a336a238cb09254630e21f1c27d07ee01bc35c85af1db2593c61943d7828e0a7497c827d042e01540408eed0fb23a743e2886110e64f8c15b95a71d562cc21b1ceed0fae1f6474e885310c221cc1cf84e10b6a23ba1a7d4a118d1051e10b81c5028d0a760568da8842f35b40e3c0ad00aa36a49358de8828f0e8c03a81208183202c13b856d1fad02b605683a300ea465c15040ad87fa02b402a817107ee1a04216887510a63e040e3959b09061c4c80784de815b02b46a183fd282e085c02a935304ce051c76582370f86202c429904901820e7210bc05502e202b47fa806f167a0c445a082b508e102b60568055084a3fd42d983a3078e0aec2d9829c815b02b402a8ff5084a0e8c10b834f1fea0aec21285bb015241241888b6c869f0aec1e3825713ee08dc5b44217815a015410b80a91fea412458840ad8576109405681b5028f015405681711fea02040a383631d961f0c40d8ec71a16518c44e86891bd9051e15a8cd6815b01540b88ff501020ff40568147186e30d444e87c5187621dc344842c815b01547fa8081069e02b4751836386222cc21a7cea3165d02b602a81711fea020403785af21f21f6474e87c510e602b494785251d962cb444e8b32863b33f48ed8e5a851f19e43368dd8842f02a424641c78d02424c21641479d962c22056cecb1655015603a83a300aa04846b6808107fa051c0e380ad051e4e6410b866d06c60c7497c806119250c761fe8081051e4e641a7831c86c700d48bb810d0f824d1c42e83e2869f2e3435c8b8e863b2c4c185c57124e10a3e61894a1273233fc35c8cfc815b02b410bc07507460154ab081208157009405540ad828e01d41d18055024216cc04080ad07f205e475a831c838f051c03a83a300aa04846b6803b289a4a840b681c71a9235349cb834f16724be427441c79dda580c3eb414780ea0e8c02a814681570fe40bc808280ab015405583fd038e4ae47a78ee92732347c6a68d4b224e31142c3834f1a91071e02a80ab051e3d3c1fe8081038e085c9cc830b006a02a48658ee886170c2c648806117150c2e185835580c231ba185cb8f224e2c4a147c0ab010201540e38131042f0ff47a78ee9273233fc67d91271862161c1a78cf8838f18247a7828f102a06661eb8dcc80ab02ac30481c507fa10941d1819900a200d49cc8217220a1174428885b10aa4b5474e885d0f8e21dc33e86670d02182c02a928f28da042428e830b01e2351c0e383871886449c9438d50842f0ff40cc9399038a020410b8cad25723d3c7748ca31962214442a91271d3a217443b8c2528da03c210bc3fd273200d40e2848b06c637fc3e1885f10ea015402b85ed291e51b418b821501da04443f688a71e521a620ccc609038a0ff421283a30d9e441422e939910a2215496a8e9d10ba21dc333868128da182c18580f1188601840e39127168103c67758ea909c24d741aa821701e2066494887fe861710940da8c3d1a4a0c2c690460b88ba122c85581550c1a182c71746cf8102329c24583fd1db51b0e666834f198d1ace428885d291e00d442d87c700ae085402a83fd0bda03b442a88771d562b7c8609292816b00d41ce839f00061f5c42f88752c9623ba055c0b50155155611b8d22815702041d180ab0aaa2df497c8e348aab11a4212855525f237a22aac3c514be1174593419180761552068ccfd25f22ca2055cda901020ff405580d107ca458c3598ca9188a50141ce803b03222142359c08107ca458c3618c4287cb34f4653910510aa538469f40d1804a1acc8b180d107ca02a42468c8287cb02041f28c3081a3458c1fe80d1220a117496a867518da0c2c6f546b38d661b3c054848d190600fc01283fd282e0c447198e372b824b2404f82fd27ed1b3e0408cec8d670344a4e851f1bc903460408cd081571acc0688b1101562df2359c6b30d9e2c446f2848116f902ae21281b501020ff4055941716d11b3e3598b65084a06d404083fd0156505c5c9958316591b0e0408ca50d6b441488988508d670ff459f8b39282e0c7c59e448d80761aca1f2c08119fa0fe4042826707c903467cc8645171e2e342fe841f091a2e44344941101a11acea4c90f88103208c040468b8be24892325cf4f1dd22d7c2c3834f16b114de29b834888e32c2c5a090f9113a16bc74e8b43167621cc3448f3a863f01d41d181210102029c03a83a3024202040558da901df00d41fe8ecb046e09a43e187c10f8a000c76f885310ba21dc2b4839d0bda4a3ca3680ef095e506c75c40ab9b520c4443383f9164e441422e885110ae2154777887728da37949318005005a020c3d6814b01522d041fc806f0bfa10cc241838b09423d6c87589e6814f029c5888c5f1d961f0c4299105185d029e0e2864b014e47bc2fb87d7260a0c7c35940a786a2) (ReplayFast.packedGroup 6 0x2e8c8b1842312b6027c96496111d363e7c12883852a2a05f40fd416d9816051e15e8ba281e700f460440db84d200f413f8a0c815b06d45d44001800244740b680ad1ada1ecc5be40ad87fa09d48228001228648cc3448f8d0a3a1f2c43a87c910ba44740b68147015a51b45c28b11170e2dfc0d590c90e9616248dd8514815b44745be4001828e05b41fe80ad228609d43e487cd1f1a48cc8228e9910ba215434483dd01b600046b6852b1c6500069958457208a0ff47c68425074603cc2fe8001007e027c9648e9b0786525c2f240018a3a0ff46488c9f220a147c61a8c952022107c3a58c4900021962079cc9d1cae458c28f8e6081b70ff40568275208a450c3e588751f1a4cac919868907ba3b842bb85690f92217474c87d1103e036c6b6852b28d612e434b8e39083e1d2c05a8a8d0512162413083a9074a4d8437d80f31d6d036e2b1904507fa3e34212818701b6256c8b18c8c81b717f41fe8f8d0a3a036c01f842311ca027c7838f9f04a21b841c295da81b70ff47c6851d07fa320c06d841f0e9641f45468c43000316241d483a5000211bc98881810a29061e64591631c6e147c71f416d828e0ff4056827524664114770868907ba00f42b183f507fa3e3428e82c328fe39320a3c3fd05e904ee41b885d0c7504ce713862e826300f46054109a3724e52078c5fd220d03461fe8ecb21a617b205fc46f09e902d62fe88d8815f09d43448529127d02b613c8428814f3f0400483f700ab127c85c403d80aa00f49e2824c814b05ac24f83f709ba18947d3918081130e64936408187f2403202ac055011202041aa8081014a16cc0448055007a10941d180a710ce35b41e380ad0d7216aa056c5b307f5029e87e8b12810302940448055007a10940538081036a11e405694a11b9902b6ab180a4810300f402a8089014a029c4338d6d0b66020412b8247015a33141858b56815b10942d983a3078e1a1c56240a7aac63182052c055007a01d41d1812110ce31bc044c3fd015a02940568089007a058c8b880a6815b022402a803d00ea0e8c090886702c645c40568eb507b232247748f4f06b22154639867d10ee51b46f281a311ae3232056c03d02c645c44338081015e2c6461b910510b621543e3887726e24a3ca3681090a3a14a405640af807a058c4338ee91e9e0d6442d88550cfa1f1c43b928f28da1474056810926e217d458d40ad83ea07ec0d183871931022602a803d07fa02bc04480a507fa219ca6a81d0811300f41fe808910ce0292044c57f007a0ff4044941707f22c341a785b7015902be02a803d00ea0e8c0908867015e5354644803d00ea0e8c09088672572317a057c03d00ea0e8c090886700aa020405780b5063e319461a8b17220a416476540b58636479461b40af884a182495c8c2906b244147a7867d10aa08046e2887720fa51b411140ada2fe1f146f8887728da318a044cc671be22c6202ac08100ea0e8c02a8d6d0242022409d84e9015e05b497c80ad29420c2c5c740af80ea0e8c02a8121011235b409d84e907f200ec01e808102da16dc97c944d19f20c2c5c440ad99fe2acc068408980ea0e8c02a857f0241015601e816300aa45c404480a78afe37a2044c03d02c601548b88de9007a07140968f4f1dd221442c380a680ab01542bf8089015a01540578dbb038a181414d945e815f022405680551b7618e401e81c506a20c54a368dc520fa36f2056c08900aa02b40578f4f1b9902be04080af0a6a00f45af9053220a0f541ec8640815f14d466640ad80aa18e40cc8639007a07140968081015a00f4325910520a621441ea83db282102b613886c30a3e098a044c81500ab02249cb808900aa00ec01e80811b4a02bc9508b5e814f3a7442e80f08113022402a808107fa029c0568ccb1b96376422e9105253a4b542c386b2815b02b46e681870102331401d83fd088e10b486087c100ae080c18740a79d46022601e8081014e0224057d05329aa0f541ec8130814f015401d803d0102029c0578b991a1e396c829910507aa0f642c38ed31cc5029e01d808b007a0204a6a80af014e2e3a02ac055272e015401e80b51b4a2d7425b9052816b00f41fc85b729aa36944428b5880ab015475180550c72071404083fd016a332c6e58351220a10b4215946d0a521aca05ac0550c7200ec01e808107fa0fe42db80ad1b8e3314223858708560e741cf80bf016902b6028808b0102029a02ac08100aa0f541ec83f9015a04c66658dcb220a161c7698dd0815b00f402a83f907b60f5404083fd091e1a24a08885110e655ac67e8d1128da41f46824055807a414c02a808996b62d5c18f8b5c80ab0224004803d20a602b42fe816300aa4ac431991810ac60f7c1f4839e811300f4829816300aa0222056c6451719015604580810502029c5b2403d838e051c01e80ad00aa0a740998131042e3f04002906d187d0a763048425036a30f20e3c147007a071c10bcf4f1a59071e16f81468267051c01e805500ea0e8c0998ff51669051e0e3829d042e00f402a8081028e37a493582a107ae35b2150c6b9187d071e1d181c71ada085c01e808100ea0a8415b83d786162acc65842b7838e0e8c03a82a11ada085c01e8081056e0c2c65742b7838e0e8c03a82a11ada0a7410b803d00aa0fdc040806f04fa16bc2fe92b125ca329408684d50e2e))) (q (q (ReplayFast.packedGroup 6 0x3a74435843088cb0f8c1c283f903864b1c2db8e3b08c2512c232887283871184201838525f2505c201890103851196230852b10d63a741c283f907c617f40378835083610c2230c3e3258e001c6c48403070a4be400394171ab9110e201818b0a4e13da218c4030906062c99984f905121ce4914438587c6001c1c2843108864b1c7d98c4d190e30fc0a793fc88872e8c218c3e3070a4b1c2188de707d3100c2b883e925ca1ca4ad6443187c64b1c6038403282e1ada1ccc5712a0637921cbc275127d0e161f192c7070a0e5c1cc843127a63242218d26f0f9a42c46434399870a2e8a1cbc385000e313a1c2c3e3258e0e141cb842918050e5eb1d944b10ea214c4e04389a3a20ee21c2c0071ad90c7ea6790de861f14bc2938e14848b14b40c187fc84570bec1c441c3a68a437a0d6c0f11c2d069e137826917c9059616f8dac825336bc7d28d1a81b309bc5f84007800e4be41f192c71bc203646d4411999060f7471940d998da100ca0b8de6816f17f441a841b056e18bc38f805f825212ac2278904809b41ec44b84be803b08e413a880c800f378400383e3258e02dc00e8c8722b636a200ec0b7000e0f8c02f8fb3258e00740b28c86800f0f8c02f8007063e4b1c0268de7283a0fea026cc0708060dec8274017851648ba003c3e300be001c2018fb3258e036400b83e927bd005e1c28c06800f106c02285fd0b5e06b400b80070032070c08c81a70099070e5e98e6f2c860a8c11540d981e2150c394838701b21eac17e86c10dd1036607885430e520e1c06c87ab03861b047849090803b106c0228027023605bc8128bd3048a453400b801d01620e5a02fc0b707c6017c1878c6f07324b1c9fe8c86861f4b1c187842984de0f92187c4031bce036e137857109c9017e1f180b700be320c18780bd2022115c1ce885510ee3da4a3680da861f09bc7b28c2a80bf4b1c02f818d061e09bc71983fb86f657aa187c30f1b7e02bc72343e988060e162b891672975017e963907d00be0e141378e330806121c6dd438588064b1c1878e3b04de147c7c6430fa232503420194171985017e83e92c7008a0c3c02f826700f21f3442a838507cb45647194385a1be33c44248e3a86f71a1c79c41dd8a1a0ee205bc18d07c64b1c05b81dc853f1a1c45a40b788062f9ca0b8c0680bf01cc1bd841b258e011492c82451cde067405b838521de0a7c19f916d0046549402f872527aa1694af3430f804e046c5e9830e830f09bc1fa80790f9a21540c343e385be376a1eec403282d0f5e16f8dfa878f01e43e5887528da380a1d3c3ff080631ea1bed33b1b710366153874d06fa03621bdc2a706f60b820a9cd23178615c4137815322ad0e962fe841f06ba0fb21ccc157187d0e5e08d8027208e07cc2ec84312215095687781d10eb63c320b2d3fd0aa230aa02ac16500a9086610c8254870b18c4942923486b30fd424f8432835f27f46628be9035e01f21aac0710552108c4ef809f259248a479b80f10af90d462fe83ed02521c0c384862f0b9e196207ccff501f10d3e1c789dc83d7062c0f5431f84fe4b9218dc52d0e2a130218ac56322010c460cf82c6861f02cc0b0914c861709fc318430987161a3a17ac3710a5a076205dc3f9017610ca16fc0011bc10ae68cb8e1c80f7057403d87d10f9e20a4403837105a246a40ec42b7a1de0a82094c4ab0252114c01142a184ba12ac3508582853b1bfc3c887308537547432e428f93ce15cc184873084c70a049e54251aa9636a211fc6c90ae61cc2101c20316f6465c5a940bb884601c401f92d31f8e009475a82ab027a05e48b181a50252008c22980ba843b16dc3ad81b11cfe00440a04217980611745db4203846e08f46dc4201846e16820eecba7232e2e820e8c2ff1e6e309a0e3c28f1ba9068e3448e58833306d46324191843a16c20a3c26b221904d63438e56826352f478340db98de055c06d4121878653d2089c465237d042634d87bf0fe623c438e837103ba0764075811281e703c46e240efa60e217a01ec60109610006000803c81db067c97540db9bca30ac9328c3e81a30ae46414001a7a60002066c6872b7902b67728eea811312741f64001800200f601e8bf28003000403683fd084a02b43d980cd011200d4655928b047e48f41d387cb10a6149c1ce839f21ba15dc30d87c0815b022492d8cab07fa00d41d387c90f9a1f2c3e2885510ea3b249b8839d073e08ec0768f79088615dcac28460811300049ef8b62800336a4000803d180e000418880db0d1203cc05683a3024200f40688aff07fa022476540d1807a03440848b0701de3052084c03d07fa04c45d181350f821f1442e8877028e51b457f81091809051e01e8c02826b00f47658afe81a300f41d1814717562c14611889d1d9603441cb814b02de05943e1846f251e2ef45e787f71f5602a460c84eb234902b695c803d084a0e8c60e8b03015a0e5c2c940f381b60c4495c83a30002048401e80f3180e1a2401e8135032204c42fe8199180a18dc6064199807a161c601839d220a120422b8bb720222f220c8c689026a00f41fa81310e76061e1cf856328fd05b60548190826b00f40b68c0b0bfa061c43a87f7103630345d1803f22c6108c472809f2c223f247838f9f03020a24128826904c254541e888f707ca04d40548bb6830f00f4212928f0a3a) (ReplayFast.packedGroup 6 0xa247da8b54833748fc03d416582ae122c7de40eb851209bc03c80bf9f1a06e43e8407b980603ac242851f07fe01ec09081650096106ca36887310d6301c2cf80bf151903ae03d8165024203ac29481f1180a301c606859f219103ae090816500f6053c0038231052a04840b2807b029e001c11881c3038a012c045841b05be18e460391370b3e0ab454683b9180a06ac86482db0ea2140c2858475238210cc7ad829f15722b3c2f08acd06520cbc2a98ac1154616441a580eb115e20040cd429f96ce0cb45f38c0d04d21a2448e862d15b1070e0e18295846e2f9a0e1c0071c26012c20d81c313ee27ec1e585490b3e142454641c3800e106c12b859f151a070c1dc4231883617f415490510cbe408c60b850f175902fe05f83b880f7001c090816500f6053a0f8c52b17ad01ee03d919717cd01ee20d85fd055201ec811865f0b660f2c9b581c38a1e30120dcc3cf218d0596090814f02ca2e8c0d385fd037200bc2018c07181a3efc2948289256610aa0dcc41b180a301c3a5859f1519069e9cb8ba282cb053c5d180ed0175053e0038afe8243048416f8e0082430e1400382df031a053c88c81210a5636b411b914304ea3b84a388f850fa24cac2bb80311022082418692bb0fde20bc1754121800e0e14090818d029e108c0b28237228609d47c287d11f1a00b440f83cf1fc23c1a0cbc27f06b901ee03d802d20d9048616f812117f2450c3e687c5000e0b7c5b7956d18ed04a618c956c82430b7c700800705be2fe4090819700da2d4462e8d1b02523c920cbc14f05be410463b414f85be2dba090c2df0242053c62e8daf1b6258ec88c8d6d24ca33020a7c2df029e0b7c03690df0ae221548bc887702ba2f2c6b68197272e31ec83e8c7c832f2dcc83e8b76824304b416f812116a2317405d8dae82430b7c090814f96e2335463c4121863e01b207cc02f037103b60c9851f24a5035e223842a817700bc28f946d24a621d443b8447032a065c42987c5073a4ca422c823b0462490a03dc3191dcd001e003806100f603b41fc80f9201a02ec13380d70846480c96982ab057201846be822d06f903b60a7800700f603b409091430fa220449638e1d02a709d4761414f80f63002090c0611b6d03b61eb807b800e00fc030842305be01ec1fc80f922224b4c901843301760aac06b80ed021235f4286822d077216246f38571053d04268cb8dde81db01846d440d7a5a60aac03080f90176108c901802508f20fe401f80711afa179c565835080f7001c06b80ed034e04840e292c700c201c40a791430f9a1f2c42a887521be188c2d78a151a8238cc8a187cd10aa437c3e78eef100e1f4440f82750c1200fc211807100a217f4295952b091601ec985847f1c8e116c22c8cf1016a1d2c01381090cb1053e0a785711b7d053e0e291792a0607c40a785af1a4104860d380ed258e001c030812122c635748a187cd10aa437c6c44121834e001c076815322861f343e5885510ea437c09041af9bfa0272090d2c7007e018421180711f920484719946d1c75054e0d3800701da035c0308d5d258e00fc030842300e23f240908dbf0ae2437c0a9885910b620443e99191035d04865b5850d024106be03089fd035e082c116951482a7437c42c88110ae20184137820b02a608b4a8a8ca2834f03b400392c706ae465c603412187ea17f499e902d04fe4ac2076c00705be069c1bb8e01070a0b7c00380d70242069c07691430f9e3bbc40387d1103e09d46b6803f084614ac03d8d2f1de2554ca9f845b08b2108c13a803f00e201443048cdd1c16009c05a874b151a04268e880230162042203dc52b0d1201ea084c15d0512470412f8261060e1bec2fc8108834f04846b683850732070c003412181ae001c01f806108460b7c8b18fc91e0e069c0c0828906b204847da91430f9621d41f28e05057a0a545208d3087cb458c1f28295223251b467043e5a2c651b4708412188463f240c0916300c236c468d8f6b19820a54090435985be001c06b916300c22ff45f28bc706b20af414a8bfb2b062ed21acd19717fd035e003806105be0d6406b8431036641841448461258e11c424089fd07c91206295926f0fa21f3440f885521be36fc13a826104be0f44199847f1bea33c2238c35908e230448cb8be888e314ac5f395a1180d11861448061034e03b45fc91430fa220a440f9565051206cc21184a50c42382a218c0d7000e0d64218846108e24b1c2408819228512069638c0688e34b1c0308dbe88c315c486f885b10aa1f4c43b84610d0e456ca818f9b181d11860308e8524de01845f54431800e035c1c281c307330b7c8a187cb10ea51ac701438585be2fe20e1c2df01db01846d640d7800e03b46b640079bc20f8c9638007070a01bc97c80d7038616bc218839918e110c662a8c4b142e314a0e1c0d707c64b1c6438007070a035c62792f918be56842958c8281af0f8c1c2806f25f24b1c00381c31f6616bc0dd846108e2035c2188480890f201440187f71d3a4c4a240c06f0b5e4b1c71d44318b5e149ca81856301e2195c1c7843088e30e1420192f908cb505c6d444318a9e2aea0e1c3e3258e11840e184311c663e946a0425984b21302218c3e3258e070c230838507f216dc2328e4f0a4e4d64230838507f216dc1f192c70386119472785270bfa01bc41a841b10e6)) (q (ReplayFast.packedGroup 6 0x1a446b9406d883617f400c806f07f245cc25384a9094a04b405f8483000e01b431995250ac63d6c36391290aae19741448511015e02ec74a8c6e80db006403783f922e6129409680bf000e099c06c812f0ac601b405dcedf047a3b7c11b80bb048d04be06c8019083617f403783f922e6129405f800713ce03ac89487250d921b2c190951704ce04b412b812f02c6153412b80c70ae2053c1238c911c9e4eb46c9414fa9be02ec11b89fa825f04bc088837b017608dc3448aab08ba343205dcc650176373a075c41b0b4a15840fe829a81b3006403783f922e6129405f84830836001c2fe8867019a0364314800b0e4a1b24365854d064203ac090d1370b3e0ab48038a8c81d7095c097837b01d604461bd81a31b9103aea6f92e3155a08dc664400ba25216942b0800b0105036600c806f07f245cc43382670bfa129405f89e70ac601b406340cd827a384a063cedf046e08f40e795031ac502fe00c8007017e45c4037841b0bfa0fe413e91732a4a15cc31986c70e620e9435c80c70956113c2b1841b054244dc2cf8289077200b41cf88511d3a4d0c58840c782960fe424181630c66158c0638b892a062d22063c6470a562d2a05fc01922e2052c00c806f083617f41fc827d22e654942b986330d8e1cc41d280bf0542167c77d8a8d0bb61e4c17240bf87f217f413e86330ac60e7c4288e9d00de106c8b995250ae61b1c39883a50d72120c25391291eb6155c32e8289015e417c63740af873e215c777871305b20c8c22b845d0642340c9cb8c3280f70dac957401980323782036c57b0af218ac894917280730f2c4fb4033805e0a0a00cc00705be00645b780330032053a019c41b007217f4019859f151a309c09080bf0b6601ea019c0390032001c057806d006502fe1378910806702fc0758032817f0ffc1378f8d0a3a14941618b6907f62c72036c0af00720064003806d07d22c3a057c03927ba061a019cb5922b62e4a00cc033070a00cc01c85fd083602bc2d99137057a167c5468c270242003c41983b91e5e006414482df0bfa18e414d892f12122464108821b0b2e2434458823704762af49a08ba08033167c20d8a8d0bfa309c090800f003244dc14480bf1bca0ffc5d1802f26863a744288873073e10ac2b1852501e23032057c033015e069c60340af815e0ffc0198039000e4f741008bf721be215443b82ed0ae2505c1b98ede815f02bc0198039000e069c60b8ba7019a031c0178563051229f2057c033007201c42d78c04806700e401982bd0b6601b40c34033815e00e416f811107fe18e401980d91b6609d477092330ac61a240d640d987fe01b406c83551f1a149c6b64111822200e2057c039015e061a090c5fd07ea0fb42be845f01e104460038de501d716bc1e5892081b716bc6f240afa7ba02ba063c0cd0b5e003c24c841b0bfa0fd4914865d0ea21694063872b0d9a0f2c26b850320c903362d78019001e17f41fa862f0e561c8cac480c78d5211d4061c3cb20c902fe20d91370b3e0a9c54682db07721d4473982a308ea3d6c2f0859b0dbd02be91f806c8073001c057803916f901ee828806c807302bc03d8121083617f406385b3047a00e401793291f0a1f041338e9d20be0a2432e85a713fa001ca6e403980f6036c06383ff019a02bc6dd80af017e0482019c23d07fe437c2b8912f10b2216c42a91792976540c018803310221edc3e388770d06083402c842b061a030c01c81110b921fb43f788a7105e166434a82ea818f01ec05780eb015e320c090807b015e036c0dc83ff09c6106c003804b046244dc2cf8289151a0ee44fe873908de01e47c6932b0fa21f2424b8dbb1052204440f886b04c208dca389131059a08241e880310066031c10384fa84630ffc1238dc9228609d4a3891311dc21f447c6932b006220442938209061a031c95d87ef105e1af20dcd3dd00d9036e03d80af01b6065e9cb80eb805e44c4045806d1b75036e0578121017e036c641807b015e048496082891f6a36ea06dc121015e02fc7188c8300f602bc09092c1051227f403c87d10f96207c43a80db1c723a8421686891b75036e20d874b151a167c6f740bfa7ba320a057c0af00f602fc20180da817f03ac05f8007162102be07580bf00f604840038197162202bc28f825f16a902be20d8b810b3e2a345aa80af16fe1d2c5c3419b8d0e27fa075c19b00f604840dc851f01d608c212fc3ff04ea3e32118c1b90a3e0ffc03d80bf00da10ac7c6887704ea436c63241b980f602fc090841b032e08c489b859f05122a340dc905f1d2a4552118cc87005e44c46df41f1846e070e13a802f1f0906e6642874b18be323411b86891dfd065e05f806d00f503ae0759136817f048403d80bf0a3e070a05fc07b0242001c0dc81f127ba2dfc9608289017e14ac29481970b3e2d1c8648b86832f065c5a640bf96aa450c13a80be83e306e4090807b08364f740f8852b0a5208c4aa292c105120a542cf8a8d05b61d2c8e08d8f1b8a0c1c11b914304ea4464770932b0aee15a47c287d119ee11640188033103e499412f83391a8d0a566c481978356391c0cb88d684634b041448dbd046e450c13a8eff22323b8499585770ad251c43e887d3084e12bc22c8829102221c416682090bf60c4c3de86bc83e3048403d81c381d64b020dcc07b0242001c0cd93dd2582) (q (ReplayFast.packedGroup 6 0x482a00ac5eb002908ee1fb89e8825308ec71a81b5047608941578129056a0a54a3642b5836a08ec6448129044a0abc28f823b05360ad4963821f9b16392410f93e8857b1a1c5344129844a0abc11d82bd036a32240948b82857b0894157823b05360ad415cc045258e0efc7f48469004255c453842b5863e390a157ce1f04774ae411d42ab8d0208c211dce19036a31fc112840d090a08ea150c7ab06be1e8a07cc40d01f10a7e3e487cf2c0a3bbc307945685370004703429590e63a746c58b8328d23222147c5271b1509be0bb8a3a84c308dc11c8b9684bf106c05a4247a3960e0a071cf3f2b6a038a11dc5f104da0a2c84b423387b60a6a118c5752b9508966de8e3d2572386a01bc68104ee15d401b421d8522193204dc2770135084632b8a56841b15643ab870907d908066f08de5040e080435b4207800e37aa102ca472285080629283ff0ce20b720fec5f705d103b691c81fd17ea03b20feca57057e288a0ebc0b7067a01cc1f641cf8522288a0e3c3df2a2506e6244831a835b55240e341a7856a0af20d1c66f2a69029e0b180a68337100487241878fb6001a0a7c6af046504de18684728243103c09b411187c2194a079cf2100d903c61e38dfa81db0b0450c40eb8d3e1a8c39840db8bfa01bc1fc830881b306ac6d540d797e2377488c8cce80db266c03640cda03e586c9ad8787152d032647c85272af5030e52b8627152102be05780c30f0a1dcc54b40c3951e1dbc54940bf84d60fea05dc36b042502be52b8a590ed62972036c227055e197a00cc36b06ce197a00bc28b00150036134820a801700bc20693290faa0242003cde1000e01b416f8b6f00160064057806d05be02ec15a800d00de16bc00b80bf1a3631740c993571ede032205dc2df00da002c00c80af056a01bc2d783a7001a005c05d80bf9d4631aa05dc16b18ba00bca268d6d113a208c6e28cc10a4a035a006c2b500de16bc935860704fa35b49729277061e003405d81eb24a502be00382df0032002c03680af017e0ffc23282df00da377a05fc019001601bc06d40af80de16bc93586b90c0e09f46b692e524ee0c3c5b080af047a00349d680bb985a075c620406d803201bc00585af07f2106c8b9849b017601b42d680f0817700640058007018602fc12b8b69017e02ec5aa40c9a4a60e7c292856301e5030e00c800b000e02fc12b8da9046e00e205fc06f07f245cc20d85af0bfa09f495892e5205a1694a8940b78e1e0cfa057ce111a6a075c671406d883617f42cf95128017002c1f1401798f63a8c6d8400d98f64954699400b800e02fc00c83f9001616dc00b80b7001a01b200bc0070032002c03783f922e616dc02580d907963d249b5400b800e02fc00c800b015e02dc0068016817708e40cd4017961e2da46f28da9166a09442018687032609a400b40b780de0fe48b9841b0bfa02da057c00b017e006405d806f07f245cc25384a9083617f42cf95131eb602bc4f340bb8016003405f800700d902d67e9942b067d02be39280eb225101b65878b6907ba36a2005c00b003201bc1fc91730096036400383cb26d61434709400b8032001c036806f07f245cc25384a9083617f489b859f1eb60ab494289e7151a0cfc066800b043901b643380af0a920f2c531400b80de0fe48b980cd0bfa18a4392800a80bf37142948dba801b02fc036800d00be006403783f922e6106c00385fd016a02dc12b83cb04a21a345638ac5022237b4294876b1586141c56440b5883617f403783f922e612841c580b50e96196411385a5055e1aa41ad87250f4a1b044f3405f801a01b405f801900de0fe48b9841b0bfa02dc20d85fd001a01b405f801900de0fe48b98007056e279c2b984ab089e017c00280c280bf01bc1fc9173083617f402f80b7a26e167c06c82250535017e03783f922e6106c2fe8257056e279c2b9805f009e0a6c1d789f7046e091c11e8555039e03b4632405f8836017a057cfaf0a3e12e2006c007017e006403783f922e601b402580d904ae17f405d80af27120032057c06f07f245cc02580d9083617f415b80b713ce4a1403f857309561a8422682f1024202bc4fc89f1019204be6d4812da32e335a090c9c5139e08144df40d98836167c54683b90e123d3205dc0190052467403680bf00de0fe48b980070bfa02dc006c00d017603643198f532a49036612b825104ce0e3c06c85631dbd03664f387310d7e27fc4fa8a010f0a37b205dc01900de0fe48b9841b000e17f43a58a8d0b4a0c2439289e70d821e8c27e8bac816f012c03783f922e6106c2fe82b7016e0a3a057c2371b5101b600c80bf0bfa01bc1fc9173094e12a4252812d000e01b42b18f5b015e0364363863504ce02ea06cc0af003201bc1fc917300da02fc894855707f201bc8b984a5083617f4253829b018f0c0c23d8904815f02fc00c806f07f245cc25485fd094e01b47ad8563094a219c05786c70c6a099c06340af8032001c03783f922e612a4253806d1eb61444894406d803202fc036841b0bfa01bc1fc9173094a04b400389e7250a099c05780eb22521c9436483212a2e02ec2b88da9046e036408893d11921036606c910515be31c206ccc350252340a057c5fd0032279c0a5806f07f245cc25280bf0836001c433800b0e4a1b2419081210a9a095c057823d06f635c456840af9bde) (ReplayFast.packedGroup 6 0x6c10091631bc20acc6368689039e37aa02fc0851b8241bc0428c5f010a37840348ff50036100c3b0805f0cfa55a2042d06f01ae37840348ff519120a6c15c808481af378400d80690d123fd483780d704ee03c407192c7118a322a071c0e30e32187a078cc7719061a2429480be81af1a24805406980d237040348be720de378462f80012c4636b413980b8817f0ff4ab4406980d23784604906f0036322405f906f1912000470392c72146392205fc761017e390a042c3dd1c8501a66f0801b0d120a1a02dc15f0e3241fc74887cf07a2130a00dc01b22c601a4646801b1bc2035c03481351fea37140d28419008a0094037916301e2001c1fc94d5056602141338119077e3fccaf093d5261e11448e8805a81e33fd40788e38826b06940228f1d1fd20fe41df8dc5102a0b6a078c7331c961a04a7c8a9080d3006c8b1806918d9038e8cb8c9080d3035c01280f107f2021413380070036458c96f8de129aa3fd40718069056636a408cc46902320a2c51186750269046608c845d044a29c2071c0d701e20fe496f80071fea37846d484030002038c33a8e0881e303c400d916318d903c600d853d01ae00940a3841902de06240a380d71fea03c499c84691bc229c40d68639017219e46e041899bc2035c7fa80f103121a1c1cd418988d229c41558020828f378406b8ff501e236a420180e30d020a6a071c001085a21d44298e01220a337206bc01b0342035c606800722c632346e290a31c99035e06b8de10342001c00d9163002e01a45f38e9f1b8636fc33692a710ea214c62f80e326720e72071d265266221d43e58dbb2322347206bc01b1bc20684003916301c6035c5378c0b0cea4d9443a885325aa115c91b8ab481af458c9328a6f18164d9443a885301ae2f240c48c0281c7006c0d08de101c61064003814680d3106429e8068828f458c636853d080637ac33a829126ca066ca5d95f910ea099c2b181810f964a1431880770a2e1e4caeb40e39bc200045fc8de10342001c0a380e2834306846e081a11bc2006c5f3916318be06a41398dc28353005c8b18639035106860d08de8835302e4b118c5e834b000470541a19bc21a04143419588ba0a520b7c3bf2bc229d49ea874f06fe174c3d440f1804a573a034c3bf1fe64f5423b84750b3a168c7d882f30acd006e005800700d20fe4a6a8eb5004a3fd46f080f102de006c6d48e370cea55e200dc01b1b5105be02282b31c2630840ef821b00c5006e6f584010036122c9f0401b803634fa08cd4ff19ea329c2fb828d2b0103c66d4800b000e213c6f080691fea038c07880011c0103c600d8de481c70004704406980d22fca06bc7290a8605bcac3942124c101a66d48de10016001c03480e301e2213c06b800101e207f470540d78002035c08c40f1807e03c208cc03f1c0603c61df81a881af000400380f104c219d453483bf01ad03c6a7a83bf1c0209d407840e39b523784005800701c610041ff915b1cc1038e005800701c637840fe8e6b2b79038e0348de10016001c08c8dc501c636f499c839d10aa21dc6df8dbb1b86147ca834119800e06540718119034106564ad85471cd629ea08cc2610cea0464960828929da3ed4719411980020f0c15e8e0480d3002c6f08069023237142a18007051e0ffc16141199bc201a40d2800b000e046400583ff0b6600040038249191a3934148867504ea450c46394870fa21f2411a822f1052232474e82d123fa0d2c27384ed032a07aa124c3f50a861ca444e94a9029605bc03b87c91d3209248518c6c849333d464591491a8906966f0806900160694124428f8586100c1da4249990a390420181fc834b002c1ff8007034a07f4a508e4683fb150c1614069801601a40038dc3137a317a034c00b000e01a408c41a19c6244646774119990a428c71f40699bc2002c003811903fa046c0138001034219d4a768c831c02521c11680688343046c01380011916382471b8069228609243e483eb1a8a1cdca7481a1033a3c1208ccde10016001c08c41fd84c219d40fe90a31905098667a88491c6d04660d2867529da0462112c675034b322c1ee8e4481cf102c9f040e3807e009c08d94f5204e0f0c20e92c11c264c0c10d81a51e0a3ec4b0b93b901be038c0738e770771087e0c0873683d720f441b864f116216520c9c66f10dd04a63458d1c817336fc9638dc2802f00046d6400b9b520ad41e982b50172378409482250016087c157882303d6005c1479252802f2d3c59f87fb165d002e15a8e4b1bc2089409482b50172087c13086750a8605c400b800107fe0b645c18adf073a115c26c838d046e499c005819305123efc6ab42d99d462dd2130d44f1705087e15a80b9170607c4604401787fe098400b9417172d02e615a81b519120b6411281291bc20ad405c82dd258e0a3c10f42dd9bc20ad414d42db87ba39a216ccde1044a0ad409480b923f60ffca0b83ff051e10bc4398e9d1b3e062c14580928173392c16c80b90cea0a6c9638e4881733fd41ff829b077e4b1c6048e490172450c1cb829107aa1f443e493d511923a742c491fd09da193a05cc5431fea3024724827522860a443e887c910523a7416891fd22ca0dbc0c08d430e4e02e494142d987fe505c72142b5a5723782047c1eb011d0a1e143827714190abe1fb816b0502021a14ac5752a86))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c5aa400184ae000401c40c1831a01bc31c8025040e4f2c05c82671bce103c6d482910cde08e427882d8812b202c761406b99e6350c8ea8b8280d30174149400b9806002c10e4017a72e301a005c0bf00aa002c5d1806b0782103c21c8be700d210449eb95cd0b12005c60d86730fd501a65f382910c722fe40348ea880d7301c1578be6808708e4148866f04ee0302005cba3017e0fbc04a802700160f04a55824f286a01ac021811f0db9002e31c80c5001504162998ae2818b009c07493d7008a0ef49f39497087253ac73b40b9882203a49eb83bd27b610e40824095817e0fbc02a81c50c7202541e094ab049e01ac56a9039065e1b7204ac0bf00aa0fbc603809529562fe204ac2990bee103c01d858b06da30248e98c050316048404a82670fba2a144648455181901566f180551ad900563348014814f10441dd92fc80830174012824f286a01ac0218041052d026e06287d680ab02e431c809b05560fdc0b882070a824fbc97f82030eaa4d4c00480a724d6076c7f3805507be4154aff86c90c523df423586a7057e07dc15c81fa857f26842d88ee30bc1029e3aa8fe327de15040b88fe7014e0e040b883f7070e29840fb82b9abbe24d478f42ab8172026c10ec18d0439080e20883bb200100060008202851b000469c42738002387a134c0011c3509360008ce884770004711422380023872105c0011bf504de0008b7881c7000463f40d38002320204dc09b0782150421f40c980ca4f6c06940b99bc6081c0718d89017206346278d5d05562d1a05ccd8917ae208c7d080b9055e04da05cc8231f4202e49e58267019235e476a844118ad03264118fa10192356205cc8231f424be406480b881c7081c5f9820b01c508765d1863915fe2f9c84a806980d21f5a060c2cf0182209a107c41909320fb20a3d17128e609f40f782e5028e0b82105c4111fcd081e0008de083b7457c1ef8fe683974e84529827d298a1b1caf287308333000470c413797e6066409b81ad800236da0ccc3f525f209f493583c9010e063c9d08961087d063e0008d7e817302e46bc40c9819202e46c441379aba038e2a08ff5079210fa064c0b91b161104431826727962d1205ccff5079202e205fc001180102e680081710a8257941c0409b800230047fa8d7e800309cc0004037831a36ea000c2070001005e13494b280172fe460390d9181500066f4904d002e06340058425049a006c05c8d6d00024ed443a8f811d61000600b8199084a09340c6801b006e0bac05c8d6d20de0a34000809b236902e61758037002e06340058425049a006c0cc80c9044641bc05f8c6118ba12149638d7518d100de12680b90746005c0c6800b006e100c02880e30a4e062c217887510e621f47c0880b10a63a744358809266636a413b85752602083c105920b07a20afc221813703b5038e126819901724b1c0c6842500363634126818d0116109400d82d1049a06340e540b9802e06342018425000202e40718da91bba37b42ba818f117102e6212824d031a006c6b680370316005c00584030a4e10bc43e880917e60094071865703b2052c11d4037802e06340cc824d01724b1c01b40b9802e06340058001201636c201bce3f006e36f200bc18d084a06640da824d05d2005c34080b90a5606b40228419258e0efc1db85890c3a322c20082b8813715d404d41ad8002187463b40b985d2005c0c6842505d606640da824d0172011420c92c7077e0edc2c48c831c6e09b410e40b9800206b200bc2e9031a10941758199036a240400b8c5f083209341df8045076e16242d980b9274e21ec46482990c990ba60c68425049a006c6b641cb884a0bb20d6c81518f106660c682eb084a093400d82e903964ae46ae81ad0331072e21281b503961094126801b05e20f7462742f1884a0934176c01b1ab90ba617492b91b910ba633c92b905d2564a026c45d0099075e871812b042e075a175c18d05d60fdc17b824c85d7063421281b5174620545f342d1806e313a10ec66708020a4410e88cb119220ac3ef887b05a247f40e6931885d31094126801b1202357a16fd4371ab90b763cf82e485b700fc9de8421036e3c1c802839305610b666d682af1c090b0e1599578857b4be45fc42b9aaa24fa215ac65107d90abe11c826914d90aae120886c85371d2c46c865b07ce0a561d690c4851f167c20d90ad264e11ea146c52b0a4e323a143c09d000a12ea139c8210d6d098615d89fc840f10941034169893e05a4277424987f201bc210803d03661fa48e180a0846b47b40d7422f87ea0fb424d846b0d3e1b34892422582ce4fc41ec81c0840304344da41fd9f9601620f5c04b083a384c0d78103071218420ebc46915d5073e0038de8839719e42b5852b29dd06b6aa7944a8353060c8ca4003a4f2000a0d2c36102fd0686286819b90d20ee2005c4250cfa002a0c4c7cb24dd05fe19f870d03ad037606e873d296e23ea0b7cab102fd051e5798e8081b306ac9de80111596108425287e922da3f4c35280d8828b043466e4135894a186208cc27d07f24774043802902f10136054848b02a2013483d8d5503963c9a078c12b13c5038e3b0800a81af4ba490540ab884200fc03883f923c248047ee8eb501560ac480290270442034a042c4a5028901a640d8ec71815017e3688bef01b9006e6d4805f000e) (ReplayFast.packedGroup 6 0x33c205ad2c70aea033c079878d033a02d4a48921d1c65075e1f7821c833b0fbca5540f3826e09cc96380cf04461e3490e81ac819f033c0798b6282c70c641dd8439063d03ce079811d83da3e82079d2c7077a3a941f781d6819f04dc963827304462bdc0c681ad0472033a02dc67f00b502d66618dbf1aba4ce40ac856b074101ee14b8a3316fe2e1c29c950d1a9e2e02036d4552131006635186ff2c25002600384151fce3facae293ef00de0fc42fe8573020e3d4c05a82eb018a57a40b194d504fa0024036814100f6006408e40c7800e0fc42fe841500de0fb4ae28feb03523f9c04d809527de002c317827d2296155c2e6858321de095415b86a101e6097c0f680c72bd2058c12b8009028200640f3819d202d01b6233806c847f448479a816a81bf058406f4227a95a001a0f9c00707e217f40f980c50c5e0b5c233816a83e7025415583c9000e151411390ef1e4104767c1816a822b001c2a28541082a0fc42fe8ea505560f2408a81f3023a18bc1518adb047e037a151cf4728123e442b9411d800e0fc475282ab0792151411390ef228d045600385fd082a045408e82a30cba0b8c2d392f2844f001c2a085fd082a05ac1138659054e3f942d2947b0abe037a155c0070a8a150446d82aa824f001c20a83f10bfa17442eb8003184e2bd4317407ba55e01ec18082f9024e07ca155c007082a17f416880eb2c26334c95741ed804a4dfc15581ed271d0cb6ad7834307d90c8e03783f70ab90a6620488370bd25042149cfff0a760e1c14982988643151417083db2c590a4e149953a863f0a3c18dc6a1215d0c661dd83cd0b3e45d475e85de845753f411542778776090cb1695e507b6172a067c277019e3a3485340fb882a167c1dd83b30cb24c9c88140e9804e0ef407482ab01f6223206dc3f300de10542fe83ed20e251cc13e82ff018a002c2bd85790bb6173406d82e50f3e06a217fc3f300de10542fe83ed20e251cc13e91dd07920314005800505fe0ee432c8c270f2228da119c3f3077a3a92027c4150b3e1b14b16804f04650c4e38c86770c2d0a4e1ed8292859f0e7c13382ce861f01cc24f83ec861b0afc3e44309800e10541f885fd00de0fb412e82b70a96584c3c889e6860f526c00342e9800e10541f885fd0a0214241f68f6302d5074600384150bfa09520e4c007082a17f4a6b903f29360b4404d872309a6133c0e881c905d2031216cc3f10e5214fc26e82d924bd0bfe36385570b050bc62fe800707e2105403782f107d90bde13e94c885e717f400383f1082a01bc1f6937f05e3132404d42ed800e0fc446e42eb8c2a0fb20e8cf0d03a24aba174cf2105ae05aa170c3bb0b950b46003841507e217f412a862e845f0b44786405582ea022c0dd85fd000e10541f892c701d20ef49eb8a792ba616940c3838f0cae01541f684cf045e449424d8e2d229639d495e8a9b15ce2efc65988791a0d01564a48055129d0b6626e84db266e113423542d18eb606a417f8f36859f158c06242bf881a3a74435809309f20a2439c816a85730aec4f0853f1f8a0d3a155c3bd21990a661f783d90e9614e486289bb2036040c84542938a720a4c21f416987de10540b442978516062c2068093052b51dc3eb4243882a090a149c4150e9614e446e865907b20a52121c3bb0b3e58b48568243087d09964f289d905962772046d44307b614e43a588d9011a10da107c3ef0a66083a127c533069103c687180f0849710541de80e929564f9c21f84770a060f6c12582a30cbd090e1ed9600847b22f47778ab6845710543a5853911ba26ec21f83d907b6089c86283bd0cb2040c3314135883e04d210ec4130a664b9a107c3c1263903261e0824f072a4662022d37f005201bca968411077a0114064420382f24dfa0e0c4ad02ba2ec205bc16710460fe49bf80b7082604d205bc0b302ce00a40e0805f26ce52c405b41fb878257320a1c4570ec502de0b380b3028602dca9941f78aea19920f5d5b31bd9072e91887d72495051e97c814714a64ec487781ca83b701c40f540d98b1a0362055d2f9015507060b381c0811f103404741c7848606620d4c3e7038d068e20381a28007000c546417185f6548a005c00b256105b6005917282d73eb400341218d26001a062cd61000d03060058432814b002c2db409bac0e001a04acea7000d01565dd80730aa22f04037814d179a01c40c58b9c8087117486140419eb65302005c3f1000d000e20a80068003015400580010082010c103806900061f841038069000617dc193809516de062c759841107762dfc5c185332559000e0b5840f16aa00bc14c800280870104103804301361f845b1409ba4ee099c02e81a91a3902460c1809b23f9010e66886b716c6043405240418002071431c82072a5a0f049bf93c5008210e40a583790376024414880428123208c6618dbd1b5a05b468e4003812a02440c080030fad02560b59195012a099c19993f3001249a205cc35b0455029601782372269025620785f70532099404940438566276a000c18d0002321c0218c5f162219bc16a4043990e0094037863901c64f2c05c826718be31dc2b8858b047219bc2e38095116500060c680c100022e043f08dbe800300041578043081e0fdc0378b55156608f49d692671b5a36f40c18533041e029468e40438072010c3f08b828073)) (q (ReplayFast.packedGroup 6 0x7400383f1082a17f4187837903760144091818d00aa0bc416c838f1ada043432b8a9e80ab33645eb4043800e10542fe81628013007400383f100aa3ffc021801d00aa02940048ca7164e001c65b918929363372004c01d014a001c0048b27176e01b410140558086007400383f1082a17f402a8009164e52aca9488ed19ba0744062826714cd01a6533941104ce214489e80c48013007400383f10bfa022c5938bb72a5223b4004868d018d0156021801d00d2015465b8cef19da148c0c58485061a49ba02ac0690086007400383f1082a17f4187812f196e329c8c48054825f2cac5908879163d01a6021801d000e10545938bb725f2535c0974043803a001c1f880431ffe010c00e806902863b3400e800707e210542fe94ab2a5223b40e880c504ce3d945338e00828757ec00340698086007400383f1082a17f40458fe700d202d603780091fd60fb40638095035217440c34069800e0fc42fe8aff180a085c60194ab2a5223b46068f4303a24402021c01d000e01a405280b50aa2033c021834c82671474a4e4043814a3e8c3e487cd0f9e3a643f38eef02662df40218b36826704cc88c800729363802099cfa30f92001c20a85fd2821033e03a8f6902ea050a05ac01d00d20294003806d014e080c5a38b7d166e060c3fa40a7814a300c1768bc9181a09145eb406d803a01ae3aa800680d3007400383f1082a029c05a806900da01ac7c48d871b0a35e424294cd14f101ae003841500da01d41f885fd1f4605643e487cf1dde01ac7188e0308ba524453c85630a3a04ca035c86b1d3a001c1f884150bfa01ac02d8a791c0101a600383f10bfa2d1c5bf8b7d0316148c0ad8485057e01a2036c0cf039230140368bd68393535c08e8e05232e36b2036cc0317f20ef403640cfa9360af205ac0a7003a001c1f884150bfa0c3c05a80cf168e2dfc43c8b36819f00740038055293635e202ac0750116007400383f1082a17f418781bb0392015470188791a5d02d65b1808b003a001c1f884150bfa0c3c0dd82f317ae2fe40e48054814f007405380b5019e44646c240cf80761c0488c8e30816b00ec05a8b4716fe033c5be40b5800e105405a8bd725f2535c2228d5c816b00ec00383f1082a17f4054806f26fe0fb404d814b0c8502a66028217102e300a053c03b0812001c1f884150bfa022c1878379014e15448c340a78116001c1f884150bfa0c3c1bc8eeb0fae1fdc053806f05e60fb45a38b37090602a2053cc0517ae1c2c5e4406b9d3a147400383f1082a17f40c5922b057e0a24241816b07da01cc7ab894480d31174428889120f60c54262401d816a33cc053821d041e02d400e802f011601a429d8e4300d6302488c93eb1c6a370424c83ef048257642f1406b841e0874ae28069816a00740179043041e02d400e80511812362c03591e91c6a01a42c240a7816a33cc107821d016a029c29d95c51812446471a83ef0da6543470340a7816a007401780a720863022053c21d041e02d400e8d8b254a029c2998e0723ce38d210ec0b519e6087410780b5003a08ac1188c091c7a022c74b8e431a8644649f58e351b820fbc2a0928308ae3e2a118c22b1c7a0fcc4768e4b2bf638d498a94f71e85087605a8cf3041e02d400e8231043a09543c68dc104be446471a425f882a40041dd85b91c0d09560178d8b0e0238f2118c41507e608acafd962d1c7a38d4703848501e508ae6c584051c79087605a8c08841f02d413941fbabf6300a0f3c7e51a3905568f48d7881af122c0aa871901ad058ea08836282bf35746ad8d88829b03ec6bc80f3853218f205ac01d2b3a1ada056c3ef2c5a2fe2054c0a9029a060c056401d96c602d400e8d8280b710340c58523090a0cd4915401d81e602d400e878d02c607ec3c681e70f1a057c369820f20ce09e43e688551de60b7c526822b1c66391c22e805a841f44646dd415f8f1a08742dc8dbb267236f40af820e843b16e4afd8d5c841f52442f78485053d058e00e80b50f1a058c0fdce07286e36b20b1c0b501e61e340b181e78b7237020b1c15922f6058c0f385b91b7d079e0ac820f03ce117427941e78b7236ea0b1c03b0e0216e46de40f3816a007407981ad0b72082a079c78d016b007405a818d02c603cc6798d291986353c67840f3816a00740c680f303ce38d46e086b51c0d079e05a801d02c634a40c68da9243a379a0b1cbb7031a03cc2348c0317f22f9c604821702c606766a78c0682c70f040b18bd72bca303433f8a7082c700ec40b8c05078258fc5198c0c81e706340798163176e3fd465b416381e6022c0e28163278a329c6618755280e06ec0ce4163976e03ce07981631a523fd46c48d8b243a35720b1cc0917ce0fbca94816281e7022c0e280f31a524f143aa81bb06f2067468e8dbd1b7e1c2c3fc88551de637020cec1c507de0ae428e953a81e730245fc8be701e6083c0b1d21d180d03ce01d8415180a4634145826d243a1f74603882903f6528c60640b5803a063405a40cf88ba205a05ac273035a28fc105401d816a2e0c06780b5003a2c9c5148b7c803b02d45c180cf016a03cc2ba878d16aa058c00e8b80816b033c3c680b5258e2bdc6e0801d1c8502d606780f30f1a4b1c05a949503ce330c0ce8cf083cf15d413d916f1c6636ec0cec67b046102d69638575019e1e3405a8cc3003a) (q (ReplayFast.packedGroup 6 0x20440048019039e00bc00d8dc1258e054c7214043805e003c00b81cf00320fbc29984992a1a010caec87c30136013e0458b831c864fac99482411b81010e0e781d7003100be0078017039e0064021804f00aa17f402d8b471b0e361401782831a2e01cc0b680fb272e362202dc017001e010c02780550032022c02d806906f240cc85e8077081a1f2474e9335051244dc0364069803217f400b81cf00e605b407d806900db4e5c71d4069a8d23a74020405b8032106c5bf805b16f901566c58b831c7a03e471a404f801e010c00b81cf0032002404583ef02d206ec1bc804f0bfa01546b680c90f923a74034809501361ec448484c9066d01a669f9469166d01561dd95d305c1013e6c58e3d10f2350a021c019002e073c007949b0032073c1de841b1b1638f48ff8ea507de38d2007c00f002e010c5b193971bcd010e0e7801904662fca007c017039e0064121800e80734e8c001400f8032073c1dd90ad08de1b140078005258e0024147844b089e3c3c0b68c091b162e0c71e81730f4e38d200bd04d002d006e013824a802f006400480170072006c9f788db15fe356c13b8c068037006400b80390576006c09b8d5b044600bc00480bf008614dc0cc804f0476434478e404f8516433a021ca2d04d100e600b803900aa01a41f982bb001201b40278823011a010c0af8b46808709b414585f10306010c00c807b16f9023659b8d5b1a81013e04580190576013a036c0090116089406d800880d3015401c801700320e8c5eb8aff1ab6301c05683bb0486300c8568a4f1809015601c80190466005c00c92c7033900e600b80bf031e00e409b8d5b00da088c0048823033200642f8828b04da28cc11d90d127e20154146403980324b1c6a78222802f00640048017040e4fbc5f381fb04ee301c779856b10b2214445f85f10c1241e41898c050526303200bc2070126005c5f38d5d00d202346dd8d1d16aa00bc1f98019025236f405480391b7d02a60c1859f07764e8ca21865b1b8a0a2455b91d7266902365aa802f0012093c0948dbc80d3081c049801717ce0024014816902ce36ec513826702ce02cc0148b551aba17c40348dbd094a49d48d980dd0666115c913920a802f0064004805d17ae2bfc01785f1002e2f240c19225180a1d546018243180e3bcc2b5885910a222fc74e8313266a303414485390536023200bc00900ba05a46018bd715fe00642f88069180a090c00b40938032024c1198be68127006420d83bd0012009c12580e91d4a0a9c21f80c707b6197c3a6854a80d3103439a90848033037c04980a9016a03c400c80691c0e34bc5b7802f295a57ec70182831c01006607880df012602a405a84150012046c0348e071a5e0fc47f388ed2a523ffc7008e0302ae0062034c0f101be16e403480df0f1a3702049c009015203cc072812f1b5a4994701840d22860a2c13587c9104a3a745b7821f012504be07285b901e6039407880691b8103ce3c680e5801202d405493ef01e230242fe841517f203942fe841500e60fc41f684a924ca51cc47691471e6a0b1a078d04d01bf002405480b527de2fca054cddb015216e435b40c9a6da349a054cd6d01922fcc004882301be02a435b80b51bb60fcc0378415081237a42fe83ed0906378c69381831dda054424382f50fb2218427181eb0dc637b206fc0a9019202d400480a501b63022054c009016a2fcc02e80a91af228fc6ae40a9801202d40648bf301b6208c0548009016a208c51f8e011466141470540a9816a002402e8dad038e3474204803b0151036e1f9813481932fcc06486b701b6002404582251bb602d420a8de90bfa033ca878b62819f34a4184809a819303240678e031af20a5c6d640cf8192033c06d8009147e00ec2048d5d1b7a071c8c685f10fbe421206dc8230011033e6028bf900762f5c0648be7052a4632064c0b5001201745f940c7801201743048bd7180a031ca348aff0192062c0458169037603c2063c00900ba10343eb80c71ad2300a063c7d70012017420681692b722f2205ac20b007610240038273031a3c5c0d640a98be2072a036c18f052e09a200cc007082a0fc42fe80771ed245e43e487cf08ae158c777862f0e2600640368f4701bd01a600384150bfa01a202dc05b0b1d029e12081c280b721ac74e90790bd2016a047c15d206101b61f58ff11a6d01560c180439dae4cd2004c00919a101063e48851003b0b3c03c4009803a0154004802f0082089c0528551000e033c88c91a31b09010600e8055000e52b400e800900aa02940178051000e0fc420a85fd00da029c037838b07da20b40208483011e010c05480fb016a3e248748d88816b47548f58d3c815305547004043800e105402180f315ad023e6ae933903cd01062fe800705fe09f4020406d814a17f41918bc923aa2f5a02accd1001201540369119032d01b60048055005e007400383f1082a17f4187855100ee1f2474e8e992bf6022c1bc808f1fda34fa02ac01d000e105404580551fce11a4036800707e210542fe80b480db001c20a8c051806085c24280f317f2001c1f884150bfa51cc47682770a3a29c4606868d097a1ddc5394055801200bc00e800707e210542fe805500da01bc1f684830152031c7c48d851aba3e2c0a68d88818f10148f58e308153014406d800680db02a45eb40558116) (ReplayFast.packedGroup 6 0x279c083829d0f3e3facb09844500a6384c0ed825704a232f4014807f15f601cc0a88ca4802b1a9c000809f03fe0fe420b843b00de0fb4229844d094e20b4a528015020e06a400fd3210c5d0056000841729ae0fe421d81270b6636a43b08feb01023c6c0418087000a3a2c0d782fd003e094c57d80151ad9020600083f9082e006c28e806f07da120c0a58179017a00a4747802304ce011c5b1823701020b9c0df80e10a322802040c2091dbe203c2b18eef04b100be1fc8001082e01bc1f68069105a1a84253806d0876006c229844f089a00bc04083c90116001402492ff01223fac0bc807b05f24d9c17780e08123041c6f687571ee618bc2eb8ae681171a8420b93031d160274098875f23da0bec0d78f7103d2041c6f686e715cd0206025819a80f704c402381bd0ded01b61fc806f0002105c1f6806105ee51cc040811927724a6a034cde307f201bc000841707da01b4017848300f6529400d851d010236a47ad89e70e26022c3b085051fd61e6c0f584ab27e201a42058091036204f404180051d1604c480296528123105c04e80a1109a0044016954705620504b0f814b0bc216249fc885f0752376a045c001082e006ca52802f0116152c39880eb0a021afc05089f31cf20ac4b0f85e08103000400d841727420fe413e94c10c6a176c16e8f5280f70fe40378001082e0fb4036802f0102024413e91dd274205c403d80050c660dd40ee8e12812300046d484170212012c0d08e12811b35ac5b089b1199d00be00084171f8e4dfc97c803f1fba00bc055813d0469022e00083f910ce3ffc255408187460f241fc806f0002105cafb83ec80d3336c5b680691aed01ee000841707924e82036c001012a026c09083f900de105c1f6806d0956138cae288dd05d2141c0f5838f013a196468c85d1015d01b600081211b520fe425a847910ce4fc46f2812300da18bc7ad825704a21114096807393620d02036c12312c612d404f80950136048420b806d0792152c39287912b461aa2036d62d1c26095c2a584950f361e7c198406982b61174a9b88950f8a1f9c010405385e608cc0674021846e0434029802080b702e4461405580e218fa000c00118d9013e00080e2808b0574021c27522ad00ee22c845b0f7d00e60d98fd4801300246dd800101a100ce0198660805f417401f937f004a077c4a3806280133acc5be8009007200bc1578e54805f081c01d802f141a0aec31c83f1138e00cc13f403b80020abc648403996fa00bc01c82bb0c720b0a01cc20716fa53641e08101004a0814609403387f23ad401f8025082e41749e689472606078c8f68063056202ac0d793f115a900be0178e350cde081ca6c8e32805f0004641401b882e4082004c00104ce2df400480d3279609ac5d24009801209ac133801b2796288200dc2bb03690026133808104c100060198009005e022c000801a806700246f14021821a032a004c01b0d6e0084048800880431adc045863905760acc2fb82910012103c0e28039040e12b43f0803300422cdc15793e1064e02dc5c0848516de11a45938b7f077611749c58add0ce62e1a010c08b05760acc103803907e612b401d93f108d2047450d845d004100ee00481c50072081c2568203064e011469740338576098c7598b82803b128c38383ec802b056c6684009802a006c0048de9040e52942fb801c80430c9c66e401d8d6e0c9c6ed40098012379a00ac01b1d661ada004c01d002a00ec20480091bd600cc83a4015803a35b46ed8039040e4fbc0f6818d002a356c35b401580122e145aa8015164d007600e85b30072081c256808b004200246c68147232e370a010c01d0012392200ec039040e008401d80431b164fbc00e8cf28087013c76a8042809f00ec01c8207003a32dc76a80548043008431c8039040e013c3f0805b1af22d1c022811c80b71f8401c820716c607b46ed4055a7de01746ae404f9ada010e31c85b30072081c256808b028e36a2010c5b30072081c2568e071b1610449f7846900423fac0958af70e66392ca7b8aec808319cc16a401588ba005201cc02f17e500ce259885e805f26f400d401d81de41d200dc0091bd50066210948c802f101c9f0400f86e21c72004c00f0012089c00d40098032005c0e78009001e236c00d802f0072013c02a80430066016c0208e9d003a36f49ab8d1c80b72dfc59b937d16f900ce5c08e3b1a8200cc7194043809e002400c8017039e003c00d80390836022c021814b14d5015602a939700b5007612093290f861f2c429801c80b7015400480190836005c0e7800f003600e40b08043009e236c8ad8b5480ab002400c841b002e073c007801b00720584021804f11b636fc0f88b808087010ca39404f8012003c00b81cf27de006400d8039180e236c9cb8afe808707cc08a40398642210a017c0190836005c0e78fe7001d006e00c8017039e002400788db27de022c6048b8304ee390c9f580a71b81003e00b81cf0032003c03a802f0086006c02785fd07e20294176903300721a3402d8b4700aa362202dc5fd07e21a34052903300ea063404d82e922f205ec3d889d513a616fc6a04055a2f2447c2b1822d02f6170a01cc3f10b3e00e2027c00f0036010c0178017039e00646c58e3524de1f343e28243009d006e00d83070031006e00780171b16010c71a926f0fa2)))) (q (q (ReplayFast.packedGroup 6 0x116442f8e99210600d44ea85d113a2154c10a8338806b1aec01a86db1106237c1d59505099900161f9800511ba005402c8007009a345c65b8d8b1b1e3e2406b404d80020fcc00288dd002a016421080070116018402e804c80c301840ca8cf6811733cc0658d4280c3022c06440058002005402c83f3000a01842828b63011e47ac67b8cf519e615d4557408f800210840038d17019632da002c00702f2000421092ff26fe00145b193bd1e0e4c0c0988181200a0bec2828015000e031c1c8808f009a0dc47bf405980b2025c5b180091a5238da04bc097000e36146768e01145e38d204bc00107e60eeca07405980020fcc003805900262d8c0918d8519da38d40958575040101660008e3300b22d8c03093cd051238d47f78dba80b3001c04b8d7b19be383c0868ef310b61f1c02c409780020fcc00380cf012e03442b5834681a30c746ca40cf806a38d48968dba819704cc21e40c98e32345c653852d02b615d477b40c79c7233dc7258fc31a8d023e6c28d8b1b1e36347c4808f03ed02fe0038177008e012c00c408f91762154905404d800236ec66193391b8203540ad84f3009a2f9c0398d1c811b01cc00040858002129404a81b308423a0c28d808d0a720d94224408395422aa40e68aa680330064000404b811e000402582ad094a06cc04180ff02920cfc3528acb08f9020e00084a503661084192404b800206cc21080a0808f081c00080c7017a10840398047017e02149d08284808f000421081b301420aa425280bd00220524023804b1a3258fc1b293b7000202f421081b3002212940a48083067d031e00087e9113e04fc0008df9036612940a4842101263f4c26889ba817f000421080bd0092011c04183050096021464b8e7305ca0ca481c40bda9f60002042c00100c2108425281b3000e00440258149078a021421a8092811f1634000407d800e023c03e87cd10aa3ba46c540b9800e474c83440b7800e361202ec001000e41b402e800502f24bfa05ac0010242001c33082e920b901c60388000815b0ef45b140ab80d210f2054cae711a6084a053c51d00d24ab2052d3030a623a2a04fc417013e067c0b082872b81027e20b83110ee2067ca404097812e105c0b882a9087a0284a2d85090ab5025e2098fda810b06cc7068fd301090256038841707d9024e0bf81b106c20282048c3f11fb5004e1de940e800f00041038acb0a764e240098007035610847ff83d91376144c845802e8027081c0d5853d08424e2456594e700260ec41b48fd0802714f40d58acb109a10849c994e724c6001400880710b823f94197809124c6004c0088071000a03d45659389000e458c23e86a703223dc4af283c906361782048c53d0356108428983d9138e081a003c00701220f647ff40918122498c0238049000a00448b181ab0842024c04a853b2592144c00d80d9012e23cc0be950a812f07d40fc95c72051025606090630369024e0609063136614ec0da4091a0c601c42d787550369001e83180070369023620b807107ce044400e851a811709b42f8823d2151021e18180470261020e0db952081030fc441690e680ff422413380791ece1f341f38cea80e70fcc20b81b30fd20694050402f8eb206dc017406f882e1d72036c41725f901a61038053882e0002027c4210826013a020c051024500f62de85c515c900a68f68097035e04c409c82210045005e1b48212802b00041fc806f002a180410384170ae6279c00a860107f201bc0008017040e105c1f68709095215cc01990ef2742006c31a85d70b9a09f432c803d0052152c02487a517da01ea01ec001002a081c87784172742175c00d860107f201bc1f687090ae63dc46f68ae703de07a484e4033884200f200bc0150d461a74352800100de16a420b8206802b081c00a8001082e3ea481f801704fa018409082f724d651cc9d0817123ba474c26980050c6202740d78375154a040c73882e50bb658ca00bc001002a3ea44118017004a00fc1798ff505b600a200bc0150002079400a80010eaa37946d48417207e37b47d483f900de0e3c00b94a52742006c00f802900d2012403d961f006601040c28265012e03b2020c237168900ce91c80972be2099200fc5fd0182027c0d484cf003d005e00a8001082e40fc1c787551b5237b41fc806f04ae094400b85fd0182026c0d49239099e19543468ae6802f000400a8417207e1d547d48823002d00a620b82351d15005e12882571b520e3c091801719ca02340148657157d005e20b8d19046a48e200ac015040e005c02080530066014c12882571bce138c6d48001003627fc34281ea80a7000412494ad0231010600b80151bca378c35b84850bfa465c0738df6806717f40198000805335dc0c98d72802f000400a85fd002e09246f280530d6d005e1038001002a0f8400d94a529ae17f401484e32b8a14140f581191b5201a400b8df300822d9200bc48b1b520e3c0368d77002e35aa036cda90cae295c3398dea80d336a41c78d2d1a2e19cc1084029840e00542fe8de5005201746d480539bc612140738dea805f0da405040298002006c017817903de00a2017c00107c2006c2fe83f905ee020c0028e8b013a47b40d781e9005333441528de2802b081c00083f900de105c1f680690d421a9c41684a71bca01b46f18da9003600bc00a8583018a) (ReplayFast.packedGroup 6 0x635b80cd0232000406c8bf30096000c71c8e0b1a8e52940ab90ed1bcd000e06c8bf3038a000c018d15b0031000e01880ad0005012e06c8bf304d6012c018811b00cd012e0e28c750031000e0298119000e0fc400b803f01be009c06e8031023603e404e806308da022c09a812100b6000a004c0091c6d00c601380dd00c900665f986b7040a379ca52804b0d6e00645f983f10232014c00b82051bce52940758143006205ac00182890baa173406286b700e608dc50240738d6e099c03c87cd0f8a1f4441480731d920b343b98e0a80e708dc35b4031952629dc025812700062a3c2ea85cd13fe03149468a8304ce08fc03c8a430f9a0d4c0a787c5006258aa025d11d1c1100665f98019000e02e46c2401981021adc135804b003201f41f880e48097020404d804b00e5020600386b722861f3c777826b0a3a02dc07e804b1a2e01f4a9583f1006617f4389808101ed03f600385390d6e450c05b8d8f0a3a1f3c77787d1117e09ac0298d8d0ce6565c6c583f1003a006468b952b1b1e1adc8a187d110522a4c3b482d2816f14cc05b4073800e1adc13580b900e5039600386b701ca03dc1dd911d1af103de00380b920664ff46f340c78116031a066c0a11bd1023e01f811f011d02d61358bf281630bf407e80f7026e018a02dc0530ec251d4328809f019a2b9c08886a7086a152c05a813e806b14cc00380b10e52016c01a40d585f60be406a40df80a600fc06f4067a32e379a030c03f004e027406f8067135e0192028c0ad00c100ae028802a818f0144063407780a201da032c06516c5019e0338b6280c7018c5b14117822e2d8a08fc11f16c5046e1e08b6281bb046c5b14025804a2d8a013c02716c500fe01f8b62803f007c04d40cb87be08ba054c761015101fe1fa807e8163046405840b380a6032a04fc0dd2c250236059809e803b0074099404f809e0232049c093028104ee3c7872c820b0fbc082411d80a640fa075c0532741019601f806480cf00fc0334063807e018a000c001040d03a60748b6281b34fbc10340a1aab209c42ba8edf0be2426c16086b6805f047409d815901b1007600e802e811b13fc28480eb01410016046800481c70eec071414987ce0fc4029845f087a0444317414780a6030409840b18a7e4e1439487ae813f0044058812c80f7004c67740018002063404f406f80de0002038c18d00f60002014c18d000201c4014409381260002017c02f0001016e0c6805a826306340988000812b0254000406d80da0002040c0710101015602a8000806701c40198000803f0004038801e807300e4000401d80e200720a2c6610001006e00d80008287091c000414180e20cb209fc07105d504ee0c681c08273118c000413780e2063410c4135831a45a2099c071041904be0c6830a825b06bc000412b834e0002094c18d0cad048e706800082430634802411d831a2ec208ccf71000104560388612822301c4267410f831a1de2085ced1000104263b8800081830304000410783ca0002081c18d1b890406741800081ff063499c40fba426000207cd303000103d69de800081e72b2c00040f18de60002077d023000103ae038858081d3536400040e790ce0002072d2f70001038e9e1800081c301c42b940df9e0e0002051c0a300010126024800081bb108c00040db831a370206cc18d1989035e0c68cc281ab063415840d3831a3472068c18d071d033e0c6827e8193063414040c7831a096a01fc03f0001008e038802281430284000409d813a000205fce8b000102ee0d98000816b067c00040a5831a2f5c6c682051ab9025e6a38d8f1c7208a46064091831a2f9a047c00100e2105c052408780020634043408b8002012410d8e8a802f01c400080bb002e0282044c1451af101de0c6825680bb0004301805c80e701f46c24061800201c420e936b24264b04709850d056901364e6804d1359017612e809480b301c43af8707011101360e989c8808f34640004035950e1eaa009c001049a004c5db80730eaa0012009c001000e32dc126842100ea004c678803508724e84b1f8ced017e33cc67b815d0a5a227c38c8ca709164382009c001000e01d412684210026330c023904d19e6474c048812119ee09bc3358cf4802700040038cb7049a01345b19317194e4db43e888bf0026472467940138002001c65b824d009a2d8c98b8ca726da1f4446483f1016a004c67a81a319b901360008071000e01d4126842104820134679809119ee1a1402c8cdd279233d402585af02f6502c4e940598002001c709858d0302329ca058f6922f215942b784931f7901360008279202a19ec77e954119b900d6000824d009a012456583c116c6001c09183bb19ba32dc01a85dd0ba2175c3aa8ced00ba18e402580050fe22edc05f89ad00ee273c7b489bf13a2043c08587cf0d76116410a93bb1f3a3bbc45881b9107a33dc1a29018806b09341e08b63000e048c1dd8cdd0b6632dc271805900ba012c00287f1176e02fc4d689d500ee45e47b4810f02161f243e6885d0f8a00d4764405d99da09340038cf5080e006465380050fe2122c5db826f00ee04ec3e44019808e006202cc755049901363aa800129f6329c9de818107822d8c0038123077633742d98cb709c633b4002848b02a22edc05f80771f7a26b48bc8f6903121f2418b810b0d76)) (q (ReplayFast.packedGroup 6 0x3435b91430f9a003c3e88829059a0a243e788070f8a00440c080a3005a015a008c00500d200346bc815d03b2075428e85230112380c0b280391a5d003e10380050d6e450c3e88829059a0a243e7880700ea03bc0c0923f1bce0eec07180a72aea0292004d11d0d6d0016103800300a6004401f809d000a009c06f800f003e07140048015290a02340118221028e407402f8117011d002600880051bd21adc004826d0192283433d8de68023007c008801700ee0334001808b045a014c00a80eb17e6176c0628131005a015c3e187cb0c9100460098011002f032400a80ce80271adc16282c913fd00464f686b6801f04a400f400980a60072002c00300220014007801f038a0dbc23480410012138c29c8013004a2fcc0ac801701062a7405d8176802f000c004801308ba378a004c01117e6005c0088005003e006c35b8021223a00ac0048cdc8043008435b401b802e004400f8005000633b491e8e01005600261dd800901e1005e6f38011003e001400b833b03f9005e91f8005803e071401f80050036005c066401b8006006c6f1845d19a1006e5f9932b000611a400f801b005200bc7b4809080530b24538401b8006007c0e280ff059205ba002c003007e003c00f81c506de001429c80f3017a05dc3f8804d08d204944e5832b15f603fa007c01b0002007c0078e4100ea00a401f80f5017a060403d80030002071404b4029803e003c014807b0002040c010d26f0f9a1f9c3e2815d08ba0082014c003000238e2007c0030002007c00780291cba00046da810280530004081948b24de34443e887c904f256dc45f8d1300523be4a2e8d0d01c6339a014c0010be23442007c0010206007c3048029291649bc291848511321f243e7938d08b63bbc38980330062344c37885f3007623c4007403380020fc4081928d0ac60112014c0010006040c00f8d011f461f44408826b005203a47618e5880630004a9b94451a2500a60008003020634040869470803f00346b6401b80222fca00cd15b1bcd005e074800680230054066400b84d61ada000c00b000202d435b400b80020054a5c40018006081c0008003040e014c3b0801900160fcc00b80110036038439886bf015d006e10380170ec20fcc00886b715ce01b4061846d003e0b2c3bf8a02802f000c10383f300a61d842a580170052006a005c0cf001500a600181450e65007e103876114b61d943be8a5d14a2004421a8a4a803b046c030401b8036297452d876714a1006e00d8a990f022a0200dc7690eea29fa00cc76101a1002e00c800b1425006610380530ec20064008801680332834001820707e2006450387850efe283c09d8a1080330034103810f141e28243c1843514150046029801d009e02aa006c0030002081a005ca0d0eca1dac3b98a11141e50c450340098b3a03ea001c0cd040e000c0e2800d07ea0054005853300aa01ac01984392356041400d8113001205d402380850272048c01a94f280170fd405580310006002c09481c501a20064029800d07ea182425686eb0052042c0238017017e03e400880ad003e51d401e812113e900f652b803d1bcd00460638a5914ae297452d89f50d5a00448db40318006071400c83f505fa0bec0858053008e04b424f814680170054029800d07ea14fc01887a305420164067800a80630fd40068019002a04bc06786c101310096086807a8033002400a800d07ea042c2eb812e8007081c00c8002803714cc8d5810502262a1c08081748033081c00d80190a7e04ac004800d004a0354373857b002a04ba012c20700361adc00c853f0012041c06883f502161774076401b8036081c08380190a7e0344271800d07ea0092014c05301522b9c1b5836900de1d4c07785fd0182032c946402580a6042c00b804715ce02fc0c380d50dd5006e00c82070a7e041c6c74019801a081c00d807f17e50036103800d004a131c06084d30e561ca41fa820700a6041c04a81150c4a006476282fb05f205fc0f08070804b14cc10340198032041c103401987ea00641fa80090e52031487986330e56153c269810b0126021c02381e102590066055820680130024075820680231bbc4504009840e04741dd805300120fd400685330286006439584c70996044408a86250bc2022c0a38011253100660958533020e03440378ae8801b0fd405540098012081c1dd812b1cf216c402480be801317fc10383f502920252001c7550006361a003c053017e027401292ff005202c4060813d0259000e0838001819a012c35b91cd00020284003805300061d84006803f013a04240c0801907e203a400b80511bce15c402180090062035c6aa80d280870fc42fe805d013d00c6001800d000e0284000803f0212014c04e8181003203a46f38571002a2fcc47b8042803338f471a8cf31a8614843fe400d8002000c05081c50d6e003471a8031002a0062018c2370b6615c4342807715a500360e286b7001a33cc00a803117e50036003800d0a3a14840a28e3c801b11740038053001a027408481810ffa350c69f8485261a012e00a8bf2801b00b435b9131293a2fcc0738d268007000405080030ae2012c06d8e3519e608e483d885910220032025c1191bd9000e05081c51bce000c1f8811901d233dc71c80190166039c6a3400381b6392c2a295e502360eec00d95c317e5) (q (ReplayFast.packedGroup 2 0x3c6f391970001002e0c0800b002b00fc004c0cd0012012a009c145040d001e003820680235214103400f81d2081a006c119040d00060008102800b00140ec4003800600da005c06901390026004800b0006081c700803722861f4440f800d01c61aaa006c0030851002e06680090d6e002c11b800500d2) (ReplayFast.packedGroup 1 0xcd002a0004004800f002200340038bf30032000c0058017002614740ae926f1e96001200cc009001e006200bc001001a35b2000c0cd0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33591 : (runProg 6 (evenMask 217) (s33591,get4 s33591 0) p33591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h30 h34 h36 h38 h44 h72 h82 h85 h94 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33591 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z894 18),(R (R Z4796 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u37 Z1961 37),(R (R Z7009 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2734 101),(R (R Z7776 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3713,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R Z4888 u8 8) u72 72),(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z1143 u82 82) u85 85) u94 94)⟩,⟨(R Z2222 u123 123),Z7146,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z2875⟩,⟨⟨(R u91 Z555 91),Z3891,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),Z6727,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2412,Z7282,Z2412,Z2412⟩,(R u121 Z3136 121)⟩,⟨⟨Z724,(R Z4564 u36 36),Z724,Z724⟩,⟨Z1649,(R (R Z6865 u44 44) u108 108),Z1649,Z1649⟩,⟨(R (R Z2590 u82 82) u98 98),Z7465,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3525,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z973 91),(R (R Z4821 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1999 101),Z7034,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2784,(R (R Z7801 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R Z350 u72 72),Z3757,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1180,Z4928,Z1180,Z1180⟩,⟨(R u101 Z2313 101),Z7173,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z608,(R (R (R Z4010 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨(R u91 Z1423 91),Z6749,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2438,Z7338,Z2438,Z2438⟩,Z3187⟩,⟨⟨Z753,Z4700,Z753,Z753⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6889,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2627,Z7484,Z2627,Z2627⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,(R (R Z4844 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z2063 u72 72) u120 120),Z7059,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨Z2815,(R (R Z7826 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,⟨Z1208,Z5366,Z1208,Z1208⟩,⟨(R Z2353 u38 38),Z7229,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨Z665,Z4080,Z665,Z665⟩,⟨(R (R Z1496 u89 89) u94 94),Z6777,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2476,(R (R Z7379 u44 44) u108 108),Z2476,Z2476⟩,(R Z3234 u59 59)⟩,⟨⟨Z775,(R (R Z4753 u8 8) u72 72),Z775,Z775⟩,⟨Z1863,Z6917,Z1863,Z1863⟩,⟨Z2660,(R (R Z7670 u44 44) u108 108),Z2660,Z2660⟩,Z3351⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R Z2140 u44 44),Z7112,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2857 u120 120),Z7844,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z509,Z3859,Z509,Z509⟩,⟨(R (R Z1251 u72 72) u120 120),Z5619,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2381,Z7260,Z2381,Z2381⟩,Z3096⟩,⟨⟨Z698,Z4320,Z698,Z698⟩,⟨(R u91 Z1590 91),(R (R Z6830 u30 30) u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,Z7429,Z2537,Z2537⟩,Z3264⟩,⟨⟨Z806,(R (R Z4777 u8 8) u72 72),Z806,Z806⟩,⟨(R u101 Z1896 101),Z6944,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2695 u120 120),(R (R (R (R Z7705 u30 30) u44 44) u94 94) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R u37 Z1971 37),(R (R Z7019 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2753,(R (R Z7780 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z298,Z3721,Z298,Z298⟩,⟨Z1148,(R (R Z4893 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z2284 37),(R (R Z7155 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z2879⟩,⟨⟨Z565,(R (R Z3982 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1395 27),Z6731,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,Z7287,Z2418,Z2418⟩,(R u121 Z3143 121)⟩,⟨⟨Z732,(R Z4636 u120 120),Z732,Z732⟩,⟨(R Z1653 u94 94),Z6869,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2594,(R (R Z7470 u44 44) u108 108),Z2594,Z2594⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),(R (R Z4825 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2032 u36 36) u38 38),Z7041,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2797,Z7808,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z411 1),Z3786,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1184,Z5022,Z1184,Z1184⟩,⟨(R u101 Z2322 101),Z7182,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z616 u108 108),(R (R Z4022 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1427 91),Z6758,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,(R (R Z7347 u30 30) u94 94),Z2449,Z2449⟩,Z3198⟩,⟨⟨Z758,Z4724,Z758,Z758⟩,⟨(R (R Z1788 u33 33) u36 36),Z6898,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2641 u123 123),(R (R (R (R Z7636 u30 30) u44 44) u94 94) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R (R Z4848 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u57 Z2080 57),Z7064,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2827,(R (R Z7830 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,⟨Z1216,(R Z5381 u36 36),Z1216,Z1216⟩,⟨Z2359,Z7234,Z2359,Z2359⟩,(R u121 Z2978 121)⟩,⟨⟨Z670,Z4146,Z670,Z670⟩,⟨(R u27 Z1558 27),Z6787,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2483 u108 108),Z7383,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3241⟩,⟨⟨Z780,(R (R Z4757 u8 8) u72 72),Z780,Z780⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6925 u44 44) u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2671 u36 36),Z7674,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3372⟩⟩,⟨⟨⟨Z191,Z3663,Z191,Z191⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7116,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2863,Z7850,Z2863,Z2863⟩⟩,⟨⟨(R u27 Z515 27),Z3863,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u18 Z1321 18),Z5750,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2388,(R (R Z7265 u44 44) u108 108),Z2388,Z2388⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z704,Z4448,Z704,Z704⟩,⟨(R u91 Z1597 91),(R (R Z6835 u30 30) u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z7433,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3268⟩,⟨⟨Z813,(R (R Z4782 u8 8) u72 72),Z813,Z813⟩,⟨(R u101 Z1902 101),Z6976,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2700,(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),Z2700,Z2700⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R (R Z4811 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 Z1985 101),Z7023,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2764,Z7787,Z2764,Z2764⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3742,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1158,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨(R u37 Z2291 37),Z7159,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2885⟩,⟨⟨(R Z588 u44 44),(R (R Z3990 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z6741 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2429,Z7291,Z2429,Z2429⟩,Z3155⟩,⟨⟨Z738,Z4668,Z738,Z738⟩,⟨Z1657,Z6873,Z1657,Z1657⟩,⟨(R Z2615 u59 59),Z7474,(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z992 18),(R (R Z4832 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7047,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2801 u120 120),(R (R Z7818 u44 44) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z5116,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2333,Z7186,Z2333,Z2333⟩,(R u57 Z2949 57)⟩,⟨⟨Z634,(R (R Z4032 u8 8) u72 72),Z634,Z634⟩,⟨Z1446,Z6762,Z1446,Z1446⟩,⟨(R Z2456 u44 44),Z7364,(R Z2456 u44 44),(R Z2456 u44 44)⟩,(R Z3207 u94 94)⟩,⟨⟨Z764,(R (R Z4735 u8 8) u72 72),Z764,Z764⟩,⟨Z1811,Z6905,Z1811,Z1811⟩,⟨(R Z2646 u123 123),Z7655,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z1035,(R (R Z4852 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u121 Z2106 121),Z7076,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,Z7834,Z2845,Z2845⟩⟩,⟨⟨Z491,Z3829,Z491,Z491⟩,⟨(R Z1225 u8 8),(R Z5399 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2370,(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),Z2370,Z2370⟩,(R u121 Z2982 121)⟩,⟨⟨Z675,Z4252,Z675,Z675⟩,⟨(R u27 Z1565 27),Z6820,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2487 u108 108),Z7390,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3251⟩,⟨⟨Z793,(R (R Z4763 u8 8) u72 72),Z793,Z793⟩,⟨(R u37 Z1885 37),Z6934,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2681,Z7679,Z2681,Z2681⟩,Z3378⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3670,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7124 u30 30) u94 94),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z2867⟩,⟨⟨(R u27 Z531 27),Z3873,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u94 94),(R Z5848 u120 120),(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R (R Z1358 u82 82) u89 89) u94 94)⟩,⟨Z2398,(R (R Z7274 u44 44) u108 108),Z2398,Z2398⟩,(R u57 Z3110 57)⟩,⟨⟨Z712,Z4468,Z712,Z712⟩,⟨Z1626,Z6850,Z1626,Z1626⟩,⟨(R u34 (R u18 Z2557 18) 34),(R (R Z7439 u30 30) u94 94),(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3272⟩,⟨⟨Z822,(R (R Z4786 u8 8) u72 72),Z822,Z822⟩,⟨(R u101 Z1934 101),(R (R Z6983 u30 30) u94 94),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7720 u30 30) u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z964 91),(R (R Z4815 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1995 101),Z7029,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2776 u38 38),(R (R Z7797 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z346,Z3749,Z346,Z346⟩,⟨(R u21 Z1164 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2304 101),Z7166,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z596,(R (R Z4002 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1403 27),Z6745,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,Z7301,Z2433,Z2433⟩,Z3172⟩,⟨⟨Z747,Z4684,Z747,Z747⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6881,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2620 u59 59),Z7479,(R Z2620 u59 59),(R Z2620 u59 59)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1002 18),(R (R Z4836 u8 8) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R Z2059 u72 72),Z7051,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2806,(R (R Z7822 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),Z5201,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2345,Z7196,Z2345,Z2345⟩,(R u57 Z2953 57)⟩,⟨⟨Z645,(R (R Z4042 u8 8) u72 72),Z645,Z645⟩,⟨(R u21 Z1467 21),Z6773,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2469,(R (R Z7370 u44 44) u108 108),Z2469,Z2469⟩,Z3211⟩,⟨⟨Z771,(R (R Z4749 u8 8) u72 72),Z771,Z771⟩,⟨Z1817,Z6911,Z1817,Z1817⟩,⟨Z2651,Z7663,Z2651,Z2651⟩,Z3327⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3639,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z1039 u82 82),(R (R Z4856 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u34 Z2122 34),Z7080,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R Z2853 u120 120),Z7839,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z504,Z3840,Z504,Z504⟩,⟨Z1232,(R Z5490 u120 120),Z1232,Z1232⟩,⟨Z2377,(R (R Z7245 u30 30) u94 94),Z2377,Z2377⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z682,(R Z4300 u120 120),Z682,Z682⟩,⟨(R u91 Z1580 91),Z6824,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),Z7425,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z801 u8 8),(R (R Z4768 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1891 101),Z6940,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2688,Z7685,Z2688,Z2688⟩,Z3385⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3692,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1111,(R (R Z4881 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R Z2217 u108 108) u123 123),Z7139,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z2871⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z6713,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,Z7278,Z2406,Z2406⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z720 u94 94),Z4524,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1632 u30 30),(R (R Z6856 u44 44) u108 108),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2568,(R (R Z7454 u44 44) u108 108),Z2568,Z2568⟩,Z3276⟩,⟨⟨(R Z828 u72 72),(R (R Z4790 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1941 101),(R (R Z7002 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7730 u30 30) u94 94),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3469,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u18 Z896 18),(R (R Z4797 u8 8) u72 72),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u37 Z1962 37),(R (R Z7016 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2738 101),(R (R Z7777 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z295 u72 72),Z3716,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2276,(R (R Z7152 u44 44) u108 108),Z2276,Z2276⟩,Z2876⟩,⟨⟨(R u91 Z557 91),(R (R Z3976 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z6728,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2414,Z7283,Z2414,Z2414⟩,(R u121 Z3137 121)⟩,⟨⟨Z726,(R (R Z4576 u36 36) u120 120),Z726,Z726⟩,⟨Z1650,(R (R Z6866 u44 44) u108 108),Z1650,Z1650⟩,⟨(R (R Z2591 u82 82) u98 98),Z7466,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z2000 101),Z7036,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2786,(R (R Z7802 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z352,Z3762,Z352,Z352⟩,⟨Z1181,Z4945,Z1181,Z1181⟩,⟨(R u101 Z2316 101),Z7176,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1424 91),Z6752,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2439,Z7339,Z2439,Z2439⟩,Z3192⟩,⟨⟨Z754,(R Z4712 u120 120),Z754,Z754⟩,⟨Z1765,(R (R Z6894 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2630,Z7485,Z2630,Z2630⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1014,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1014,Z1014⟩,⟨(R u57 Z2067 57),(R (R Z7061 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2816,(R (R Z7827 u44 44) u108 108),Z2816,Z2816⟩⟩,⟨⟨Z471,Z3818,Z471,Z471⟩,⟨Z1210,(R Z5375 u36 36),Z1210,Z1210⟩,⟨(R Z2354 u38 38),(R (R Z7231 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨Z666,(R Z4108 u120 120),Z666,Z666⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z6778,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨Z2477,(R (R Z7380 u44 44) u108 108),Z2477,Z2477⟩,(R Z3236 u59 59)⟩,⟨⟨Z776,(R (R Z4754 u8 8) u72 72),Z776,Z776⟩,⟨(R (R Z1865 u98 98) u108 108),Z6920,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2662,(R (R Z7671 u44 44) u108 108),Z2662,Z2662⟩,Z3352⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3649,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z2150,Z7113,Z2150,Z2150⟩,⟨Z2860,Z7846,Z2860,Z2860⟩⟩,⟨⟨Z510,Z3860,Z510,Z510⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5734 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2382,Z7261,Z2382,Z2382⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z699,Z4348,Z699,Z699⟩,⟨(R u91 Z1591 91),(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z7430,Z2541,Z2541⟩,Z3265⟩,⟨⟨Z807,(R (R Z4778 u8 8) u72 72),Z807,Z807⟩,⟨(R u101 Z1898 101),Z6945,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2696 u120 120),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 (R (R Z906 u2 2) u17 17) 18),(R (R Z4806 u8 8) u72 72),(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨(R u37 Z1972 37),(R (R Z7020 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2754,(R (R Z7781 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨(R u21 Z1151 21),(R (R Z4896 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z2285 37),(R (R Z7156 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z2881⟩,⟨⟨Z570,(R (R Z3984 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1396 27),Z6732,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,Z7288,Z2420,Z2420⟩,(R u121 Z3144 121)⟩,⟨⟨Z733,Z4648,Z733,Z733⟩,⟨(R Z1654 u94 94),Z6870,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2600,(R (R Z7471 u44 44) u108 108),Z2600,Z2600⟩,Z3285⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3551,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z985,(R (R Z4826 u8 8) u72 72),Z985,Z985⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7042 u30 30) u94 94),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2798,Z7809,Z2798,Z2798⟩⟩,⟨⟨(R u1 Z415 1),Z3787,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,Z5079,Z1193,Z1193⟩,⟨Z2325,Z7183,Z2325,Z2325⟩,Z2946⟩,⟨⟨(R Z617 u108 108),(R (R Z4024 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1428 91),Z6759,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,(R (R Z7349 u30 30) u94 94),Z2450,Z2450⟩,Z3201⟩,⟨⟨Z759,Z4732,Z759,Z759⟩,⟨(R (R Z1789 u33 33) u36 36),Z6899,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2642 u123 123),(R (R Z7640 u30 30) u94 94),(R Z2642 u123 123),(R Z2642 u123 123)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1032,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨(R u121 Z2093 121),Z7070,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2829,(R (R Z7831 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R Z481 u2 2),Z3825,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1219,Z5384,Z1219,Z1219⟩,⟨Z2367,Z7235,Z2367,Z2367⟩,(R u121 Z2979 121)⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨(R u27 Z1559 27),Z6788,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2484 u108 108),Z7384,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3245⟩,⟨⟨Z784,(R (R Z4759 u8 8) u72 72),Z784,Z784⟩,⟨(R (R Z1870 u98 98) u108 108),Z6926,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2675,Z7675,Z2675,Z2675⟩,Z3373⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3665,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1098 21),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7119 u30 30) u94 94),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2864,Z7851,Z2864,Z2864⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1330 u25 25) u30 30),(R Z5755 u36 36),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2389,Z7269,Z2389,Z2389⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z706,(R Z4456 u120 120),Z706,Z706⟩,⟨(R u91 Z1598 91),(R (R Z6836 u30 30) u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u34 Z2553 34),(R (R Z7435 u30 30) u94 94),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3269⟩,⟨⟨Z815,(R (R Z4783 u8 8) u72 72),Z815,Z815⟩,⟨(R u101 Z1903 101),Z6977,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2703 37),(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),(R (R Z4812 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1986 101),Z7024,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2766,Z7789,Z2766,Z2766⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3743,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1161 21),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z2294 37),Z7160,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z589 u44 44),(R (R Z3992 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),Z6742,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2430,Z7292,Z2430,Z2430⟩,Z3158⟩,⟨⟨Z739,Z4672,Z739,Z739⟩,⟨(R Z1658 u94 94),Z6874,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2616 u59 59),Z7475,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R (R Z4833 u8 8) u72 72),Z995,Z995⟩,⟨Z2042,Z7048,Z2042,Z2042⟩,⟨(R Z2802 u120 120),(R (R Z7819 u44 44) u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3794,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),(R Z5123 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2335,Z7187,Z2335,Z2335⟩,(R u57 Z2950 57)⟩,⟨⟨Z637,(R (R (R Z4036 u8 8) u72 72) u120 120),Z637,Z637⟩,⟨Z1447,Z6763,Z1447,Z1447⟩,⟨Z2463,Z7365,Z2463,Z2463⟩,(R Z3208 u94 94)⟩,⟨⟨Z765,(R (R (R Z4741 u8 8) u36 36) u72 72),Z765,Z765⟩,⟨Z1812,(R (R Z6906 u30 30) u94 94),Z1812,Z1812⟩,⟨Z2647,Z7656,Z2647,Z2647⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3633,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z1036 u82 82),(R (R Z4853 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u121 Z2109 121),Z7077,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2847,Z7835,Z2847,Z2847⟩⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,⟨(R Z1227 u8 8),(R Z5404 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2371,(R (R Z7242 u30 30) u94 94),Z2371,Z2371⟩,Z3052⟩,⟨⟨Z676,Z4256,Z676,Z676⟩,⟨(R u27 Z1566 27),Z6821,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z7391,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3252⟩,⟨⟨Z796,(R (R (R Z4764 u8 8) u72 72) u120 120),Z796,Z796⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6935 u30 30) u94 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2682,Z7680,Z2682,Z2682⟩,Z3380⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3689,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1105 21),(R (R Z4873 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7126 u30 30) u94 94),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z2868⟩,⟨⟨(R u27 Z532 27),Z3874,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u27 Z1363 27),(R Z5869 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2401,(R (R Z7275 u44 44) u108 108),Z2401,Z2401⟩,(R u57 Z3111 57)⟩,⟨⟨Z715,(R Z4500 u120 120),Z715,Z715⟩,⟨(R Z1628 u30 30),Z6851,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u34 Z2558 34),(R (R Z7440 u30 30) u94 94),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3273⟩,⟨⟨(R Z824 u72 72),(R (R Z4787 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1935 101),(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u37 Z2712 37),(R (R Z7721 u30 30) u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),(R (R Z4817 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1996 101),Z7030,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2777 u38 38),(R (R Z7798 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z347 u72 72),Z3750,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1167,Z4910,Z1167,Z1167⟩,⟨(R u101 Z2307 101),Z7167,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z602,(R (R Z4004 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1404 27),Z6746,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,Z7334,Z2434,Z2434⟩,Z3179⟩,⟨⟨Z749,Z4688,Z749,Z749⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6882,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2621,Z7481,Z2621,Z2621⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1003 18),(R (R Z4837 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z2060 u72 72) u120 120),Z7052,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨Z2807,(R (R Z7823 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R Z455 u89 89),Z3813,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1201,Z5261,Z1201,Z1201⟩,⟨Z2348,Z7197,Z2348,Z2348⟩,(R u57 Z2954 57)⟩,⟨⟨Z647,(R (R Z4044 u8 8) u72 72),Z647,Z647⟩,⟨(R (R Z1470 u25 25) u30 30),Z6774,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2470,Z7375,Z2470,Z2470⟩,Z3219⟩,⟨⟨Z772,(R (R Z4750 u8 8) u72 72),Z772,Z772⟩,⟨Z1850,Z6912,Z1850,Z1850⟩,⟨Z2652,(R (R Z7667 u44 44) u108 108),Z2652,Z2652⟩,Z3337⟩⟩,⟨⟨⟨Z175,Z3641,Z175,Z175⟩,⟨Z1040,(R (R Z4857 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u34 Z2134 34),Z7081,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R Z2854 u120 120),Z7840,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z506,Z3841,Z506,Z506⟩,⟨Z1238,(R Z5503 u120 120),Z1238,Z1238⟩,⟨Z2378,(R (R Z7246 u30 30) u94 94),Z2378,Z2378⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z684,Z4304,Z684,Z684⟩,⟨(R u91 Z1584 91),Z6825,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z7426,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z802 u8 8),(R (R Z4770 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1892 101),Z6941,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2689,(R (R (R (R Z7698 u30 30) u44 44) u94 94) u108 108),Z2689,Z2689⟩,Z3386⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3694,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u18 Z1114 18),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7140,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2872⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),Z6719,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2408,Z7279,Z2408,Z2408⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z721 u94 94),(R Z4540 u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1640,Z6859,Z1640,Z1640⟩,⟨Z2578,Z7455,Z2578,Z2578⟩,Z3277⟩,⟨⟨(R Z829 u72 72),(R (R Z4792 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1958,Z7003,Z1958,Z1958⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7769 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z898 18),(R (R Z4798 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1969 37),(R (R Z7017 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2740 101),(R (R Z7778 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3718,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R Z4891 u8 8) u72 72),(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R (R Z1146 u82 82) u85 85) u94 94)⟩,⟨(R u37 Z2278 37),(R (R Z7153 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2877⟩,⟨⟨(R u91 Z558 91),(R (R Z3978 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6729,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2415,Z7284,Z2415,Z2415⟩,(R u121 Z3138 121)⟩,⟨⟨Z728,(R Z4584 u36 36),Z728,Z728⟩,⟨Z1651,(R (R Z6867 u44 44) u108 108),Z1651,Z1651⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7468 u44 44) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),(R (R Z4823 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2011,Z7037,Z2011,Z2011⟩,⟨Z2788,Z7804,Z2788,Z2788⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨Z1182,Z4980,Z1182,Z1182⟩,⟨(R u101 Z2317 101),(R (R Z7177 u30 30) u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z614 u108 108),(R (R Z4016 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1425 91),(R (R Z6753 u30 30) u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,Z7341,Z2443,Z2443⟩,Z3195⟩,⟨⟨Z755,(R Z4716 u120 120),Z755,Z755⟩,⟨(R (R Z1786 u33 33) u36 36),Z6895,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2632,Z7486,Z2632,Z2632⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,(R (R Z4846 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u57 Z2070 57),Z7062,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2819,(R (R Z7828 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z472,Z3820,Z472,Z472⟩,⟨Z1212,(R (R Z5378 u36 36) u120 120),Z1212,Z1212⟩,⟨(R Z2355 u38 38),Z7232,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨Z668,Z4122,Z668,Z668⟩,⟨Z1553,(R (R Z6782 u30 30) u94 94),Z1553,Z1553⟩,⟨Z2481,(R (R Z7381 u44 44) u108 108),Z2481,Z2481⟩,Z3239⟩,⟨⟨Z777,(R (R Z4755 u8 8) u72 72),Z777,Z777⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6921 u30 30) u94 94),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2665,(R (R Z7672 u44 44) u108 108),Z2665,Z2665⟩,Z3353⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3651,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z2162,Z7114,Z2162,Z2162⟩,⟨Z2861,Z7848,Z2861,Z2861⟩⟩,⟨⟨Z511,Z3861,Z511,Z511⟩,⟨(R (R Z1253 u72 72) u120 120),Z5744,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2383,Z7262,Z2383,Z2383⟩,(R Z3100 u123 123)⟩,⟨⟨Z701,Z4368,Z701,Z701⟩,⟨(R u91 Z1592 91),(R (R Z6833 u30 30) u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2544 34),Z7431,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3266⟩,⟨⟨Z809,(R (R (R Z4780 u8 8) u72 72) u120 120),Z809,Z809⟩,⟨(R u101 Z1899 101),Z6973,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2698 u120 120),(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 (R (R Z907 u2 2) u17 17) 18),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u18 (R (R Z907 u2 2) u17 17) 18),(R u18 (R (R Z907 u2 2) u17 17) 18)⟩,⟨(R u37 Z1973 37),(R (R Z7021 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2755,Z7782,Z2755,Z2755⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3724,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1152 21),(R (R Z4897 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2287 37),(R (R Z7157 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z2882⟩,⟨⟨Z576,(R (R Z3986 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1397 27),Z6736,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z7289,Z2421,Z2421⟩,(R u121 Z3149 121)⟩,⟨⟨Z734,(R Z4660 u120 120),Z734,Z734⟩,⟨(R Z1655 u94 94),Z6871,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2606,(R (R Z7472 u44 44) u108 108),Z2606,Z2606⟩,Z3288⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z989,(R (R Z4827 u8 8) u72 72),Z989,Z989⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7044,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2799,Z7810,Z2799,Z2799⟩⟩,⟨⟨(R u1 Z417 1),Z3789,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1194,Z5081,Z1194,Z1194⟩,⟨Z2329,Z7184,Z2329,Z2329⟩,(R u57 Z2947 57)⟩,⟨⟨Z618,(R (R Z4028 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1429 91),Z6760,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,(R (R Z7351 u30 30) u94 94),Z2451,Z2451⟩,Z3205⟩,⟨⟨Z760,(R (R Z4733 u8 8) u72 72),Z760,Z760⟩,⟨Z1799,Z6901,Z1799,Z1799⟩,⟨(R Z2644 u123 123),(R (R Z7653 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1033,(R (R Z4850 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u121 Z2096 121),(R (R Z7071 u30 30) u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2830,(R (R Z7832 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R Z484 u2 2),Z3826,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R Z1222 u8 8),Z5397,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2368,Z7236,Z2368,Z2368⟩,(R u121 Z2980 121)⟩,⟨⟨Z672,Z4184,Z672,Z672⟩,⟨(R u27 Z1560 27),Z6789,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2485,Z7386,Z2485,Z2485⟩,Z3246⟩,⟨⟨Z787,(R (R Z4761 u8 8) u72 72),Z787,Z787⟩,⟨(R u37 Z1879 37),Z6927,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2676,Z7676,Z2676,Z2676⟩,Z3375⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3666,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1099 21),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R (R Z7121 u30 30) u44 44) u94 94) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2865⟩,⟨⟨(R u27 Z522 27),Z3866,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u94 94),Z5805,(R (R (R Z1354 u82 82) u89 89) u94 94),(R (R (R Z1354 u82 82) u89 89) u94 94)⟩,⟨Z2392,(R (R Z7272 u44 44) u108 108),Z2392,Z2392⟩,Z3105⟩,⟨⟨Z708,Z4460,Z708,Z708⟩,⟨Z1603,(R (R Z6837 u30 30) u94 94),Z1603,Z1603⟩,⟨(R u18 Z2554 18),(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3270⟩,⟨⟨Z816,(R (R Z4784 u8 8) u72 72),Z816,Z816⟩,⟨(R u101 Z1904 101),Z6978,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2706 37),(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),(R (R Z4813 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1987 101),Z7026,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2768,Z7790,Z2768,Z2768⟩⟩,⟨⟨(R Z326 u5 5),Z3745,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1162 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2296 37),Z7163,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z2916 57)⟩,⟨⟨Z592,(R (R Z3996 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1401 27),Z6743,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2431,(R (R Z7296 u30 30) u94 94),Z2431,Z2431⟩,Z3161⟩,⟨⟨Z742,Z4676,Z742,Z742⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6875,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2618 u59 59),Z7476,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1000 18),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z2048,Z7049,Z2048,Z2048⟩,⟨(R Z2803 u120 120),(R (R Z7820 u44 44) u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u85 85),Z5139,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2341,(R (R Z7191 u30 30) u94 94),Z2341,Z2341⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z640 u5 5),(R (R Z4038 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1461 21),(R (R Z6768 u30 30) u94 94),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2464,Z7366,Z2464,Z2464⟩,(R Z3209 u94 94)⟩,⟨⟨Z768,(R (R Z4745 u8 8) u72 72),Z768,Z768⟩,⟨Z1813,Z6908,Z1813,Z1813⟩,⟨Z2648,Z7658,Z2648,Z2648⟩,Z3325⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3635,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R Z1037 u82 82),(R (R Z4854 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2112,Z7078,Z2112,Z2112⟩,⟨Z2850,Z7837,Z2850,Z2850⟩⟩,⟨⟨Z497,Z3833,Z497,Z497⟩,⟨Z1228,(R Z5433 u36 36),Z1228,Z1228⟩,⟨Z2374,(R (R Z7243 u30 30) u94 94),Z2374,Z2374⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z678,Z4264,Z678,Z678⟩,⟨(R u27 Z1570 27),(R (R Z6822 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2499 57),Z7392,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3257⟩,⟨⟨(R Z798 u8 8),(R (R Z4765 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1889 101),Z6937,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2683,Z7682,Z2683,Z2683⟩,Z3382⟩⟩,⟨⟨⟨Z247,Z3690,Z247,Z247⟩,⟨(R u18 Z1107 18),(R (R Z4874 u8 8) u72 72),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2207,Z7137,Z2207,Z2207⟩,Z2869⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),(R Z5870 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2403,(R (R Z7276 u44 44) u108 108),Z2403,Z2403⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z718 u94 94),Z4512,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1630 u30 30),Z6853,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u34 (R u18 Z2560 18) 34),(R (R Z7441 u30 30) u94 94),(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3274⟩,⟨⟨(R Z825 u72 72),(R (R Z4788 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1939 101),(R (R Z6986 u30 30) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2714 37),(R (R Z7727 u30 30) u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),(R (R Z4819 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1997 101),Z7031,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2778 u38 38),(R (R Z7799 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z348 u72 72),Z3752,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1168,Z4912,Z1168,Z1168⟩,⟨(R u101 Z2310 101),Z7168,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z603,(R (R Z4006 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1421 91),Z6747,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,(R (R Z7336 u44 44) u108 108),Z2435,Z2435⟩,(R Z3180 u30 30)⟩,⟨⟨Z751,Z4692,Z751,Z751⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6885,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2623,Z7482,Z2623,Z2623⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z1005 18),(R (R Z4838 u8 8) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z2061 u72 72) u120 120),Z7056,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨Z2811,(R (R Z7824 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨Z459,Z3814,Z459,Z459⟩,⟨Z1205,(R Z5317 u36 36),Z1205,Z1205⟩,⟨(R Z2350 u38 38),Z7199,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨Z648,(R (R Z4048 u8 8) u72 72),Z648,Z648⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z6775,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨Z2471,(R (R Z7377 u44 44) u108 108),Z2471,Z2471⟩,Z3231⟩,⟨⟨Z773,(R (R Z4751 u8 8) u72 72),Z773,Z773⟩,⟨Z1851,Z6915,Z1851,Z1851⟩,⟨Z2654,(R (R Z7668 u44 44) u108 108),Z2654,Z2654⟩,Z3339⟩⟩,⟨⟨⟨Z181,Z3642,Z181,Z181⟩,⟨(R Z1041 u82 82),(R (R Z4858 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u34 Z2135 34),Z7109,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R Z2855 u120 120),Z7841,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,⟨(R Z1249 u120 120),(R Z5555 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2379,(R (R Z7258 u44 44) u108 108),Z2379,Z2379⟩,Z3089⟩,⟨⟨Z686,Z4308,Z686,Z686⟩,⟨(R u91 Z1585 91),Z6826,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R (R Z7427 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z803 u8 8),(R (R Z4773 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1894 101),Z6942,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2693,(R (R Z7699 u30 30) u94 94),Z2693,Z2693⟩,Z3388⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3696,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1137,(R (R Z4886 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z2220 u108 108) u123 123),Z7144,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z2873⟩,⟨⟨(R u91 Z550 91),Z3883,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R (R Z6720 u30 30) u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2409,Z7280,Z2409,Z2409⟩,(R u57 Z3124 57)⟩,⟨⟨(R Z722 u94 94),Z4544,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1641,(R (R Z6863 u44 44) u108 108),Z1641,Z1641⟩,⟨(R Z2588 u98 98),Z7458,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3278⟩,⟨⟨(R u65 Z872 65),(R (R Z4793 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1959 37),Z7004,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2729 101),Z7771,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3472,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z901 18),(R (R Z4802 u8 8) u72 72),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u37 Z1970 37),(R (R Z7018 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2748 u85 85),(R (R Z7779 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z297 u72 72),Z3719,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R Z4892 u8 8) u72 72),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u37 Z2281 37),(R (R Z7154 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z2878⟩,⟨⟨Z560,(R (R Z3980 u8 8) u72 72),Z560,Z560⟩,⟨Z1394,Z6730,Z1394,Z1394⟩,⟨Z2416,Z7286,Z2416,Z2416⟩,(R u121 Z3142 121)⟩,⟨⟨Z729,(R Z4608 u120 120),Z729,Z729⟩,⟨Z1652,(R (R Z6868 u44 44) u108 108),Z1652,Z1652⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7469 u44 44) u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),(R (R Z4824 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2019,Z7038,Z2019,Z2019⟩,⟨Z2796,Z7805,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),Z3784,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1183,Z5003,Z1183,Z1183⟩,⟨(R u101 Z2320 101),(R (R Z7181 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z615 u108 108),(R (R Z4020 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1426 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),Z2444,Z2444⟩,Z3196⟩,⟨⟨Z757,(R Z4720 u120 120),Z757,Z757⟩,⟨(R (R Z1787 u33 33) u36 36),Z6897,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2639,Z7488,Z2639,Z2639⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1022,(R (R Z4847 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u57 Z2076 57),Z7063,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2824,(R (R Z7829 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨Z1214,(R Z5379 u36 36),Z1214,Z1214⟩,⟨Z2358,Z7233,Z2358,Z2358⟩,(R u121 Z2977 121)⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,⟨(R u27 Z1554 27),(R (R Z6786 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2482 u108 108),(R (R Z7382 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3240⟩,⟨⟨Z778,(R (R Z4756 u8 8) u72 72),Z778,Z778⟩,⟨(R Z1867 u98 98),Z6923,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2670 u36 36),Z7673,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3359⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3661,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1095,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1095,Z1095⟩,⟨(R (R Z2164 u98 98) u108 108),Z7115,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2862,Z7849,Z2862,Z2862⟩⟩,⟨⟨Z512,Z3862,Z512,Z512⟩,⟨Z1307,(R Z5747 u120 120),Z1307,Z1307⟩,⟨Z2386,Z7264,Z2386,Z2386⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z702,Z4428,Z702,Z702⟩,⟨(R u91 Z1596 91),(R (R Z6834 u30 30) u94 94),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u34 Z2547 34),Z7432,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3267⟩,⟨⟨Z810,(R (R Z4781 u8 8) u72 72),Z810,Z810⟩,⟨(R u101 Z1901 101),(R (R Z6975 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2699 u120 120),(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 (R (R Z908 u2 2) u17 17) 18),(R (R Z4810 u8 8) u72 72),(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨(R u37 Z1974 37),Z7022,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2758,Z7784,Z2758,Z2758⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3739,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1154,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1154,Z1154⟩,⟨(R u37 Z2290 37),Z7158,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z2884⟩,⟨⟨Z582,(R (R Z3988 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1398 27),(R (R Z6737 u30 30) u94 94),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2427,Z7290,Z2427,Z2427⟩,(R u121 Z3150 121)⟩,⟨⟨Z735,Z4664,Z735,Z735⟩,⟨(R Z1656 u94 94),Z6872,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2613,(R (R Z7473 u44 44) u108 108),Z2613,Z2613⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z990 18),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7046 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2800 u120 120),Z7812,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z429 u25 25),Z3791,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1195 u85 85),(R Z5084 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2330,Z7185,Z2330,Z2330⟩,(R u57 Z2948 57)⟩,⟨⟨Z628,(R (R Z4030 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1430 91),Z6761,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,(R (R Z7363 u44 44) u108 108),Z2455,Z2455⟩,(R Z3206 u94 94)⟩,⟨⟨Z761,(R (R Z4734 u8 8) u72 72),Z761,Z761⟩,⟨Z1801,Z6902,Z1801,Z1801⟩,⟨(R Z2645 u123 123),Z7654,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1034,(R (R Z4851 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u121 Z2102 121),(R (R Z7075 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2831,Z7833,Z2831,Z2831⟩⟩,⟨⟨Z486,Z3828,Z486,Z486⟩,⟨(R Z1224 u8 8),Z5398,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2369,(R (R Z7239 u30 30) u94 94),Z2369,Z2369⟩,(R u121 Z2981 121)⟩,⟨⟨Z673,Z4210,Z673,Z673⟩,⟨(R u27 Z1564 27),Z6790,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2486 u108 108),Z7388,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3247⟩,⟨⟨Z790,(R (R Z4762 u8 8) u72 72),Z790,Z790⟩,⟨(R u37 Z1880 37),Z6930,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2677,Z7678,Z2677,Z2677⟩,Z3376⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3668,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4869 u8 8) u72 72),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z2170,(R (R Z7122 u30 30) u94 94),Z2170,Z2170⟩,Z2866⟩,⟨⟨(R u27 Z528 27),Z3868,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u94 94),(R Z5847 u120 120),(R (R (R Z1355 u82 82) u89 89) u94 94),(R (R (R Z1355 u82 82) u89 89) u94 94)⟩,⟨Z2395,(R (R Z7273 u44 44) u108 108),Z2395,Z2395⟩,(R u57 Z3106 57)⟩,⟨⟨Z710,Z4464,Z710,Z710⟩,⟨Z1606,(R (R Z6849 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u34 Z2555 34),(R (R Z7438 u30 30) u94 94),(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3271⟩,⟨⟨Z819,(R (R Z4785 u8 8) u72 72),Z819,Z819⟩,⟨(R u101 Z1933 101),Z6979,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u37 Z2708 37),(R (R Z7719 u30 30) u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3512,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z954 27),(R (R Z4814 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1988 101),Z7027,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2774 u38 38),Z7793,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z343,Z3746,Z343,Z343⟩,⟨(R u21 Z1163 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2299,Z7165,Z2299,Z2299⟩,(R u57 Z2923 57)⟩,⟨⟨Z593,(R (R Z4000 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1402 27),Z6744,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2432,(R (R Z7300 u44 44) u108 108),Z2432,Z2432⟩,Z3166⟩,⟨⟨Z744,(R Z4680 u120 120),Z744,Z744⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6878,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2619 u59 59),Z7477,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1001 18),(R (R Z4835 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z2058 u120 120),Z7050,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R Z2805 u120 120),(R (R Z7821 u44 44) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3810,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,(R Z5179 u120 120),Z1199,Z1199⟩,⟨Z2342,(R (R Z7195 u44 44) u108 108),Z2342,Z2342⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z642 u5 5),(R (R Z4040 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1463,(R (R Z6772 u44 44) u108 108),Z1463,Z1463⟩,⟨Z2465,Z7369,Z2465,Z2465⟩,(R Z3210 u94 94)⟩,⟨⟨Z770,(R (R (R Z4747 u8 8) u72 72) u120 120),Z770,Z770⟩,⟨Z1814,(R (R Z6910 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2649,(R (R Z7660 u44 44) u108 108),Z2649,Z2649⟩,Z3326⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3637,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R Z1038 u82 82),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2117,Z7079,Z2117,Z2117⟩,⟨Z2852,Z7838,Z2852,Z2852⟩⟩,⟨⟨Z498,Z3835,Z498,Z498⟩,⟨Z1229,(R Z5439 u120 120),Z1229,Z1229⟩,⟨Z2376,(R (R Z7244 u30 30) u94 94),Z2376,Z2376⟩,(R Z3074 u59 59)⟩,⟨⟨Z680,Z4292,Z680,Z680⟩,⟨(R u27 Z1571 27),Z6823,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z7395,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3258 u123 123)⟩,⟨⟨(R Z799 u8 8),(R (R Z4766 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1890 101),(R (R Z6939 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2687,Z7683,Z2687,Z2687⟩,Z3384⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3691,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u18 Z1108 18),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z2214,(R (R Z7138 u44 44) u108 108),Z2214,Z2214⟩,Z2870⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5871 u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2404,(R (R Z7277 u44 44) u108 108),Z2404,Z2404⟩,(R u57 Z3117 57)⟩,⟨⟨Z719,Z4520,Z719,Z719⟩,⟨Z1631,Z6855,Z1631,Z1631⟩,⟨(R u34 (R u18 Z2561 18) 34),(R (R Z7442 u30 30) u94 94),(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,Z3275⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1940 101),(R (R Z6988 u30 30) u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7728 u30 30) u94 94),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),(R (R Z4820 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1998 101),Z7032,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2779 u38 38),(R (R Z7800 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z349 u72 72),Z3756,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1173,Z4926,Z1173,Z1173⟩,⟨(R u101 Z2311 101),Z7169,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z605,(R (R Z4008 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1422 91),Z6748,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2437,Z7337,Z2437,Z2437⟩,Z3186⟩,⟨⟨Z752,(R Z4696 u120 120),Z752,Z752⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6886,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2626,Z7483,Z2626,Z2626⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,(R (R Z4843 u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R Z2062 u72 72) u120 120),(R (R Z7057 u30 30) u94 94),(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨Z2813,(R (R Z7825 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z463,Z3816,Z463,Z463⟩,⟨Z1206,(R Z5363 u36 36),Z1206,Z1206⟩,⟨(R Z2351 u38 38),Z7200,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨Z650,Z4052,Z650,Z650⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z6776,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z2475,(R (R Z7378 u44 44) u108 108),Z2475,Z2475⟩,(R Z3233 u59 59)⟩,⟨⟨Z774,(R (R Z4752 u8 8) u72 72),Z774,Z774⟩,⟨Z1854,Z6916,Z1854,Z1854⟩,⟨Z2658,(R (R Z7669 u44 44) u108 108),Z2658,Z2658⟩,Z3341⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u34 Z2137 34),(R (R Z7111 u44 44) u108 108),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R Z2856 u120 120),Z7843,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z508,Z3858,Z508,Z508⟩,⟨(R (R Z1250 u72 72) u120 120),Z5599,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2380,Z7259,Z2380,Z2380⟩,Z3093⟩,⟨⟨Z689,Z4312,Z689,Z689⟩,⟨(R u91 Z1586 91),Z6827,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2532 121),Z7428,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3263 u123 123)⟩,⟨⟨Z804,(R (R (R Z4774 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R u101 Z1895 101),Z6943,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2694 u120 120),(R (R Z7701 u30 30) u94 94),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3390⟩⟩,⟨⟨⟨Z290,Z3708,Z290,Z290⟩,⟨(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R Z4887 u8 8) u72 72),(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R (R Z1142 u82 82) u85 85) u94 94)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7145 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z2874⟩,⟨⟨(R u91 Z554 91),Z3884,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,Z7281,Z2411,Z2411⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z723 u94 94),Z4548,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1642,(R (R Z6864 u44 44) u108 108),Z1642,Z1642⟩,⟨(R Z2589 u82 82),(R (R Z7461 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3279⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u37 Z1960 37),Z7005,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2732 101),Z7774,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33591 ok33591)
