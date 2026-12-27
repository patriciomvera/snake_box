import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s28562 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 8707709976289488486564) (lf 9150548929844295155764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 1022413883576811558) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 114362363281476) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1144016568994218042) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 9298239979323086733370) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 107761535320076) (lf 53332287348821) (lf 53332287348821)) (lf 8523817079)) (node (node (lf 5972893719) (lf 1144037459110920199) (lf 5972893719) (lf 5972893719)) (node (lf 139100905971885) (lf 9371972923417646891086) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305041) (lf 972880883537870868) (lf 15101305041) (lf 15101305041)) (lf 3547567)) (node (node (lf 1368103) (lf 8265069181109560524844) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9298194964217533874272) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 12751994942) (lf 136904835899593) (lf 136904835899593)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 837764097616855084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583335) (lf 9372026952319524274228) (lf 16040583335) (lf 16040583335)) (node (lf 123709085556937) (lf 124808529936464) (lf 123709085556937) (lf 123709085556937)) (lf 132507057856689)) (node (node (lf 927820697673220230) (lf 113258758045774) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16577454265) (lf 1117004865827668044) (lf 16577454265) (lf 16577454265)) (node (lf 136904298930377) (lf 936836692953399310) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 3959644171) (lf 1144039658738401380) (lf 3959644171) (lf 3959644171)) (node (lf 4228325425) (lf 1144031961552699476) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 882793497961725974) (lf 57731139018789) (lf 57731139018789)) (lf 3293463)) (node (node (lf 3825606697) (lf 8412724198492798189612) (lf 3825606697) (lf 3825606697)) (node (lf 1679563) (lf 9372081021903331885156) (lf 1679563) (lf 1679563)) (node (lf 909355) (lf 8117396144929766834212) (lf 909355) (lf 909355)) (lf 3359063))) (node (node (node (lf 1630343) (lf 1144008872278605868) (lf 1630343) (lf 1630343)) (node (lf 16174686381) (lf 9150512904345811009594) (lf 16174686381) (lf 16174686381)) (node (lf 51133264076883) (lf 1044959922884509788) (lf 51133264076883) (lf 51133264076883)) (lf 679987)) (node (node (lf 14027071633) (lf 126452763508820) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 8486529206778466173004) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 8117540248023215046670) (lf 53332555767885) (lf 53332555767885)) (lf 1121531562716496056)) (node (node (lf 4228046863) (lf 1144046255808168048) (lf 4228046863) (lf 4228046863)) (node (lf 46734412161093) (lf 1117024657037197396) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 972865490777735194) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440941)) (node (node (lf 3959775243) (lf 9298276000423524368428) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114897932) (lf 1022413881966198798) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 127555160834096) (lf 7584194661) (lf 7584194661)) (lf 3391845))) (node (node (node (lf 1384593) (lf 1080962875676033076) (lf 1384593) (lf 1384593)) (node (lf 1466515) (lf 8412724206189379584058) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 855771899526365196) (lf 48934106488855) (lf 48934106488855)) (lf 8121131093)) (node (node (lf 5704458261) (lf 1035945571099918422) (lf 5704458261) (lf 5704458261)) (node (lf 11585104749883086422042) (lf 1026933971449708622) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843407) (lf 936836693356052500) (lf 1843407) (lf 1843407)) (lf 139104597278908)) (node (node (lf 11208532131) (lf 8264979109117012951084) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 8855473100950141190230) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 11007164452) (lf 66527500755045) (lf 66527500755045)) (lf 3506491)) (node (node (lf 11068532857727317475340) (lf 9150503893848021368884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 124806382223408) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 990900782289879110) (lf 15906676909) (lf 15906676909)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 11879669927) (lf 9150593965840568942644) (lf 11879669927) (lf 11879669927)) (node (lf 62127843434513) (lf 15235072038) (lf 62127843434513) (lf 62127843434513)) (node (lf 2089199) (lf 120959567364166) (lf 2089199) (lf 2089199))) (node (node (lf 95117487743115) (lf 963882479503720524) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 9372080998813587701818) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 118756651761676) (lf 66526963769429) (lf 66526963769429)) (lf 8523800663)) (node (node (lf 10268893333) (lf 1080989263820882020) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 9371981930616901648462) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 104463537258516) (lf 15101206689) (lf 15101206689)) (lf 3227913)) (node (node (lf 1368227) (lf 1026915279752036396) (lf 1368227) (lf 1368227)) (node (lf 14027399365) (lf 9372026976508780085344) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 936857584882286662) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490125))) (node (node (node (lf 565253) (lf 94566926155820) (lf 565253) (lf 565253)) (node (lf 1071953479747289230) (lf 7600977394952135344186) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353681) (lf 15235317828) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919587504)) (node (node (lf 5435957263) (lf 1035941172919189582) (lf 5435957263) (lf 5435957263)) (node (lf 12819259543) (lf 8412679180088710447180) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454570648) (lf 90169483231246) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 13872496543863466033208)) (node (node (lf 1812111373) (lf 1117019160485757030) (lf 1812111373) (lf 1812111373)) (node (lf 21475295280) (lf 1117015860944044116) (lf 21475295280) (lf 21475295280)) (node (lf 107598678076771388835266596) (lf 10738647062) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473693)) (node (node (lf 11879653543) (lf 9298167914032467279916) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 9298276032309361573990) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 96768163708966) (lf 1958125) (lf 1958125)) (lf 3211609))) (node (node (node (lf 598057) (lf 918833289090400308) (lf 598057) (lf 598057)) (node (lf 132503030833297) (lf 1026922976333430842) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995624981) (lf 846754804666581004) (lf 51132995624981) (lf 51132995624981)) (lf 2007251)) (node (node (lf 1812111379) (lf 136347495596039) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 9371972922318135263308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321741) (lf 720658413683654676) (lf 6510321741) (lf 6510321741)) (lf 1007675)) (node (node (lf 157234323734542) (lf 1144050653720461432) (lf 157234323734542) (lf 157234323734542)) (node (lf 125907840311491) (lf 1144050653250650196) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 990895282450038810) (lf 131407277777095) (lf 131407277777095)) (lf 3309873)) (node (node (lf 11611234443) (lf 837768492375031860) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1022413882368851988) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 107764488110136) (lf 8389501029) (lf 8389501029)) (lf 3359079))) (node (node (node (lf 1646761) (lf 1135006071204577332) (lf 1646761) (lf 1646761)) (node (lf 31339638579221) (lf 9298167921729048674362) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384979) (lf 1044923083876270092) (lf 14564384979) (lf 14564384979)) (lf 8389566517)) (node (node (lf 83572884127876) (lf 1135024762768031830) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 1144027563506171982) (lf 103916399648923) (lf 103916399648923)) (node (lf 2089175) (lf 10738630676) (lf 2089175) (lf 2089175)) (lf 1720444884832141422)) (node (node (lf 55528894308389) (lf 7600977387255553949740) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 9150666042126304673878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 11812470832) (lf 62129454243913) (lf 62129454243913)) (lf 3408193)) (node (node (lf 103915460059301) (lf 9150512901047276126260) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 124807724400708) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007367613317292) (lf 990910677894529112) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 11879637135) (lf 8855464075059188760628) (lf 11879637135) (lf 11879637135)) (node (lf 101553310987325458780586000) (lf 1022435874480783408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 120960775323736) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 1035940073541779532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002839869819446395028) (lf 9150512914241415659596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 81373390077966) (lf 66526963769417) (lf 66526963769417)) (lf 16712130775)) (node (node (lf 10805780629) (lf 1117018060974129252) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 9298276019115222040654) (lf 516155) (lf 516155)) (node (lf 1013430876934635680) (lf 114359142055956) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195149)) (node (node (lf 1384489) (lf 1135001672419541036) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 9150621013826612281444) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 13959954512) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211601))) (node (node (node (lf 1613957) (lf 1026915279751708677) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 8412634134196832010298) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 1044959921408114758) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1085497268139327664)) (node (node (lf 9731956877) (lf 1135020364855738446) (lf 9731956877) (lf 9731956877)) (node (lf 16577454231) (lf 9298122895628379537484) (lf 16577454231) (lf 16577454231)) (node (lf 1810643) (lf 96766553096206) (lf 1810643) (lf 1810643)) (lf 136905641238745)) (node (node (lf 156132396138508) (lf 1135033558995271782) (lf 156132396138508) (lf 156132396138508)) (node (lf 13624713411) (lf 1080989262411497556) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 114359276273686) (lf 134705543946405) (lf 134705543946405)) (lf 3178789)) (node (node (lf 12416524453) (lf 9150611975841031946284) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 9372063014101892137072) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 101166881374256) (lf 1958115) (lf 1958115)) (lf 3318163))) (node (node (node (lf 1253511) (lf 98961684070407) (lf 1253511) (lf 1253511)) (node (lf 3959840803) (lf 1135009369000935482) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 7969660049559096819724) (lf 48933972254741) (lf 48933972254741)) (lf 2023603)) (node (node (lf 14161191059) (lf 138546787287047) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 9371981929517390020684) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 84672327663636) (lf 8389369941) (lf 8389369941)) (lf 1711436586065756252)) (node (node (lf 123156108083344) (lf 1144052852877934716) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026932878448541828) (lf 8855446079352376918102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 8117504225823265783834) (lf 135805726941383) (lf 135805726941383)) (lf 3473717)) (node (node (lf 12550758563) (lf 9150422829054728552500) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 1022431474689376278) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 120958627840056) (lf 8389500973) (lf 8389500973)) (lf 3359083))) (node (node (node (lf 9597722763) (lf 927843786745823290) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530132) (lf 9150611983537613340730) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384919) (lf 96766418878476) (lf 14564384919) (lf 14564384919)) (lf 16980582645)) (node (node (lf 1237015) (lf 1026943869269082208) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 8412724217184495861838) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (lf 14093884496544902529086)) (node (node (lf 99517413499043) (lf 8412634126500250615852) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 9372062999808240975958) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 114361827065936) (lf 66527500738633) (lf 66527500738633)) (lf 3547567)) (node (node (lf 97318390243469) (lf 1035926877187506228) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448463) (lf 124809335013468) (lf 14027448463) (lf 14027448463)) (node (lf 7584211023) (lf 107764890763326) (lf 7584211023) (lf 7584211023)) (lf 3408249)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 16040468623) (lf 9150620987438333214772) (lf 16040468623) (lf 16040468623)) (node (lf 132505178595529) (lf 12348842040) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074449)) (node (node (lf 1171471) (lf 1117004866834595916) (lf 1171471) (lf 1171471)) (node (lf 12416606375) (lf 1008918473160163404) (lf 12416606375) (lf 12416606375)) (node (lf 103972048137830297449857048) (lf 720660612304289806) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2089207)) (node (node (lf 14563942553) (lf 1135032459483644004) (lf 14563942553) (lf 14563942553)) (node (lf 1564859) (lf 1026938369496236116) (lf 1564859) (lf 1564859)) (node (lf 1892579) (lf 127553281785876) (lf 1892579) (lf 1892579)) (lf 3277077)) (node (node (lf 7046766631) (lf 8855401020266358947884) (lf 7046766631) (lf 7046766631)) (node (lf 5167996995) (lf 9298240002412830916708) (lf 5167996995) (lf 5167996995)) (node (lf 893003) (lf 14765260892) (lf 893003) (lf 893003)) (lf 3391829))) (node (node (node (lf 581639) (lf 1035922481221517356) (lf 581639) (lf 581639)) (node (lf 7583703057) (lf 9371864826031473524794) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 15235416144) (lf 5839167571) (lf 5839167571)) (lf 974947)) (node (node (lf 10805715085) (lf 123154228576340) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287270038) (lf 8855446073854818779212) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1728667) (lf 107761669537806) (lf 1728667) (lf 1728667)) (lf 1121531563521933528)) (node (node (lf 156136825323532) (lf 1117024658043895920) (lf 156136825323532) (lf 156136825323532)) (node (lf 8338874188302428700867) (lf 1080990361923141716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 828750302701617178) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211559)) (node (node (lf 15637881001) (lf 9298194935630231552044) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 124807187365900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 108863462883376) (lf 1859755) (lf 1859755)) (lf 3473761))) (node (node (node (lf 1253509) (lf 1026919677798285319) (lf 1253509) (lf 1253509)) (node (lf 12148170915) (lf 8855401027962940342330) (lf 12148170915) (lf 12148170915)) (node (lf 102762974708232082422267924) (lf 82472767504396) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1108019663920054450)) (node (node (lf 12013756563) (lf 139646433132551) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9298276018015710412876) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 103364831641620) (lf 16980353229) (lf 16980353229)) (lf 139104664395965)) (node (node (lf 123156108083344) (lf 8412526040109193527340) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687948871) (lf 8486529212276024311894) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 127553684439066) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359035)) (node (node (lf 24741897609229) (lf 7896125296833490157620) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 124805308432410) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 12752224318) (lf 16175177933) (lf 16175177933)) (lf 3375473))) (node (node (node (lf 10403045515) (lf 1035930177937129530) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447589) (lf 9150620990736868098106) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 12617613324) (lf 14430036119) (lf 14430036119)) (lf 16980549813)) (node (node (lf 963853893275631750) (lf 1135030260326170720) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855786745484361882) (lf 9298167932724164952142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556802128) (lf 8560117993903508357140) (lf 193520556802128) (lf 193520556802128)) (lf 3162371)) (node (node (lf 6641602578041397330052) (lf 9298077842039919706156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 9298185957018279116896) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 1540256) (lf 136905372803303) (lf 136905372803303)) (lf 3162439)) (node (node (lf 130304007577741) (lf 1144013269855010868) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165199) (lf 124807187562532) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 7969885260326791331908) (lf 16175194343) (lf 16175194343)) (lf 3506553))))) (node (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 8707655931444491223180) (lf 8412724202890844700724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 1022435873809694758) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 118760409858116) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167521805) (lf 927853682484691020) (lf 5167521805) (lf 5167521805)) (node (lf 103915996881045) (lf 9372026955618059157562) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 108861046964236) (lf 66526426882133) (lf 66526426882133)) (lf 8121147495)) (node (node (lf 3825410069) (lf 1144037459715145824) (lf 3825410069) (lf 3825410069)) (node (lf 103916332548268) (lf 8855473096552094679118) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101304993) (lf 990895282047385620) (lf 15101304993) (lf 15101304993)) (lf 3383707)) (node (node (lf 1324080283297005574) (lf 8412643133699505373228) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14027399367) (lf 9371981940512506298464) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 936856485370658884) (lf 136905372803273) (lf 136905372803273)) (lf 3375437))) (node (node (node (lf 106501) (lf 918828890909671468) (lf 106501) (lf 106501)) (node (lf 16040583311) (lf 9298276004821570879540) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353741) (lf 127558584074344) (lf 132506252353741) (lf 132506252353741)) (lf 132507057660081)) (node (node (lf 1187857) (lf 1008919575289135182) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 1135019264605585484) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930329) (lf 972865489972428814) (lf 136904298930329) (lf 136904298930329)) (lf 66527500640313)) (node (node (lf 12550627475) (lf 1080990363332509798) (lf 12550627475) (lf 12550627475)) (node (lf 175926021652528) (lf 1026943867054456916) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280644) (lf 936836693490270230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326231)) (node (node (lf 7046832169) (lf 8486511174787770613804) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 9150666050922397696102) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 101166076067876) (lf 811051) (lf 811051)) (lf 3424599))) (node (node (node (lf 204817) (lf 1144008872412823596) (lf 204817) (lf 204817)) (node (lf 16174686377) (lf 9298086856935755857978) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369477) (lf 15235514460) (lf 48933972369477) (lf 48933972369477)) (lf 111830139851395718072385586)) (node (node (lf 14027202705) (lf 126452897726548) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 8855464088253328293964) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 118756785979406) (lf 68725987057749) (lf 68725987057749)) (lf 1121530463204868280)) (node (node (lf 1288063580033433614) (lf 1135043454465704056) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 55531042054213) (lf 1135039055815114836) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 990879889287249946) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457325)) (node (node (lf 1417387) (lf 9372062976718496792620) (lf 1417387) (lf 1417387)) (node (lf 114912724082829) (lf 1022431474152505358) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 12617973816) (lf 8389533805) (lf 8389533805)) (lf 3424613))) (node (node (node (lf 1646737) (lf 1116991672560844852) (lf 1646737) (lf 1646737)) (node (lf 12550824099) (lf 8486511182484352008250) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 891800696545394700) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121131061)) (node (node (lf 5704687637) (lf 1080981567239487574) (lf 5704687637) (lf 5704687637)) (node (lf 105016045559987) (lf 1080977167783460942) (lf 105016045559987) (lf 105016045559987)) (node (lf 2089185) (lf 972865490375082004) (lf 2089185) (lf 2089185)) (lf 139104060407996)) (node (node (lf 12013838499) (lf 8412553061706957799468) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 9150621006130030886998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 828759099197292592) (lf 57731273498697) (lf 57731273498697)) (lf 3522875)) (node (node (lf 97318390292645) (lf 9371864822732938641460) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551622) (lf 124806919094328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484301) (lf 13289095238) (lf 16980484301) (lf 16980484301)) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 12819243179) (lf 9298167918430513791028) (lf 12819243179) (lf 12819243179)) (node (lf 62128917192781) (lf 1022424879364341808) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958095) (lf 127556637229126) (lf 1958095) (lf 1958095))) (node (node (lf 112711552835723) (lf 1008918475777507404) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 927853679062138956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 120955675049996) (lf 53332287332377) (lf 53332287332377)) (lf 7986798679)) (node (node (lf 10805780631) (lf 1080989263955099748) (lf 10805780631) (lf 10805780631)) (node (lf 1135011022429913260) (lf 9150666037728258162766) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890961569) (lf 8117450179329202356244) (lf 123709890961569) (lf 123709890961569)) (lf 3260681)) (node (node (lf 15503515811) (lf 1035922479140995116) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 9298276029010826690656) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 990900780410830918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975))) (node (node (node (lf 1155205) (lf 94563637493767) (lf 1155205) (lf 1155205)) (node (lf 1071961176731369614) (lf 918836584202731578) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855446076609906966728) (lf 1022431477910601798) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8892402629997261095088)) (node (node (lf 3288473613) (lf 1035941173053407310) (lf 3288473613) (lf 3288473613)) (node (lf 12013854871) (lf 8486466156383682871372) (lf 12013854871) (lf 12013854871)) (node (lf 1117012018962432152) (lf 91268994875406) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 13872496542763149099064)) (node (node (lf 6241345557) (lf 1135033558256893957) (lf 6241345557) (lf 6241345557)) (node (lf 1597507) (lf 1135030259721961556) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 96767089967126) (lf 134705812644037) (lf 134705812644037)) (lf 3490077)) (node (node (lf 12416524455) (lf 9371954890327439704108) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 9372063008604333998182) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 101166210285606) (lf 1941731) (lf 1941731)) (lf 3227993))) (node (node (node (lf 79791760605869320014184452) (lf 927840488210939956) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1080961228892078224) (lf 1035930175722389562) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 46734814781461) (lf 8117206980551277395980) (lf 46734814781461) (lf 46734814781461)) (lf 2007219)) (node (node (lf 10134659219) (lf 136348502523988) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 8855473095452583051340) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 82473304375316) (lf 8389402717) (lf 8389402717)) (lf 2072701)) (node (node (lf 157234323701774) (lf 1144050653250650119) (lf 157234323701774) (lf 157234323701774)) (node (lf 918844288368394372) (lf 1144052852273938516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 12617728026) (lf 131407277777063) (lf 131407277777063)) (lf 3375413)) (node (node (lf 1400995) (lf 8264979113515059462196) (lf 1400995) (lf 1400995)) (node (lf 121510062301325) (lf 15234924564) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 114361557975096) (lf 7315693645) (lf 7315693645)) (lf 3408231))) (node (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 29140480991253) (lf 9371954898024021098554) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 10738565132) (lf 119311441748119) (lf 119311441748119)) (lf 7852564565)) (node (node (lf 810731505810817156) (lf 1135024762902249558) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399583387) (lf 9150548944137946316878) (lf 103916399583387) (lf 103916399583387)) (node (lf 2089167) (lf 846766899831537684) (lf 2089167) (lf 2089167)) (lf 14093884496544902529086)) (node (node (lf 55528894341157) (lf 918828887621337132) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 9298239994716249522262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 972878685319921720) (lf 66527500755017) (lf 66527500755017)) (lf 3440961)) (node (node (lf 95119232770189) (lf 963869282075836468) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 124807858618438) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 14497054808) (lf 1957999) (lf 1957999)) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 16040468647) (lf 9150611980239078457396) (lf 16040468647) (lf 16040468647)) (node (lf 101553901283135817486237712) (lf 1044959919931719728) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 127557845188696) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046280383705464964) (lf 1080976069681348684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857884217955877012) (lf 9298086866831360507980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 720658413281001486) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2040055)) (node (node (lf 12416393365) (lf 1135032458745249797) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 9372062995410194464846) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 118757188632596) (lf 827491) (lf 827491)) (lf 3244301)) (node (node (lf 2751782949) (lf 1144008871808499756) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 9298194966416557129828) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 990910676015480920) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 122887) (lf 1026915281966759980) (lf 122887) (lf 122887)) (node (lf 3288702993) (lf 8486421110491804434490) (lf 3288702993) (lf 3288702993)) (node (lf 8855446076609906933904) (lf 15235334214) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974965)) (node (node (lf 10805715087) (lf 1144027563506122759) (lf 10805715087) (lf 10805715087)) (node (lf 16577257623) (lf 9371909871923351961676) (lf 16577257623) (lf 16577257623)) (node (lf 1810635) (lf 101164599672846) (lf 1810635) (lf 1810635)) (lf 136905641238713)) (node (node (lf 156136825372692) (lf 1144040758115811430) (lf 156136825372692) (lf 156136825372692)) (node (lf 14161584323) (lf 1117018059967332436) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 120956346138646) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)) (node (node (lf 15637749925) (lf 9298185928430976794668) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 9372081028500401651824) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 12617908272) (lf 1958091) (lf 1958091)) (lf 3375457))) (node (node (node (lf 1384583) (lf 98965106884660) (lf 1384583) (lf 1384583)) (node (lf 3959840787) (lf 1144016568389894202) (lf 3959840787) (lf 3959840787)) (node (lf 51132995510293) (lf 8117234002149041668108) (lf 51132995510293) (lf 51132995510293)) (lf 1859795)) (node (node (lf 10403111059) (lf 138547525812308) (lf 10403111059) (lf 10403111059)) (node (lf 136901614280873) (lf 9150666036628746534988) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369933) (lf 738678309751390228) (lf 8389369933) (lf 8389369933)) (lf 1711436586065690716)) (node (node (lf 15033704600) (lf 7527082324569524437036) (lf 15033704600) (lf 15033704600)) (node (lf 1026932878649892996) (lf 9150593984532266614870) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805189808295) (lf 114359544709146) (lf 135805189808295) (lf 135805189808295)) (lf 3506485)) (node (node (lf 12550758539) (lf 9371783757939645825076) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1022438071759241238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 127555697705016) (lf 7315497005) (lf 7315497005)) (lf 3391851))) (node (node (node (lf 10403029131) (lf 102263507550266) (lf 10403029131) (lf 10403029131)) (node (lf 11363716796102272647188) (lf 9298185936127558189114) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441649815) (lf 101164465455116) (lf 119311441649815) (lf 119311441649815)) (lf 16712114405)) (node (node (lf 10256777027746147745798) (lf 1026943869403299936) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855787295844221082) (lf 8486511193479468286030) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555800657) (lf 7231952420594004721684) (lf 53332555800657) (lf 53332555800657)) (lf 17114783935)) (node (node (lf 125905692565667) (lf 8486421102795223040044) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 9372081014206750490710) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 118759873577048) (lf 66527500738601) (lf 66527500738601)) (lf 3195205)) (node (node (lf 130304007577765) (lf 1080962874132299828) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 127558583844968) (lf 13893198023) (lf 13893198023)) (node (lf 8523735143) (lf 114361960628286) (lf 8523735143) (lf 8523735143)) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 12819194023) (lf 9371981916323250487348) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353743) (lf 15235219512) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074417)) (node (node (lf 9961593089371192508422) (lf 1135019265209892940) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416606359) (lf 1026932871938080844) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930391) (lf 792721504877281294) (lf 136904298930391) (lf 136904298930391)) (lf 16577781975)) (node (node (lf 14564139161) (lf 1144039658134208517) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 1080981565829988436) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 720660612841160726) (lf 1859779) (lf 1859779)) (lf 3326229)) (node (node (lf 3288670245) (lf 9150548925446248644652) (lf 3288670245) (lf 3288670245)) (node (lf 12175202411205714526218) (lf 9372026978707803340900) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 892971) (lf 15570567272) (lf 892971) (lf 892971)) (lf 3424597))) (node (node (node (lf 1171591) (lf 1080958477495304236) (lf 1171591) (lf 1171591)) (node (lf 11216124826914660876304) (lf 8265069188806141919290) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761491) (lf 1022438076188426328) (lf 1761491) (lf 1761491)) (lf 974931)) (node (node (lf 11879456909) (lf 123154362794068) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675349635222) (lf 9150593979034708475980) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1663131) (lf 108861181181966) (lf 1663131) (lf 1663131)) (lf 1121531563521933496)) (node (node (lf 1812127759) (lf 1135039056419192944) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 1117019159478976596) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 855771900465889306) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863)) (node (node (lf 1400875) (lf 9371981911925203976236) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1022431474018287628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1663147) (lf 114361021104176) (lf 1663147) (lf 1663147)) (lf 3490145))) (node (node (node (lf 1384581) (lf 1035926879268028468) (lf 1384581) (lf 1384581)) (node (lf 12148170899) (lf 9150548933142830039098) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 846761401736445964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007157)) (node (node (lf 14161240211) (lf 139647037456468) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 9372062994310682837068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103322218701) (lf 855771900063236116) (lf 139103322218701) (lf 139103322218701)) (lf 139104127525053)) (node (node (lf 2617548835) (lf 9150395803058917769260) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 9150611998930776129622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 792723705108496420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803)) (node (node (lf 26941055082509) (lf 8265060178308352278580) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1022413882771505178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 972885284268736580) (lf 16175177901) (lf 16175177901)) (lf 3408241))) (node (node (node (lf 13624270987) (lf 1080966174076698682) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 9298194943326812946490) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 104463000387596) (lf 135804116066455) (lf 135804116066455)) (lf 16443547829)) (node (node (lf 1253401) (lf 1135030260460388448) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 9371954909019137376334) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556769360) (lf 101165002326036) (lf 193520556769360) (lf 193520556769360)) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 9371864818334892130348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 9371972933313251541088) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 936853186835775550) (lf 132506789404841) (lf 132506789404841)) (lf 3211591)) (node (node (lf 103915460010125) (lf 8265105214304626065460) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 1022424878559035428) (lf 16040714383) (lf 16040714383)) (node (lf 17114734831) (lf 8117459212916736180292) (lf 17114734831) (lf 17114734831)) (lf 3539321))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 8486511179185817124916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434569) (lf 1022438072832983078) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958119) (lf 120959433146436) (lf 1958119) (lf 1958119))) (node (node (lf 5167751181) (lf 112159112200268) (lf 5167751181) (lf 5167751181)) (node (lf 134702859460773) (lf 9298276008120105762874) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769431) (lf 114358605185036) (lf 66526963769431) (lf 66526963769431)) (lf 8121147479)) (node (node (lf 5972893717) (lf 1035953267547095140) (lf 5972893717) (lf 5972893717)) (node (lf 1135011022429913260) (lf 9150621001731984375886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272273) (lf 1044938477575929876) (lf 15101272273) (lf 15101272273)) (lf 3178761)) (node (node (lf 10847144904496058220550) (lf 963864884029325356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 9150666047623862812768) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 990899680899203140) (lf 136905372803241) (lf 136905372803241)) (lf 3440973))) (node (node (node (lf 172037) (lf 927836090164428844) (lf 172037) (lf 172037)) (node (lf 855780697633505422) (lf 9372062981116543303732) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085556881) (lf 1859772) (lf 123709085556881) (lf 123709085556881)) (lf 132506789224625)) (node (node (lf 1140973581) (lf 1026933973664432206) (lf 1140973581) (lf 1140973581)) (node (lf 16577405079) (lf 1144026463994544204) (lf 16577405079) (lf 16577405079)) (node (lf 1117015867454570696) (lf 990879888481943566) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872496543863466164312)) (node (node (lf 12550627467) (lf 1080990363466727526) (lf 12550627467) (lf 12550627467)) (node (lf 21475344440) (lf 1035951066443415636) (lf 21475344440) (lf 21475344440)) (node (lf 107598678076773038304280612) (lf 972865490509299734) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375389)) (node (node (lf 7046897705) (lf 8855446056262632734764) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 9298240003512342544486) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 12617809956) (lf 614443) (lf 614443)) (lf 3473751))) (node (node (node (lf 335889) (lf 837768495663366196) (lf 335889) (lf 335889)) (node (lf 16174686353) (lf 9371873833230728282170) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 15571116136) (lf 48933972369429) (lf 48933972369429)) (lf 2023669)) (node (node (lf 7674638256168252850316) (lf 131950321729620) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9150611993433217990732) (lf 8120639529) (lf 8120639529)) (node (lf 6510321749) (lf 120955809267726) (lf 6510321749) (lf 6510321749)) (lf 1024123)) (node (node (lf 157231907782670) (lf 1135043454599921784) (lf 157231907782670) (lf 157231907782670)) (node (lf 55531042086981) (lf 1144046255204073556) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 10738679834) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569)) (node (node (lf 11611234467) (lf 9372080991117006307372) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 15234875406) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 7969876246530466807864) (lf 7584194637) (lf 7584194637)) (lf 3457381))) (node (node (node (lf 1384601) (lf 1116991671687872519) (lf 1384601) (lf 1384601)) (node (lf 12550824083) (lf 8855446063959214129210) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 936836692819181580) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8389566565)) (node (node (lf 83418980840614172431630340) (lf 1080981567373705302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559979) (lf 1117005965339295822) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101255887) (lf 990879888884596756) (lf 15101255887) (lf 15101255887)) (lf 1139544861982818492)) (node (node (lf 8338730055520019054755) (lf 8486340038001930223660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9298194958719975735382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 936845490254381104) (lf 57731273498665) (lf 57731273498665)) (lf 3350935)) (node (node (lf 103915728511147) (lf 8265069185507607035956) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364581849158054887438) (lf 15235252384) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 972891881338503248) (lf 16980484269) (lf 16980484269)) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 11879669903) (lf 9371954894725486215220) (lf 11879669903) (lf 11879669903)) (node (lf 62127843418129) (lf 1022425978875985968) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 120960238452816) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 1026932874152804428) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 7896134317226884448332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 127552744914956) (lf 66526426865737) (lf 66526426865737)) (lf 17114800375)) (node (node (lf 12416393367) (lf 1117018060839911524) (lf 12416393367) (lf 12416393367)) (node (lf 138551150149804) (lf 9298239990318203011150) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709890896033) (lf 107762072190996) (lf 123709890896033) (lf 123709890896033)) (lf 3293449)) (node (node (lf 15503515811) (lf 1080958476085788716) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 9372063005305799114848) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 13288865862) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359))) (node (node (node (lf 1220741) (lf 963864887183458348) (lf 1220741) (lf 1220741)) (node (lf 1071961176731336846) (lf 7896125300132025040954) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8265082710607389065360) (lf 1022435875957178438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1085498367919390896)) (node (node (lf 5435957261) (lf 1117005966212005966) (lf 5435957261) (lf 5435957261)) (node (lf 12819161239) (lf 8855401037858544992332) (lf 12819161239) (lf 12819161239)) (node (lf 9150593986187843141784) (lf 846773496498749454) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905775456473)) (node (node (lf 6241345549) (lf 1135033558861054054) (lf 6241345549) (lf 6241345549)) (node (lf 4765294659) (lf 1144037459110920276) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 990895282181603350) (lf 134705812644005) (lf 134705812644005)) (lf 3359007)) (node (node (lf 15637749927) (lf 8486529189186280128556) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 9372081023002843512934) (lf 1663115) (lf 1663115)) (node (lf 1941707) (lf 12617826342) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 1106053) (lf 98961684070405) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 1080966172667183162) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 720657313635139596) (lf 51133264076869) (lf 51133264076869)) (lf 2023651)) (node (node (lf 10403094675) (lf 138546787287045) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 9150621000632472748108) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556749) (lf 720660612706942996) (lf 68725718556749) (lf 68725718556749)) (lf 14020088513050675347548)) (node (node (lf 1288063580033433614) (lf 1144050653854679160) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8412634141899923931268) (lf 8412724221582542372950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 8117450182627737239578) (lf 135805324288167) (lf 135805324288167)) (lf 3391797)) (node (node (lf 1532075) (lf 8486340042399976734772) (lf 1532075) (lf 1532075)) (node (lf 130306155323533) (lf 124805308399638) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 8117540271112959230008) (lf 7315693613) (lf 7315693613)) (lf 3424615))) (node (node (node (lf 1138699) (lf 1144013270459334708) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 8486529196882861523002) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384967) (lf 90169349013516) (lf 14564384967) (lf 14564384967)) (lf 7852564533)) (node (node (lf 98966046916740) (lf 1144031962022789206) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276715) (lf 9298122896727891165262) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114521807) (lf 90169885884436) (lf 17114521807) (lf 17114521807)) (lf 1720444884832141374)) (node (node (lf 88253503491431971867082756) (lf 7896125292435443646508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 9372026971011221946454) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 12349341752) (lf 66528037642341) (lf 66528037642341)) (lf 3506497)) (node (node (lf 103915460059277) (lf 1008905279020630068) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 124808529707088) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 14765490268) (lf 7584211047) (lf 7584211047)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 12819243151) (lf 9371972909123995729972) (lf 12819243151) (lf 12819243151)) (node (lf 101553901350691461164236816) (lf 15235153968) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 127558113624156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918828891447050372) (lf 1080976069815566412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 9371873843126332932172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048106303450790821912) (lf 7305586271203111387150) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17114783975)) (node (node (lf 14563877013) (lf 1135032459349426276) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 9372081009808703979598) (lf 1040447) (lf 1040447)) (node (lf 843875) (lf 8560280123490093989908) (lf 843875) (lf 843875)) (lf 3162383)) (node (node (lf 3288670247) (lf 8265105209906579554348) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 9371981942711529554020) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 14496825432) (lf 893027) (lf 893027)) (lf 3260753))) (node (node (node (lf 188423) (lf 1026915279751708679) (lf 188423) (lf 188423)) (node (lf 7583703085) (lf 8855355991966666555450) (lf 7583703085) (lf 7583703085)) (node (lf 8855446076609772716176) (lf 1022435876628267088) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 958547)) (node (node (lf 11879456911) (lf 1144027564110495822) (lf 11879456911) (lf 11879456911)) (node (lf 855785096216887446) (lf 8412724216084984234060) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810587) (lf 12617629710) (lf 1810587) (lf 1810587)) (lf 136905641107641)) (node (node (lf 156136825372684) (lf 1144040757645852679) (lf 156136825372684) (lf 156136825372684)) (node (lf 13624729795) (lf 1135032458745249876) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 127553416003606) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861)) (node (node (lf 12416589993) (lf 9371972904725949218860) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 9372081032898448162936) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 104465416306736) (lf 1958059) (lf 1958059)) (lf 3408225))) (node (node (node (lf 1646727) (lf 1008905281637974068) (lf 1646727) (lf 1646727)) (node (lf 1482931) (lf 8265105217603160948794) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400632900) (lf 81373255860236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1859763)) (node (node (lf 12013723795) (lf 139646433132549) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280857) (lf 9298239989218691383372) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305037) (lf 792721505279934484) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347548)) (node (node (lf 15033704592) (lf 810742496564248620) (lf 15033704592) (lf 15033704592)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 118757591285786) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)) (node (node (lf 1417261) (lf 7600977391653600460852) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1044959918186889238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177957) (lf 972881985733853246) (lf 16175177957) (lf 16175177957)) (lf 3457387))) (node (node (node (lf 11476770955) (lf 1026922978548154426) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995749) (lf 9371972912422530613306) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134423) (lf 972880883000999948) (lf 14430134423) (lf 14430134423)) (lf 16712114357)) (node (node (lf 14429659287) (lf 1080987064931844192) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844155546) (lf 8855446074954330406990) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1585320401323098192) (lf 7969822183543728963604) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17114718399)) (node (node (lf 125906229436579) (lf 8855355984270085161004) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 8486529217773582450784) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 120958896832604) (lf 132506789404901) (lf 132506789404901)) (lf 3260741)) (node (node (lf 103915728511117) (lf 1116991671688134708) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197967) (lf 1859744) (lf 13893197967) (lf 13893197967)) (node (lf 7449927759) (lf 120959030493246) (lf 7449927759) (lf 7449927759)) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 810742499852582956) (lf 1597587) (lf 1597587)) (node (lf 12819193999) (lf 9150666023434607001652) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573265) (lf 124807321976894) (lf 123709085573265) (lf 123709085573265)) (lf 132507191877809)) (node (node (lf 9731956875) (lf 1144026464464650316) (lf 9731956875) (lf 9731956875)) (node (lf 12819308711) (lf 1035940071327039564) (lf 12819308711) (lf 12819308711)) (node (lf 136903762043081) (lf 855771899660582926) (lf 136903762043081) (lf 136903762043081)) (lf 2023655)) (node (node (lf 1269787) (lf 1144039658604183652) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1117010363385823316) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 828750302433181718) (lf 1859747) (lf 1859747)) (lf 3162391)) (node (node (lf 3825541157) (lf 9298122878036193493036) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 9298276031209849946212) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 8117360116132747804708) (lf 909411) (lf 909411)) (lf 3473749))) (node (node (node (lf 1237127) (lf 1116987274514333740) (lf 1237127) (lf 1237127)) (node (lf 11879686313) (lf 8486430117691059191866) (lf 11879686313) (lf 11879686313)) (node (lf 1728707) (lf 1044959922616074328) (lf 1728707) (lf 1728707)) (lf 974899)) (node (node (lf 14026940557) (lf 125353251864660) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287171734) (lf 9298167931624653324364) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 120960373571738) (lf 8117504219226196017166) (lf 120960373571738) (lf 120960373571738)) (lf 1121531563521802424)) (node (node (lf 4228079639) (lf 1135039056553410672) (lf 4228079639) (lf 4228079639)) (node (lf 55530505150531) (lf 1135033558256894036) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 882793498230161434) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 3959791659) (lf 9150666019036560490540) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 15234859020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986468854513834) (lf 118759067680816) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3514795))) (node (node (node (lf 1646725) (lf 1035926879402246196) (lf 1646725) (lf 1646725)) (node (lf 1532083) (lf 9298122885732774887482) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 84671790792716) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 7748434236364146507923) (lf 1026938371845161046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 9372081008709192351820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553499295948) (lf 882793497827508244) (lf 138553499295948) (lf 138553499295948)) (lf 139104597410012)) (node (node (lf 2885984291) (lf 7527109346167288709164) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 9298185951520720978006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 828752502127525924) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 11068532859376786292772) (lf 8412634130898297126964) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 124805576917028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 990899682778251332) (lf 16980484325) (lf 16980484325)) (lf 3457393))) (node (node (node (lf 11476885643) (lf 1116994971095728186) (lf 11476885643) (lf 11476885643)) (node (lf 134702859493557) (lf 9371981919621785370682) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076770979996205891734) (lf 7969876222341210996748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1135043461982748852)) (node (node (lf 1677910037) (lf 1144037459110920197) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021045) (lf 9150611994532729618510) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401323098192) (lf 855787293226024980) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3449251)) (node (node (lf 8412526037914533249156) (lf 927836086876094508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 8855473106447699329120) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803301) (lf 972881983854805054) (lf 136905372803301) (lf 136905372803301)) (lf 3293511)) (node (node (lf 130304812884133) (lf 8412679166894570913844) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 1044959919126413348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 108864805060676) (lf 16175194319) (lf 16175194319)) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 8855446060660679245876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 1044959919260631078) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 118760544075846) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 112159246417996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702859460757) (lf 9372062984415078187066) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287332425) (lf 8117540246923703418892) (lf 53332287332425) (lf 53332287332425)) (lf 8523800679)) (node (node (lf 5973155865) (lf 1035953267681312868) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 9298194954321929224270) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272225) (lf 12617678868) (lf 15101272225) (lf 15101272225)) (lf 3211529)) (node (node (lf 1384615) (lf 1008900880974118956) (lf 1384615) (lf 1384615)) (node (lf 15638012103) (lf 9298240000213807661152) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 13154648132) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457357))) (node (node (node (lf 303109) (lf 94563637493765) (lf 303109) (lf 303109)) (node (lf 1071961176731369638) (lf 9372080995515052818484) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353737) (lf 15235268670) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587536)) (node (node (lf 3288473615) (lf 1026933973798649934) (lf 3288473615) (lf 3288473615)) (node (lf 12819259559) (lf 8265105227498765598796) (lf 12819259559) (lf 12819259559)) (node (lf 1008925627905540248) (lf 10738581518) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 13872496543863466164280)) (node (node (lf 102264984453258) (lf 1117019160351539302) (lf 102264984453258) (lf 102264984453258)) (node (lf 21475344432) (lf 1080987063388209236) (lf 21475344432) (lf 21475344432)) (node (lf 107598678058756990325784612) (lf 990879889018814486) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391773)) (node (node (lf 11342766245) (lf 9150593961442522431532) (lf 11342766245) (lf 11342766245)) (node (lf 1695947) (lf 9372026979807314968678) (lf 1695947) (lf 1695947)) (node (lf 109412288176133264657432618) (lf 120957285662756) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841))) (node (node (node (lf 598033) (lf 918833288956182580) (lf 598033) (lf 598033)) (node (lf 132503030833321) (lf 1008908577555513402) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132995625029) (lf 720654015100207116) (lf 51132995625029) (lf 51132995625029)) (lf 2007267)) (node (node (lf 1543675923) (lf 136348368306260) (lf 1543675923) (lf 1543675923)) (node (lf 8120639513) (lf 9298185946023162839116) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057741) (lf 127552879132686) (lf 68725987057741) (lf 68725987057741)) (lf 1040507)) (node (node (lf 157234323734550) (lf 1144050653250650117) (lf 157234323734550) (lf 157234323734550)) (node (lf 97926090784102505085681668) (lf 1135043453861691476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 96767358402586) (lf 135805726957799) (lf 135805726957799)) (lf 3244337)) (node (node (lf 12550774955) (lf 7527109350565335220276) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 124805308383252) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194605) (lf 8117450199120411656248) (lf 7584194605) (lf 7584194605)) (lf 3506533))) (node (node (node (lf 1646745) (lf 1135006071070359604) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 9150593969139103825978) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 990879888347725836) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566549)) (node (node (lf 810731505810817156) (lf 1135024762163740677) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 1135020364117213262) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761487) (lf 1044923084413141012) (lf 1761487) (lf 1761487)) (lf 2089087)) (node (node (lf 1351717) (lf 8855274919476792344620) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9371981935014948159574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 990888685782925360) (lf 66528037642343) (lf 66528037642343)) (lf 3375425)) (node (node (lf 97318390292621) (lf 8855364995867386429492) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 124807321747518) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 13960183888) (lf 15906480301) (lf 15906480301)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 12819243175) (lf 8486529193584326639668) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192777) (lf 1022431476434206768) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774698310208405636) (lf 1035940073407561804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 8265069198701746569292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 720657313769357326) (lf 66526426865689) (lf 66526426865689)) (lf 16712130791)) (node (node (lf 14563877015) (lf 1117018059967332359) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 9372026966613175435342) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 8117504222524730900500) (lf 123709622460577) (lf 123709622460577)) (lf 3326217)) (node (node (lf 1892519) (lf 1116987273641623596) (lf 1892519) (lf 1892519)) (node (lf 14564335817) (lf 9372081019704308629600) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579047833768) (lf 990906277968969808) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490127))) (node (node (node (lf 1351813) (lf 1008900883457245228) (lf 1351813) (lf 1351813)) (node (lf 1071961176328683662) (lf 8265060181606887161914) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8855378520966094717072) (lf 1022438074980466758) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1085498367650955440)) (node (node (lf 5436219409) (lf 1135020364721520718) (lf 5436219409) (lf 5436219409)) (node (lf 16577454247) (lf 9150548943038434689100) (lf 16577454247) (lf 16577454247)) (node (lf 1117015867454455960) (lf 7674638246268285353998) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 136905775456441)) (node (node (lf 6241296397) (lf 1135033558256893959) (lf 6241296397) (lf 6241296397)) (node (lf 13356277955) (lf 1035953265466703956) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 12617695254) (lf 128108474179749) (lf 128108474179749)) (lf 3490079)) (node (node (lf 11879653541) (lf 8855464070661142249516) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 8117396151526836600880) (lf 1941675) (lf 1941675)) (lf 3342681))) (node (node (node (lf 1187975) (lf 98964972666932) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1116994970223018042) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076821) (lf 846758103201513484) (lf 51133264076821) (lf 51133264076821)) (lf 2023635)) (node (node (lf 12013707411) (lf 138547391594580) (lf 12013707411) (lf 12013707411)) (node (lf 16711622825) (lf 9298194953222417596492) (lf 16711622825) (lf 16711622825)) (node (lf 6241820749) (lf 846761402273316884) (lf 6241820749) (lf 6241820749)) (lf 1711436586065756268)) (node (node (lf 10805772432) (lf 1144052852743716988) (lf 10805772432) (lf 10805772432)) (node (lf 1026930679425286276) (lf 8486511197877514797142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 107762474844186) (lf 128108608413863) (lf 128108608413863)) (lf 3424565)) (node (node (lf 1400971) (lf 8855274923874838855732) (lf 1400971) (lf 1400971)) (node (lf 121509793800333) (lf 1022413882503069718) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 118759604551736) (lf 8389501005) (lf 8389501005)) (lf 3457383))) (node (node (node (lf 1006739467) (lf 918836587491065914) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741530148) (lf 8855464078357723643962) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16577667287) (lf 846773496364531724) (lf 16577667287) (lf 16577667287)) (lf 7852433461)) (node (node (lf 98966248267908) (lf 1144031961552699399) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911211163) (lf 9371909873022863589454) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010866382) (lf 91269397528596) (lf 139653010866382) (lf 139653010866382)) (lf 1720444884832075838)) (node (node (lf 88255274414894044227608580) (lf 8265060173910305767468) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 9298276023513268551766) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 104466222415934) (lf 62129454227529) (lf 62129454227529)) (lf 3522881)) (node (node (lf 103915728511141) (lf 1026919677798547508) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 124809066578008) (lf 16040730831) (lf 16040730831)) (node (lf 8523751535) (lf 15570796648) (lf 8523751535) (lf 8523751535)) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 16040583345) (lf 8855473082258443518004) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595533) (lf 124807187726392) (lf 132505178595533) (lf 132505178595533)) (lf 13577312604388730732592)) (node (node (lf 918828891648401540) (lf 1117004866700378188) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819308723) (lf 963882476215369804) (lf 12819308723) (lf 12819308723)) (node (lf 103972048137830297584074776) (lf 82472901722126) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114783959)) (node (node (lf 12416458905) (lf 1135032458745249799) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 1008923970718318676) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 120956211920916) (lf 1876195) (lf 1876195)) (lf 3195157)) (node (node (lf 3825541159) (lf 8412679162496524402732) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 9150666049822886068324) (lf 5302231115) (lf 5302231115)) (node (lf 1007725) (lf 1044956070567280732) (lf 1007725) (lf 1007725)) (lf 3342673))) (node (node (node (lf 319495) (lf 1026915282100977708) (lf 319495) (lf 319495)) (node (lf 7583703081) (lf 9150503897146556252218) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 1022438075651555408) (lf 1728595) (lf 1728595)) (lf 958515)) (node (node (lf 14026940559) (lf 117656804573268) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974287270054) (lf 8486511192379956658252) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1728715) (lf 8117450176030667472910) (lf 1728715) (lf 1728715)) (lf 136904835801273)) (node (node (lf 1279072873453092876) (lf 1117024657909678192) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161600707) (lf 1144039658134208596) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 792721505682587674) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162407)) (node (node (lf 15637815465) (lf 8855473077860397006892) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 124805308317708) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 107763951239216) (lf 1859787) (lf 1859787)) (lf 3440993))) (node (node (node (lf 1187973) (lf 1026919680013271092) (lf 1187973) (lf 1187973)) (node (lf 12550840499) (lf 8486466146488078221370) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 720658413146783756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1728691)) (node (node (lf 14161207443) (lf 139646903238740) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424494424216) (lf 9372026965513663807564) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980386013) (lf 828750302298963988) (lf 16980386013) (lf 16980386013)) (lf 1711436585663037532)) (node (node (lf 123156108083344) (lf 8264952087519248678956) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630151012419) (lf 9371954913417183887446) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870068535266394278) (lf 120956614574106) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881)) (node (node (lf 26941055131685) (lf 918833285667848244) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 15234940950) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980517101) (lf 1044939579771912254) (lf 16980517101) (lf 16980517101)) (lf 3285391))) (node (node (node (lf 13624254603) (lf 1035930177802911802) (lf 13624254603) (lf 13624254603)) (node (lf 103915996995733) (lf 8855473085556978401338) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 990895281510514700) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861)) (node (node (lf 14429642899) (lf 1117015861950873696) (lf 14429642899) (lf 14429642899)) (node (lf 846779546229620890) (lf 9150593980134220103758) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556802136) (lf 8117396136133673811988) (lf 193520556802136) (lf 193520556802136)) (lf 140204243271870)) (node (node (lf 125906229502117) (lf 9150503889449974857772) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 9150612004428334268512) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 127555966599272) (lf 136904835916005) (lf 136904835916005)) (lf 3342661)) (node (node (lf 130304812916909) (lf 1135006070466052148) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040714439) (lf 1022408385884373028) (lf 16040714439) (lf 16040714439)) (node (lf 8523735119) (lf 127556100358206) (lf 8523735119) (lf 8523735119)) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 810742499986800684) (lf 1597603) (lf 1597603)) (node (lf 12819161231) (lf 9298239976024551850036) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595473) (lf 124807724630084) (lf 132505178595473) (lf 132505178595473)) (lf 132507057856721)) (node (node (lf 13892722831) (lf 1144026464598868044) (lf 13892722831) (lf 13892722831)) (node (lf 12819308695) (lf 1080976068271833164) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043033) (lf 882793497424855054) (lf 136903762043033) (lf 136903762043033)) (lf 2023639)) (node (node (lf 483355) (lf 1144039658134208519) (lf 483355) (lf 483355)) (node (lf 2089151) (lf 1135024762163740756) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 855771900197453846) (lf 1876069) (lf 1876069)) (lf 3211543)) (node (node (lf 7046766629) (lf 9371909854331165917228) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 9372063007504822370404) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 96768029491236) (lf 909387) (lf 909387)) (lf 3490133))) (node (node (node (lf 1368199) (lf 1135001673023848492) (lf 1368199) (lf 1368199)) (node (lf 11879686289) (lf 8855364999165921312826) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 15235481688) (lf 1728659) (lf 1728659)) (lf 811059)) (node (node (lf 11879587985) (lf 125353386082388) (lf 11879587985) (lf 11879587985)) (node (lf 1107989973884518550) (lf 9371954907919625748556) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810525) (lf 114358739402766) (lf 1810525) (lf 1810525)) (lf 9187586568371679461560)) (node (node (lf 4228079631) (lf 1144046255673950320) (lf 4228079631) (lf 4228079631)) (node (lf 55531042021443) (lf 1144040757645852756) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 936836693758705690) (lf 57731273252903) (lf 57731273252903)) (lf 3375405)) (node (node (lf 3959775267) (lf 9372026947921477763116) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939107644646129676) (lf 124805308334094) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 120958090969136) (lf 1941613) (lf 1941613)) (lf 3375461))) (node (node (node (lf 1253521) (lf 1080962875541815348) (lf 1253521) (lf 1253521)) (node (lf 1466531) (lf 9371909862027747311674) (lf 1466531) (lf 1466531)) (node (lf 48934106587207) (lf 792721504743063564) (lf 48934106587207) (lf 48934106587207)) (lf 8121131109)) (node (node (lf 1220629) (lf 1035945570965700694) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1008919572671791182) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843415) (lf 891800697082265620) (lf 1843415) (lf 1843415)) (lf 139104597409980)) (node (node (lf 3422855203) (lf 837764094328520748) (lf 3422855203) (lf 3422855203)) (node (lf 127008023044291) (lf 9371972927815693402198) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 103365100175396) (lf 62129454243941) (lf 62129454243941)) (lf 3473723)) (node (node (lf 11068532859376786292748) (lf 8855355988668131672116) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 124805711134758) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 13154877508) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 13624369291) (lf 1135009369605242938) (lf 13624369291) (lf 13624369291)) (node (lf 101716973625493) (lf 9150666026733141884986) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 8117450174931155845132) (lf 1777753) (lf 1777753)) (lf 2023543)) (node (node (lf 3825410071) (lf 1144037459580928096) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021037) (lf 9298185947122674466894) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305049) (lf 882808890990297108) (lf 15101305049) (lf 15101305049)) (lf 3514795)) (node (node (lf 8412526040113757855876) (lf 7896134299634698403884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 9150621011627589025888) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 990896382364319806) (lf 132506789388489) (lf 132506789388489)) (lf 3342663)) (node (node (lf 130304812884109) (lf 8855401024664405458996) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 15235055652) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 8117504248913009967172) (lf 1974511) (lf 1974511)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28562 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43d547158ffa1c52378c6870be611f41aa86f11da21502759c68b08c63acc2a047918f221c463ff87109e8b046405f806a9e870c3c15b4f41807a00fc15d4f3f871e1ae2479c33b08a923c647888f300d53cf639987069e771264385c04b0e161eb279bcf370e113ce63d58f378fda1e4a79ac91d124201aa799c0b700d53cc671183229e5f046c0354f2d83ea0c22795c2410bfe08aa794c0ff020e1192793c43b066e0d8a792c2bf056e034c08680f89e47066c0b64f2193c212f42de843f087a07240e280209e3f182476f4f1d837a06fc0b64f1b8fea1e8a78cc6890df91e3e3de878e8ee3046c0da80c300d51d8e3b887628f9f1f7c3e74f1786c215523acc80f0eb21bae36386eb0c7a0b6a78ace6b10013c4e3098231044d3c46034824a9e1f3b3c2de4f0d82a62fd2785c2ff0dc53c2640287b49dcf3b9c4014f078f6613e275ac5151d693c1677e85f713d2075c51184e714023c0e18a8ef49e031a1c2f986e89db302d405049e18b6e194c25e47d386b21502381c4b50df7054c6cc46ef82a635e22d3c5d70dc5075e18a81d7063237620ebc2ff12b60c540f08a1d0bfe075a0f0c6c70bde08d43b786ee83af0c5417f895b039a1b1c2eb8e3709c2135c4f486dd0bee1eec3238677101e204c2de89f514261c0c37d83950742144c2e687670fa6169c4f0832703ae078270ece1905ee387413182651db13bfe385804a9c3316ec0e881d31c313bf636386ee8eaf1ec43ab4efb8a9e163277cc5d90c4d3bde2f786e88fab1f542d343a9874e0ea277ac6c50d121bb2779c43d00413bc637d88029ddf07342de4eed8ece0c9a377c3150ddd3bae36386ee9dd3018c03381509dcf1bec3da84f89d2f0d840aa47bb8bee1bba37fc5fd1d2d12a637f87ba894b129403384a88d9b173c36643a98bfa16f21d2c3a9074a0082366c6c70d9a3b9675c8ee38d8e1a1c2f986ea8a8b14542a24ee18cce27d236bc6670dad3b7e18e86f69dbb0c7c37b47d18e061f442d34ed9875a3b6276dc07f02463b661d5802087470e8c1cf80209daf0bfc2f282009dab08d43094ed38abe150a768ceb710293b3e28d851d00413b3634486e88f0f1f7c3c34ecb861e3922764c4db0bc61b8a763c6131d8b200c40287da9d8738843ec4ec18bce3a5a75fc5ef1d7b1b1c3754ebb8a2e178474b4eb99d5e203a75bc7f50f993ad61ac85449d671f3c3ef87a49d6310e423146e98d8e1ba2757c81110011c2e3eb870a9d5b098432c80d705713aae1978364852b00bc0d3816102f90a2e145864b05293aa605f8158811f00ac0fa808e819f034406786589d4f095c1784ea58d3e03e2751c5ff012e023c2ec8ea180ee073c2de4e9f84aa0ae2073c02d04aa09840734e9d805a19d407741558d3a055274dc46908de19626c4c37306fa36221f9c16102f50cd61f9833506c5385e70b8e9906d20d9c1f5832f07a53a661c0838307a5385e1f98e169d2f071c2de4e958c060e742de4e93807e06ac0354003819a039a000c003000206740b64e91897616f2747c0cd0226039a746ce7d01223a2e0e185e71d130e842de4e87822e053a742cd9b1d07183c6c84e8183f639f273fc0b9029d39f6015808e8e671ffc3994e7b822e055a3bcc7fd0ef139e60e3820704020bdc03980bb012139de0b581e09ceb177433b86de9ce70e440354e718b2a166c32182db0fd21fd43ae4785819603b237ec6c7062e395c72186f083c3133c1a2866b010a144c29487c30dfa1d043c281e11cdf16941df4e6d80be129a735c8110eb110c671484f4885710ac03184309cd310041cb83bc9ccf100427c41e18ba6078271ec5130cda173471e4e6584ae0a4a731c48109e9398628b85329cbf1a7c32c4e5d874212f272dc5e307421b9472cc6490979395e3638317023e39560de82de8edf206c19387018e021dba729c38b0d71394612e86589c5338843d94b039c522e8c5d38b031ca22e9433886df1246178c2f28acb136e35e40428c790172025a728ce3f14ee391618b8e449c9f1b4c2cd82da9c9b0d240104e3f863238fa725c6690ba21b3a724c25d05e12c0e5d38315174e2c0c53b84f11c8f054c7164b03960639145d24e318d8e391a3adc6c71c621c0c4008e2f0eb61bec4098e478dda1bbc31985930d9d38be16e86371c5d3916363811f099638c438188010da218cc31b86ed05ba390e4098e41900a1d6a718c6c70eb2203c16e863d0dd92c0e3638e310eb61bec4098b0283c302140f04b038d8e1bb437786890bee2d842738b029c7f097471dc1cd05e138a67148e3b14ed38f60b585289c772e9c71cc4f11c6f054c71ac3151c5b0c646c04e299c5a2e945d386810d8e0c5c37688130df61d6c7148e31823e38c2719c2c3064938c616f82dd037a093c4db8301142d38a65d386810d8e0c5c37688130df61d6c7168ba51c62047416f82dd037a093c4db8a170bca19e437284bf1c5138c608f8d4a9c5b132c7164e2f85be166c3674e2d974e1a043638e2d10021c0c40783150dd938b632e8ba70d8e1b42715c38d0b1d38a640787030f662ce424484f69c4f19742e786ce9c4b0cbc1c08673069d388e3b38e219022203a70fc5d10da5387625e865705ed386e04281349c3312f421e843f0041055628c8605031e156a0a9c15300be055270bc33506d5162602f80650495161e2c380690b11) (q (ReplayFast.packedGroup 6 0x1dfa3a4c7b10e911cee3d8873a8e6b1ec439a439b8ffe0e6a3b9c7ff0ee5001e3fe80068e6f1ff439b46438fd6190a387c7e50c850e6e3c0839a80971c3c025470d8e1a012a383c70700951c16382804a9da717b428a8ed28f771b1c3dd42db8d920b6a16ec6c905b90b8636482e08dab1b1436a46d38d8a1b4a713c6c51c4d149628985248a4f144c29345298a2614a273bc5d31ced01ee01d807a9db300ec76c4f5b8a323d6a7c8c5d91f213e1e2ec8f869e4f01047934f2b83863caa752c03d1d49023e05d808e9d5701047554ed7838e3b5a766c5f71d990cd6020833487e7069c1f94e8f805a3a3a001c02d00053dce0398e8086cf01041b3436b80820daa1b2c04106c90d8e020836286d301041b4417b805e05ea72dc4d91cb502560158094812300ac04841658a3a059219cc51b067103b601680ec81d300b4074455b8a32156a3c2c02d0f0903e601e80f8814300ec05040938056024a04bc02b012d03ae01680ea81df00b407745358a2e14d229cc5170a71156628c85588aaf14642ab45558a3215520bcc02f02f105fe017817e82fb00bc0be434d80620d321a5c03106950d460188350869f00c41a7435380620d4a725c6c51c9514de28b85368a77145c29d43e980760fa27aec5d51eb938962ed8f728df300c471240078df2001a19bc3670a360cdc32c4fa98be6150a1f4c0b707d201ea7d3c6470c9a1ae203dc07b01413e960e6831904553e8e01d803f04513df628c818f1ef93e86339857d0d7107762e6816b03b93c5e34885fd0a3215e478b4f9f8a3a16e40be82029f2f1a1c3448b648d870b447cb45338ce6394c29946c18d8219143614f9d9ea214427cdc11902b13d462508f509f33043c08686bc9f2f0b3c0354f958d26161416786ba9a43338464783e119bd31866308cdb025e35fa64fcc9f1a4204ec69e4d4d899e0d146a64f939a86349c09d8ca49a9b342c6a6812918fd3e462fe84170c59107e2fe841f0c5910662fe85830832189a784ce210f7d200e78488028eb31b143ac4f8b8a261efc3a5852504de157416086ba9ef319942e486cf8d8a1b3a7b2c5191ef9203e3468cea8e833d940188f5d0e823dac42b47418e821b142e486650d9e20044088f6b101e3e447b98f791eca211418283131bb21a4c7c54f919eca3dac2ff886b1f1f1a3476e4f799ed61a4c3a08f651ef63e3c0e686c500623d7442b86650b921b3c4008811101e3dcc7c5825d1ef13e2e1878ee310b614647c54f8f9ed621aa7bdc68d1e3d3d961338f731eca3dec7bbc30518493d963a082671ee63dec1828f730bfe00c47ae86931dba3ddc7b2891d10ea0c4c6ec4f65805e3d946d28dd902d60c4c4104f8d8ea21d0e3ef87429eef19a47b980311eba0c3c7c58f770cd200bc2e48f651dca36940b588389ecb00bc7b288409eef24747bb88329f1717fc2bc8557041e3aba7c4cda51a0e09b46e14f7b839a099c7b98f7a9f0f00ac018842307b93e160ab8bf49f0704a45ec4f818cca17247724f7f9c460c92368c6c50da13df62bc868f1eb507960f285bc9eef174477289049edb33a463581291a893d960b58da49d5f15e42fc86288eb31b3c75787588f1b1f7c3c64f61862a3b963628ee50d9d357e0c082268e831d040188f5d122a3dcc41f8647005e3d94433816b061a2fe23e2c50b1d511d067b087408f4709bc3e287df0ea11d067b68f730bfe1e8c2bc892d00623d7448a8057001201343a082310c5a357c0e683190b7a08ac1f480a09abf00bc6af8f65060a36926afc675060a357a3a0c83f0b9a15742898f771eca219c33685250f861fd43a081dd037606f443f8f7b84ba0c647bcc30d05e13dde34985cd0aba144c325865b0d6614943df87c310221fd43e4874103ba16840de887f1e3e0c644a782b70d0e06042a14f6d9ee620fc0188f5d122a05ac7b64f7586120a4a7b9c02b005e09047b8c1c304053dbe3e187f50e813db64338f6b8cea3d927b4c5b50c593d9e18382069ecb00b40178255059a0a423d1c7a3005e2ffc3d180311eba2454614852118893d8e0c98c069e973d2c0254f6180b2015c0a74f5f8bfe073418c822e99d717ec37b47a38f4619d443388cf00623d7448a85ff0c52090441f816b005a00bc071830d19d53d6e2fc85568f471e8c4a7868d1d6317ec76e47a38f4622bc2fe862707fe106c20b88f911363ac433f868f0d2224b447485f30dd2203c40887b3119e398e2608e629d631e8c45785fd0c4e106c35c84e700b2017425347a38bfe3d6c47c85f70c4e0ffc211889b072e3d7c1f1878b0fea1e8c75886930d713ac623f849b11d2233c3448eb09ebf0d547b086b90aaa126c7af4f618d1e1a447afc92d06b223a27adc3df09e217fc7ad8626864708c41914f5b80ae01747ad842c9ebb145c7ae47cd8f9a1fd43c54f5b91f2105c45783ff07423d6a7aec6730afa14ca7adc5f7005600c41ed8f5b1e021ba4496867f0a3215e42fc85570c5208242de4f5b897e3c1e40788111e0d3d663ef87c48fdb17cc2a047098fda1c240254f379e6e012a79ec04b1e7a05b27abc6650b92144c14881670a4a1b3c7aac7c30fea201a7a9c7a70e3b1ff438e4f51894601aa3f3c8050fce190a7a7c2d100d51c5e3ff87169e9b0de424c4f4b8e221c1a7a4c42900d53d1e01e803f057d1fa63fa87e90c851d36402874c8f57) (ReplayFast.packedGroup 6 0x43d2885c605044d4426059814ea20f031c072503f8b5216cc1eb43dd8b1640fc2c843d587ba16b41ea41d184c6074417b5105822203a2881c5e10a69440639b8182a1ff008c05687048eff19ec29d47238efe1c8a87ec451065a0d1a3a4c70d0e9208ea87dc0bd086543e61c38368a1ef16a42d983d8a1eb179c82b50f39cd643c63b38324a1df01a40308432a1db1adc2c750eb819603a2763c5c31d8d43a62e190e78cd21b3a872c2552181438e34e8605031e155a870c5ad0b76080286fc5e50cf21b921e6c3c3079a16f215ec19d004e00d407f8efe856b0af432882b4a1bb036432c50db84aa19620b1c16302f90a9606680e885370a9414d8658a1b314bc1a750d780e6024286ac32f1caa15dc1a750d3865e0d2a868c2610041026e037809aa19f01c405880a08dd7388473586eaa19b1da43b38e411c421baa865c6550c9a0aea864c6c90c721f0c3af88170dd518e631c863f218f3af4862ce4305b5430e0d7817c9d8f3b1c36a43a5874a4242860c693056d42fe33384c30da142f605f8e7aa1771ebc35350b98b263af285bcf550a4542d631e82da9acb029c6b24c9b822609ec16b4c2d8152326a601cc2d180614fc61e50b38e6a1c32858c5d10cce1b3a857c6610cc627e2856c6871dc63b443ef4e5587023952855c7af102942a60ad816ca14f07c40bd50a5869e0f4a851c03100560f5a850cf071dd5427e75c9038a13b097472f509b822a03ba77ac3151de9426625a8f5384ba3d4a84bc3150f75425624080e30872115a849c0b9012d424630185bc993b04ec64e508f81c609c2846c4a909ed422e2fb90898d123af2843c65d0da141c618d90711dbd421624084f6a107172c82a5081849e0b727a9c319039a0be224acf53092941fe34086ec9fe32d147f88a20a0fb41ec58d848916d141ee2428481168141e62f282ff0dbd4176349905c8f2302b420a8791010d41de2e786d2a0eb034c07c4fc1859a3f02839c81910163bac37685930c661b5251fca3f080228d2303c6071dbf1a6476f50718b6a0be282ec67520b941be3409048a0db017c074506b82ce149273cc2571cf141a6301869b06c21552833c16b0cda14927e0c2551f81419633386d0a0c719e436f50618d323b763048edca0bf1a0c3f4505d859a1af282dc59b0da9416633d8658a0af070c2de5055868a14a2829c177052539e60bb8e78a0a3277c20089e6a09f0ba432c504d9b020b9c6a2504b874a16f27e3c67b1f8d412636a90479d721bb2822c69b0cb1410e3348fc4a08301c4010503f8d1e156a81ec48308a940ee0bb8534a07319a436850378cba199c5a050358e1e2002819c5df02f540c6030806502a13c3e092812305de3c3a817c119095e018c0ab502d89521fe2815c05f086940a608f82dca04f0ffc27c4ef59d723bd20fec1fd0b793f8621c8fe0a04b1c5c383502382ee40862f0853aa03f0bf4372501d8c1616f280dc43908a940663448481202f1bb471484f685e3071c178501584ae1962809c667090240463688f37900613da134c79b0f5e1fa422b82690d51104e79b8412a01f0c54376500d8b92199436a4ea7838e3a9a805c0751cf9402608b806aa00f202c802c72b0269400e333868909023fe67fc84f6a0030ccc1a54fff8ba21b3a7fece430dd93fee24284f69ff31ed43d98ef11c421b547fbc5930dd13fd60a98d809fe715741aa85549fe3038c0994fef9d721b3a7f6c16302f13fae3cf880a9fd30cbc1b14f8b9f16202a7f3c6cf1e2a0b723cec5cb090219ac21c84c1068a11541dc87870f393f9626d8fba9fc7156c2aa81ad0b211d961a3876500953f8624184629fbf177433b86dc9fbb1f4c3528fdb8f7a1fba703c3931c0d16066ca8d8d08c234a2299c5810a653ef62ee8fbc9fb319c479283930d793f5e77887f09fab00741b24fd38372162a7e8c65f0ac21a9a7e7c11301d53f3606780ea9f97366c6ca86a31ad93f262b08eb38b963aca7e3c17705193f162e886d49f870d147024fc18cea0a3a7dfc0f30e3a1c127dec6771cc13eee2f186dc9f731a8c2314fb780f23b627dac07901413ece29184550f3e1f1a7d8c4c71f5f173c36a4fad8bc6136436e4fab9e2a0b7a7d4c5e30dbd3e7e06081509f1712a427a4f57835e05fa792c6710d753c8e0db858a9e3b198424486a49d670d142914ea3890a1a92746c4611a6939c60db858e9cab0cbc1b34e4f800e1c12717c4830d49387e3368f8a8de31b1c3784e178d8a3d5a408c6c51c9d201628b8f9e8fff145475947fd9e8e3c923fac02b1d451fce0158e8c8b2f165c73847ed8d8a38ba299c5170a651f4e34587d28fd7010470b47e58a2a3ea23efc5150fd91f760138f1c8faf1b2472a47d5804e3c8a3e4c6c51c3d0b7e36482de8a47144c29145418a2a15020b6c02702d90d1e0148346810f008c04340f3806a03ca072c02501c9026e019809a830b00dc0c24183806e060a0b7c02702dd0d7601c835c86b700e41ad46ed8d8e1bb22a1c5150a851c9e40287268f3320143cc47c1900a1f02387c8110e1d1ef640887c88f4320443d0472d90221cb23bac7d70ee91e563eb87948f3f1ef43cf47898f7a1e22397c7bd0e5d1cae3de872a8f871f7c3ea47b18fbe1f723d7c7f50fe51d3e3fa874e8f371fd43cd47778fea1f0a3b2c7650eed1e5e3b287ae8f031d943cb477f8eca))) (q (q (ReplayFast.packedGroup 6 0x2a62900c5e71cfa0f528ffc5f90aa91ffe1ac85610ffd3a9675280d70cb147f623c80f8892f3bfc3d68496a1bb098406e40db81b64372637c0a518dd47ee1e68090a3f30e3c03551f787f2433a8fac3c9012147ce2818152a33f02f48cf51f18722178430f85908e4703cc391835ca1b3007486c51ef8a5e16328f6c0151cf914c62988492a3d70e0c1f58362a3b7046c8ed51e9871a0d3a8f3c0b90121479605c8e7ca0b3095482c51e3865e0e041a551e1837201aa888c57d0baa18a2158d11101f10aa615482b10cb102c603880b10121477e06580f8a3bb0a8414b8658a3b706e416b51b7819a46da74ece9d01d1476606780e8a3af017c03184aea3ab0cc41a651d381d63a7674e80cea3a306e42c64e8f84f63a3a8e7c47123914736297834ca1b30e3486c5173834e45ca8e5c019069545d62ed9174a393043c83a51c7816239f23bdc02b017201aa1adc36f065a0d6c1a387730ef5471632e86cea3870c4c0de86eaa1bf0c0486f420d841a08642de51c180ca019c2a7858ea37f140c0a8452d8a5a0a528dec10f08e203e239dc15b006e1c3439d8182a3771cec0c2447580c601841a7801f02f9035e23a80d701f146e61fa807aa36f04540744e6d80c639b28dac3f91f6946ce219842d0bb20f6a739c0c31ce546c61408eaca35f080410380bb01211f2e2308bd48f831f043e551ad859a3ab28c8c2cd03613d8e2b38b2e97fb14645fe9191068a2b4c566c55f15992ff62b6856115960d1459c419983323d8c5fe51ab805e00ac10350c38a2e147486151a9822a12ba8d3c0af014e2f0a875c10921d546960888158a34702e40ac519f879602425fbc5170a36467a0ccc19f03322fda859d0b302dd2fee014802717f53cf60ad8f3ca343044c152519f879e0d42609c00d009e0242603d0cf045130066008c13032a301a600c1a3033230028cec06100be0b5a8cdc06700d20b5a761c5c11d85466678686470bca44ea8cbc10b029d201602b8804a32b0444077519385ba04cc3958760a323145c28c8b41231f2ccc2af8b3aa31b2a8454e85611535462e06680eca3130e2481d51878a2e14640dc858d00ce0b5a0d8c5170a3a06c28c2ce6b0e95460e00a8090a30304348bfc64d0ca6146428d847d07d60d928becc4522f730fc3518c1a9f67172c1a28fb2a2f330a42288c3ea2ef2fa42288beea2eb0924316503b8a2e146c1a74f41878e0e241a64f3f8abe311277dc64d0caa3d02756c11301dd331e28b8519166e2d142af8b3e9987204c72082dc9977145c28d8cb987160d3a659c0bd085932ae326864707223cfa0d8c1b102f932a60778bca992f2f8c5ee826d178d243e12086288733172c19e8399077d232628b851910cb019c032858a900b018405f80b91009216608f90808e17030c21944958cee1b9223dc5ef0d023af2239c67b20750ace16b86a1092a03ca144c0350512325a156c70b092508ae2d485af04550a2601b8cab007232ec15682a319660acc33a867b08e6330c23d83870702331c1448cb888f719ec33a8037195600e465d87751972219466382898d4621644648ca908a20a246484473821e11cc1c284aa856700dc65582a319660ab401c8cbb0f0a324423d8cc3021e11cc1c284ab0df219cc3588cb9052a0acc663447b8f0a324401b8cab054632cc15680391976243c2288cb9070211ea487c037195621441368ca9052a14b43398cc70d46232223dc78519220ab401c8cbb0df20cbc3ba852b08f6331a432c1ad1df521663518521121d1dd6197834e8a631dd43d6447b855a00dc65582a319661a8c464886508a209b465c8ca90a620d3a159cca904da148442c42ad994e042c01b8cab007232ec5e282ad05660aac1518ead01f211dc23d86588aa7153c2a986b8a2e705840bc517182fa0a540d98556a2df14ec0d98e60a2db177c1a4853aa2d7179c10351218cbe448288ac4890d02445427b46238c4618742de5169817e3e6a8b3ce21212d45960d8817ea0f319c483c51638bf215e431351619c42457e18a907ea2bb1a4c15c46319fde1ba2317c6310b5218ba8adc5d90846189a3e9c5150fa53b7e2fd8edea2b3042c07c4e198cae12c425c8e1905f1455e7ff8ec51da945567678e50a2a719c47d64fdd8be214542b38fdca2a31ef4400514f90121ec4308514d8d2639428a5c56d0d49452635487ef1c42403a74ac5191d29451e40a87af0d4945167108f008e8b157c2f68ed48e231c443a2511fa23e1a928a1cebd0b420b6a222c74f0f5e1fa413884450d513b562e38ed4a283175c89d4e5386a60e34729513f836605fa89ec38d06a53f3e7e786bca277135c36e50c98bde0c4c864513986b23b3440b878d07c544de34c90daa26b0c0473a5133837a0b6a898c55d0462184a761c5ef0d0215b47618ebca25f047c3f6512d823a1d6a88ed11d102d44ae11a9129862a1dbc75e4e6584ae3994146811301d1449e2e186d2a24b05dc2f08200a2471f043ed50bba1762052890c56d0a45447e3e087f0a0d73d648354f9f82323e7a88ec7b10c25446e07882b8a23303c474f51178d260b3474f51159c521ba281dc5e120753b0e76186108daf130c36b4b0396062df206ac0d5021e03e423582a922251d062c2874100d5035606a80d722271ac43568658a223035c06a8658a21f01c40588e7d0122433c886c39d0c16) (ReplayFast.packedGroup 6 0x33da93fc333251d22e60e1927f0bce070c28b8e7902ee22e293fc5170bc239e493f928ea53308d419352978032007409352959cf211cc82c929386664a32948c421069d4a3e73c8473251b0e341a550538cf6414a744c5d91d114a2e17d8e3ea513478c29b5287a33a3a1a0efc0850ba6077a6e2c5d30f8533d667b844f08a63712138c66f01c609c2679ccf3089a33d217bc1c704ae0bec17b4ea785f63a9a0bac67b02e94a165cc856117494a0e2b68ba887a30f141e885bca5033a840484207a35e01cc103527f866216f293ec0bb012d49ee2d485b307a549e619883508ed31da46b352778d1e155a66cc0e319f914d60718cd882eb177c73081750a69012e0258781082149d60318d3780ce053a3b4ccd5025634da3a6c68509061aa2138c271064a1d343b452738ada371a1afc04106be0082938c0bd240d49be2418d92a4db43ac148526b87fe0f52934c18124cf089c112860b1f6949962c4910b817e053a6e6c18f2215371e2b38b9480ff01fc03983d899ef373467b84511b8d498e32b82e909793bce17c865901b604947794ed9844e3b6411752618696497e8b7858f1cc13f6e34185ed0ace150c7ed86a69fbb171c0ef41ab80ca06ac07482909c9b19847ee417582ea393292ec25d1ea610ec092843d0ffa0624010525b8d021a2458e525980e60252835c56d0cbe170488e847b0462205c8358200a4af06e41c38590a4ab176c3165253831e477c15f82b7003a043407c5251831e1a7487182b70aba0b04353524f8bfe09042ed8629040215740b3922c82cb072c0c48164a49b3c9c19a84bca4973de44008e6b1c4219942e48fe705be18f42d08ebca47308c4317522d8b92199429250b98d0219743b487671de2388485c86ce831b06340b24ec187423b02461c51911863b3a906c56d217742ec23d511d8bde170423d856d22393c4e30290e3031e15747894597900216842cb5205838e39228f7c1c30bb616f28efc15521c60d8e1c383628dff176c1d386fea39b172c2e08a9ea38f42ac23d516d9fde3af27a4c4271e9144ce12791329ec715b47b147418b061d021d2c51907491bc628a86f0a027130c809433780820cda80dc667203544e634092048c7317dc89c459d8b3a18e289ac3892459416628b9058a243132c90150fd8756483287ac37321f943b60dc90eca1ab0e3486a4fd18d063f42872c1b323dd42a60d992389ce30e4473850a78212477a811c38d23993fa60c990a8900b16ac4024f218b82448276fc2cd21c91f4e2fa87d28137029404d4ebb835e429a6b2c0a91ac930b60578c2c8fcb1a1c3f247df8d0e1f7a755c071238d1dd608882a4851300cc144438187021dd273cc67b204534e61c08fe887e70e04755425b805e0fca12cc25b04b101f603e8b270b862cac2e28a9909b201f459385c3165617047ef8b22917343d41e282028b2f39ac16d407da49639e459685fb00fa2cac2e48b230a2e173c7458a9880fb01f433b8b23249639e459685fb0b962a648cc8e8a80fb01f459185cb1f5a2a6203ece79165a16fc36f807d13da492c2fd88b903de18a488885750b2d22e62df807d13da14d42ba857d0b2f2c9459486830cc60b0c2df8e79165a1b7492591991d76291c03e89ed049e17ec34c86f7061e165c0a984b5086e047c8ee8d3880fb492c2df807d16560c04831407da49639e459685fb0b7e22ec45c85c90b9e2c8c54c85170cf611cc0bb855d0aea15f48b68b251652197476f86d1097e0e8479085bd00fa0714010869901b53b7e34185931012201c3e787af0a861a9c0c082c10d32095414890eb05753aee73c8edf165939e69258e79148e3aec89a824f13da0e84927924d1655493e189859b0b2644d431e8ebd1026390416f811d0c6e1bac400924b0b7e22ec45c86d1097e17fc79051358626431c340868716523df45924ebb9cf2291c1898a990b962c8c75d89ed049e431c33f86810d0e2ca4592857d1eba17e4765d1e30aa93aee54c85cf1656172c5919135249539e692585930b7e22e40e38ebb1532173c2e58b2b16460bfc83c8ecb16521a0475e881b0e0238cc73c89ec9d77492c9278b2b0b922c8c1d085ff1d75493e92581c70b260bfc83c8b291d961a0475e881b0e02493471989eca49b136486f524b930e174c54c85cd1646174459586771f59431e2c9859b218d49261e5862ca48f0e4c2574f2f836a3cba8d8c11323610d1e2798346a48b0df40578704a48702f404b524187060fac1b451ef871a47ba8d8d1b123b1156634d8558a47f00d40808708a47b19cc29a523b816e0fc47da52398a5e05f291bc1070e1148d62ed862aa46702ec90352318c1a10ba917c331069548b601880bd079201ac009834c9ce706dc739522b80fe01f42de4e718c4a39c28fac0bd23e9096612c8020a45317f41ce85318bb216f21a3c377089a0ec429883468d2f1a5c675501b899a406a913c397077148963388fe4a447192432786bca4430e0c1b2422d8222053a112c22d0b6a089290fc57721c548760aa8b82892b177424a521b897a10ec2775201a4020f4a90cc69f08f9485e4048f590a51485677b8e299c5213ea909c0b31f694846085920f81ae41d425e40d1822203a415280d10979483600c801d087a049c25e520b8c960ae2904c0b9240f01cc73e4fdd8d16120c7ee52058cba18c2901c4d309a2)) (q (ReplayFast.packedGroup 6 0x3b2c730400784a60944003873102d94d5e11a911ca6ab44f41a993538712189a9a8c4831c2138b668b8e1108a23812388c0b91cf51676363859c8c7f1b24720863e839727840e584bc8883110433087111c5a3e44914c48302a61a842528d949f231a044fd82c3062a0c943b587670f5e38843538ee30aba438c5a74711a6523e4422083150e213e4683086a1088212947c8922902a64cd44fd8b5505864b5e85c8324a4531a842528b57141a120c1618dcf233a39ec6ca4f919f2241843508441094a1984388868102a613bc99a815317ea36046bc82fb05ca48a49a54711a0c21a843884f91888238b483f906109de182c0a98f9126a23a2c28b865325ad4d4634086a1094a198499a934a9f23204c77888150f5e182c33085d9082e3e4431382410aba38bc995534b96a22d544ca85ef010d4cae5aa8fff132938b683086a108821c46252932b16ad1106388831508760e8471684d9097a04742f18153088241343714e4f8a2e19dc728444188760e8471684d90e221a04376881b0e02206439788131c82205c3d887cf102a393c25e811d02a61a7c1d78661269646649a690570c0a3f7c2208a6514c2272c161920c88831b1c33085a305be281c502859b088236629a5d34b1c66272a727d3291c5b1c4471683151c9d4d3e2f785c322d938b6716871108761a7c82c8e3725af1a041d0831525ae12d4330868102a61bb440b881510263d643d78ef1243a2e1c5bc8d99262f15b4790844d0d494b5e0a984bd097e1bb44098ef1264a4c5a727c6810cc21bb4409881b1de21c0490e8e33141538b638883a10bb2393c716521d89a21b42727ceef06320c546134e2d82a624045fa934c92030c246bc4711a0c210ec1d081530e22136425e9329141a462c47ec0e319d11c46830815308761a7c3308b8f17ea13443688809100e1ec43d787111712170c47e8e2d061e4b5c7a981cd17064874092818f0c0a0d8476c48fd971e170c26886610da2203438088011cd620240a98d7911fa240453583070622047c7f39059064a0c9c16f825316f60b1416382390b4216947274711874241841d7860d0bb21c447778a6aa697168c9a5534d8bfe3a2a2d1c3130d021b1c2d146438eba4d322cec59d0c861fa43b1934d902a450a9a5c7d712ad168e161824f269611142cec5a30b394d2e16183130ed60c929a4d32514d54d1e2f7916c9ddf17fc77753459bd6377c9a1c4511a0d021e2e8916c80df01bc0528086a3df17fc8f753418bee45b299fc6091ddd4cf609281231d9d4cee1aa9312a6734cd452a5337890637aa99ac4831b294cce3048e8aa66326940de86990d0a10e418f91190eba4cbe08f91b2a65b37447568d16a657120c0a98d94a65319e47d65327a562461442c5325823e3512388c66109a21b4408f83111002202c4068e6b0e561c04979871106494bc697882f88e230c9c16280ab23661f5c0e0823b0e22021a991c2eb0b7918fe31f87e6a64315d4315531f86220b6a969ca5525a6272a98ec4831ba944663d78f1b090644628d9c31105bd072e21e843f039616f2851c05d006200ac02b91b3214544663a682c12232119298dc417073a0f5a987c0f1261d4c661c48352a62f29a48068a60a40b0bfc902530f85823a7a138c24f062209c2178c2ff05e113f698784fca54f491c1c992a6a62b0c7471d53138c02155282bc5e52332415a988c38b06a54c3e3d887b89bcb100c2418de4a61b00c4017853aa617059c13953099db2062476d5307839a17fc1208fa31c4a0c647a98227024a048c0c48ecf1db647ba982c4230bb24c0e26a930187420f6297fc6a5089a148a97ad2f504054bf62ba90e2a0bf145482f52fba5c2115297cc08102694bde7508094a5eb0204979c11f02694a461ec929107b54bc60e3830ca537199c3628439253518fe2d1863f05b54bbe233854525db03c40c082bea5d743ac88b52e98d2619d416686be85eb0be417a825706194b9e0e682f905ea098c13292630b660eb41d58ed9007e00828aac12309724552972c345244d4b8e071886aa5c3157419d8e60a5bf26d42af89baa5bb1a3c2aa52db8206115a96bc5ed25ad4b662ae90e2a5af159c96183210c254b5608e87d68f0300fc020855a8e7b16ec10144418f5e14542f685670d064b0c96785410c26184435282c1058a06041b9823908821fa412682510576060c078873d0f0210441f0814aa5a70b0c3a652d18cf64052967c5ed0ace1a0c2a152cd86363a9a965c5e10a6d4b262cf83bca58f29b423989cca58b0094014845aa587159c34186a6a583047c96043e581320f9294dc51525354b061889080a543047c18892a0a57f033c076416584be05920e5c1cf0396008295ec403244d4aee06d8126a573173429152b185864ac295bc43b0cb138be3308e2ea56b0c3c928474d8cc21d3281ec4392079393e2e085130d923d643e18f21037e07041a1833f1c9d1d463d88750a567182c1d385bca563093c84752af868a3c82956c18f056d4aae34e818f0575495e871925702a9343e1d98d0e9c5f1a1471752a980ce4a9e0328590a54b0a848d852a388061842891c5f10ada17041a284031e42448c30852a1a53a1f5a94fc7d7046a4a767358eeca35f05dc9478019235d4a6e34587e899ef060416082b68aaf180434a8556888b19842224cf587160d2a679ccf519e6) (ReplayFast.packedGroup 6 0x46642f281c3256617fc12090571f4608041028173052a301a0b9d1990bca19dc0b9865904c22bc214fca55060e13a46128ab514aa024c22081c3053e1784959857f156f10ac6f389570b462bec2018b88956b29542208abf0b46276a2bfc5e1038617fc120862d0c5208142bf8cb294ab024c78f809314aa0bec3774a558d422adc22084dd20c62ad42528b51099e38442418b5516ae29545a683132496047463a4b518d42129426e8aa724de2af255ac44109ce418c55b8661156a110426784dd169e43f41a88e05068a2d4255acabf156a2af45178a8f0d0217241899340a0c7110426e809321fa4a3a7c8c3130eb50a7e330844101263e4434f843b169e37645a883451bbe478c89e8353071611f414f8d4296a319845bc8b7b099a2d427c8cabf156a2af451786811ef21724189916d101217bc7ac8ab90386493a55bc093156e3c7e33c85e506021b7a55bc093259a13a42208699252a110426e90fd06a21a842528ab7099e38447028483068a2d3255bc441154e2ad455e843909061a147bc88071e361ebc717855d0ac2118c99d8ab69c9f466488c4d439bd637bc3518dc296eb44f41a983890c552bc62dd83ab075a46ac010444581de2bc2049c0930d4211142528b750cc2054c99a8f9116ad024e0498b750606279634c8f1e92af281c20189e4888b024c5ba8303061a110421d869f1c9e11144b789571342133c16180e3068a4cb436c909d0a360d44614444581262dd418683030876111436c8f0d213911165ba809306060c3434f843b1c9e110427484451a8602142678c8b1bcb025492c80770979350e0498b75060611044ed80e306323d4c18a918b1a1133ce921927d0c591cfe11a91c30e7e077a675d25918d52dd6220809319e60bf426e866102a62dd46a18de50d02418c18a8ceaa4df480c9a84d438d4212940a984411a8537963508cf301260bf45ba84a502a6110426e8de5099e49bc8308b569bcb11048308abe96eb110433084e91bca4a7c4b784cf062a2dd294fc44109d2379418a8661088213742748de50d02054c6759063899e36626f2c15309ba2e3c9018d989ae7470c39f4cf399e6024c18486a102a60c5483184a521fe35cc08e8de5266a26526b9cd7321ff1a8425281532671418e0a98bf5160537963eb8763103641fa6eac5ab0db933ce6ea8cf3023a11046f28a6b13562afc3eb84cf010a1d84765c72b25e5379625a815308821a8427484a51bca350e4b78d431329379604983090cf2416435084e9094a110492c811d1bca28bc52a84cf010a4d6a6f2c4410fae3b2c3b0872b1bc941662eb86dc9d974a7c9984de5954e133c04292f29bab41845a74cf382a64d243508093061213a42528cf31baa120c6b98a549bab1a6461f84b10dcd35ce0a9932499e71a8427484a502a611046798a2f14aa350e24184cf1b2533ce35084e9094a054c220933518eb054c55384cf023e350a60fcf150fad2dd64b789a913562d462e7906e969f0c4418a8a6a95e3018c02f834b095e33ca4d1c2750cb11d3e90184cf1579111655f8b7b1cee2832049ce3f1346258422080930e9e1a8422284a514aa120c4b08a2f010a31d48498d72888b0c542208af113961a04161869f087628bc36393591cee298428b867725fa1964531824d0a2a3b8c222881495e31a7c21d8a2f1606416428d8c1f14c1268e3a785a30126110435089a312ae4b4c4b7843b0d3e2c0c82c851b183e26824d1c74f0b460c4c04986a11346309473a8af1160612946f5848316a24d5c5a64b0388761a7c3734af1940e4d5c50149a38e9e024c2eb8af10b4611044d14af5805e00b41494af18b46110483189da934717fc76546e78cf2436a049c093088228bc53484cd26b9024e3a784410cc20c4c2d1809313461a04373896f135226942e793468dcf1a0467585d30dcd268e35086810cc2129499b934a8dcf1a0421d869f0dce17bc11a911d010e2bc482c8a0a8dcf1b9c5c380871dca17dc5818e9715e9024e3a783130d021104330809312de26a426685cf1f5e3b948b68801134617dc710815513023c0c1b0899481271d3c33084410d020c4c3508ceb0ba6024c2528deb09062d549958ee510122d3c7ac90e325fa15747598b4c812719842208681062633ac2e985a308ba10ec34f8dd515e20d146ef91e3227a0d4c1a88de31bde018c1b683890716006419580390ae615840498de71bd60d7463c848f0ef243fa578cb79010e3b942fb8b751d2e2bc26ead05925fa282c7728a0499d72af47ff8087100217cc2fb8e21156e2a3c0aa83611e062a9a3a7c74f26c60c3c34c8ceb062229942208a2f0d4213a427584a514aa10ac6f28a3a8e9f3754220906114d626ac3a78a0d26c210ec34f931c8e9f1984899875d0e9e4ac298ecabf0cf2095482c865916f6146c60fc34506a2307a969c4a5266e265288cc679226d37566ea8661263a4d7c2668faf100e1ebc88c936309d20c449695119a2324d8e1888a6aa6c31a84252933716ad446612a830f0d3213ac27492530622298c52a8683087244629afc31114d14c766ea931d099a11049aec4dd1bd94c763508b8f063e13a4252931d16a937562208a2f157e1104350831f09d212945538483062237529adc483190d39862fc8e60a6b3299473a8235223a2982765ce750bae4d5436f8ddf0cf20d145014e618aea)))) (q (q (q (ReplayFast.packedGroup 6 0x28f4775860b0bde29dc2eb93710a661af420c8e5305a21b0c6c38ea9083d2596525879d0902295c26088190952399c9c0479d9496130427b87b70f661e6c710859514fa292c18a86ed1dd641fc31d86330bde29e422a937114ed16562748a571496138c531848104d229ec4b284a50b2a28cc26c84c51c2116562748a571496138c531896509d628f453c8685087209a453d84c11cc60e5c20087b70f3a16524b2c4e314c613a452b826914f6292c43b88790ce2454c3468a3309d628f41cb84010f3a29b430481530a661a5e2158d908b2b4bec536426994964db453184c30cce1b1488a8ff9061e404c53e869714ae10e424090850f6e1ed43cd8ef108aa1b547e2900d26ce0cec2ca896514da29e473c868504d22732809c3151ff11a5e2768697147a101c53b4ff9a026292c9b68a630986400c7fc8a5714f24d9c4008e210f764e062738a3ca22b292c9b68a630986199c27c87b51de21b549b3859314f24454809ca7d09d2404c52b4145813203c40a24ff98986199c24486811ff1404e9b68a632026292a9b6c4e314fa137c52b8a4b09c228f476688131de2199c9b6537f819a01e4093537d8d221afa9bdd12b12c91dc616193788a6717542be91111f4214cc31387710d753b9e3328ee70da94de618a8f7f20fd4dde05f824aa25717bc89546d38b9e134c36951e1872247829bac2c30cc61a9a9b9c4cf1f854dc619d83451eba29b2731c4011cc53bde3448ef6a6df1a4c35f536d8da21344525536b8d021ba29b4c55d20cd4d9e26186670dae40347e285c314da259453b857d20724b1a98ec6610f361ebc22a914b0d4a0cec98e8a6ca617038c98553658cee3f9279ec1931e794d8e0fa9232a6c319c436e535f9b7a33c42288db6a6bb361c6ca845119d140960888002819304140649024a6b71c640724769812a025c92c927d2126005402f80eb0ed14d6626f899ea6a3157429b501d839a4072964d2c90c214d2e9168f5520193dbe2ff81c304823dbc11453418bb24d025bac51716e94c6e333921ca0ab19ac82a51318baa44c284ecf8721394b4628b92d0a10719ac84145458d0e1512501c66714053ace2ec931a84bf19ac759418d84be0632833c5cd20cd43b61c990ec8567040415942698cc609a239dc0270e754c4e03085908f471734833816b0f4522e62ff824111711a5634a9312a693108c1ec83d521ee0e7c8f4915aa68f19147f25341884618b299dc3ff07b14ce626884cf15614cde33c8fbaa657019c99553358cf23f92998c5670ac22842990d32120194c362ee930ca44f0d14913532d889a3432216c05f08594c862b09320a44f100491349bb972a26ec2398a1aa657017c21753258be2101c30853219fae3c7297dc5dd0cee1224330879b0f5e4bea98ec55d1f794bee97d8f1ca62f090491a490f8bb617fc48752e18bde1842969c5c512f14b3628c86051d1544c62fc9320a09717f4825512588e644c489252b18cf21b828a5c65f22954a7e26284f6a52b102c4ea526f8cbe172c292524f838617fc1208226a48b0264114523988062b9a812d02501c948ae2b387d28fe73a843f9522985b20c0a8f3c5f713cd40160e1822883e740143b041e383c607cc2de51b18c26184492286a49f57487408f8faaa30b178c26c86e2a287431c8b6511f81be0a2a88cc4bb1e1d43fe30590569ffb14647fe50d18bf21a6c2ba8554a147198498b4f1585b63c5436a4dc58cc20d146e2509d8bb24272222c5f908894276018802b2636428a1afc35f0ab5418e2d490f707b60e242194e6584ae0a4c0668e64a06b144c81a900ca08b12fc25e4ffd887641127f9c8151d793f2600d81269edf02c41014e83a19e48ec1ec4dcb837a42c478a82da9b8b15b488f8f2084cb462c076826505e51b2636481bd072e371263ac6611f91301e3408ef696eb14642c38c4496af3dbc0ee4b5580e6479a3a1c5f7156d0b8612781bd02d60b848c2827283bf02141a285cd1eb21e1c3a18eb30782077c2ae83ff2471116624184390cc21e6c3d7845925c238ba5a8c317169f3ff472b4b4d88764272578d22b024d2ade08f831719863af255ace6b0f7d2986330848f0d5203fc0a34a559c4239ac8a149fb856e06044ab49db83123b624e5c5f70dd1255e2b087e48e9f176c10245458be61512222c685090610e478d87af08c63fcc7174201900e40320b9c0b30141024e10081730126110617f8e3e853f255c4ed4201888213743a786fa82e708040b990fe840305cc10082710586080652a922913f505ce34f8a550402272c1618441145e10ec0498661038613a414f8a0314d217948cc92b3147611140b98a651cea448c53044458402024c3308441145e13a421d8a5513960b0c14f8a0314d246640e185e5256628ec34f844514ca10ac55b4a03899a3eba14fca6b0d02201c40087af1c421a9c2ae90e314c62d3c771420189d22d3c274869f08760a7c04991990bca2ad452a844103864acc10084450856280c16185a317122bec55bc0e3080634448d88dca9407283450389570bde11ec2e288170f62054c30a8e830c21111604991990bca070c9598a5508821a842ff82411c4a415c7d183ab075a15fc32c86d90cee2dd4316862914060e44161842d00be46742224a03899e3f0c501457f84be4342100c093233217940e192b3156a29542208ab702e7) (ReplayFast.packedGroup 6 0x38847754b91823e45b431e8fe6966b0c4c5424b198cf22e4433a8b3517162c641438e1d1622101c2628f07212d387633c8b910cea2cd45c5828709ce2dbc3448481173313142184b9182862ce41438b190bde20047108b2f1dd52cd61438b190bde050c2e0865b166a0f7c5c88b991ef218c440086871c423bac18786750c96191426f925316c5307e26f899a973b137c52d4b99966a050c76688131de22ce25c8c28716322cd40a186750cf2137c5b78ecd102e1f3c5c88ac717512e461438b19166a19d433c84df16de10e45ad82871d9a205478d86890cea19ec325846701e2495c95545558c0a15525adc35502a92cd62f78efd10263bc427081430cea19e459c8b10963319d458c8b3509c22c2a59acb5b1002388459a4b5b8cea19e45d78143167313448064b35a12e0a1a58cc1430cea19e45d785c9050e2e1436b88011c422c6458587bb165f0c541434b198cea2e141438679175e130c273900316d12bfe2f78eea95c319d42758ae509861b5c40584a9210a13a45754287a0c20a1a563c55f0fa50a1e33a8287150e2ec45638675169219e45da84d10286403440487b102a635e417d89c30e8a246c5d54ac78cea2d2433c8bb5050e2a1c3248ac709a20e8432284d509be39746f68d9904fa0b9c9088e9e958f19d45a4814315b60d1433c8bb5099a2ec42e08a031012201c7ac87870f36097c95e855d0abe2c4c5d5906916e2406c24084e1171929f6266825f1eaa1b52143c6750cf22ed45a4814306223de44048f59050e29e456d92cd09f6270a53cd2d904bd0a1e33a8bb10cf22ed40a18f791012202c39587b11eb22d242e0867b0cb62eac2c3855f0bda1d14309922d0a4637bc12f89c30462059c1438adb038634642f3845325e929267208ef120b60b7a27dd0b1023e307a0a1c675028619ec27d9061173d13ee33a81430cf6292453884fb0cb6246c71f8b9105f61a1c2f980871361292633d81430cea2ccc27d831314c6425c7818ee315fa2d6c74b8b908287050c33d8a4920c22cda536c8070f5e20243e786830cb6192c322854319ee1a9a524c6810cf613ec0a1865b0c8e29b4524831314f24714772916d10022cbc2fb8e2102aa2b847818361163129e62e185cf0ba22cc454d934d131129de2ff8e8894db1a0433d84fb0286196c48d8e3f165e0bec2f98989010f0c54043414394da050a48fc3130dd9246e18c8e3f04fa244a48bd2b50dd9050e48b809309c6050a0c1c2ef1e1e081c0b88eda8287246c0c1867b061e13ec32d864b09a21b44400880d0e5a1c04193832504620b04302818f25560c640788a75023e3eac0a181bb2489246e0c184fb0cf6196c26886d1101a1c0448d82c11225246e1928329062208c453a81cd1b99244e32586452559188631085bc8a8b140c70e42f5807200dc2a241bfa3d218ba0c1d061030629b433d8b9514ee13ec33a8b9b0b0e159c32d864b0c8a13444898def030209f415b418389f6134433d8a7714da246c48f8b9509f6196c368880b0e560bd453a86d1101a1c04405872b100239ac40387af10121ec43e7831125e6047c19282df064e1f5c16282c70b3616840df80ab03050bd633d891d0c8a192c7a386790c8e07347538e3b05ea26d413e8285023a0ae40b280d31c362b241d185d91ddd29de32d867b09f629b418c830f063e247c48d8a7509a21b4408f8fab1012201c405880d0b3616840de81bf0f9e1ec43d7872b0e024bcc0998325064e040c16280ab172a060e34181830e9215ac24686a494e7135472e4a6d8d0213ec32d8315208e4872531c8131de24c6a52bc5d90bb625c23fcd08d0ff1292e79b90be922f122427d84c31e6e13ec32d86d09227170c96791510da913ee33d867909f62e843228edc89f719ec33a8679173a1a0459a8913012638dc53983170dda205440c87af09523c742ae90e31726159c5cc85ff173a024c3408489086213ec26083ff1df22b1a232c65b0c8a3c6c3d78465261e1aa2489c4e11225060e967856703061cdc8d849138cf219ec5258a7309c62e8418b811f0cea2e7459a86811226245c325864515fe17dc37e8ebd102e205440c881b0f9e1ebc397870114c24de41938149028e0b0416280a701e24aac15d8b9303024b3c2a1856b0e91292e33d867909c62e8433a8b9d0c96191418a907f10321cbc7a983191c7e047413e911b028d1e7640b88151eb21ebc3ce4a3d96622d042b08b3894673d8c8c749cd96862d1c2b68b3492cb159c2af8b9c8b2b019c032858b0d81116633984588a6715f431741d983b20efa22cc5fb0d1a14ca20cc4d71fbd09a61348a7b08b2175c20c8a630b2a29e443cc671227516561348a7b08b2175c2ca8a7d10f21b7433c8771139921e620c8a6304d2135c53d479d8d02428a22cca770f3a28cc22c841914c609a453d8a4b09ae43f47ef8a6d06a23f0a3cec4590b2a29f420c8a6304d229ec525922514f21a04603881509be295c21c84832639116620c8a630b2a29f41348a7b1496133c51985e3244a137c53c8a570cc21a042418c07102e20547ac87af0d4a428c2ae8a6d0cee116407192c726f510661348a7b0f3a19c47d684188f3b29e452584c50b2a29f43408a4b091210c618a9016883f301c2058430883328cc278859514fa09a453d8a4b10ee21e43ce847f0912120453c8a570ce21a444b29097062a)) (q (ReplayFast.packedGroup 6 0xb6a0a6c6790242116c52883170d02050c0a6818f0ab62cf475b85f31fe505360e186790242116c52882410c8e47bc2ff85db062e1a0432d864b0c8a08a404c83e90c5641fc2ae881510321ebc39786a705820aec078811f0299156e0c0818f12ae2cf222dc3bf0272205c3e78121028619e432586451c7e246c18c827d13f62cf21dfc13910263bc47bc8142833f38e40cf42878d02301c855914a833f050c09c819f040b204c77884cb2019067e0cf813910321cbc40a87af102e19e452883170cf21f3c09081430c9619141028b3d12ae3f440c082c1057603c408f8146840b19e409086810cb6192c87181550aba1a9c35282c1090a4aac23c8b1e833f04843408489173104e68af81218242081409c8e45040a048409c8143099640344008e211e0219d41df828704d2067c52d4287840a048426584f1050e19e432385ff039a054c6cc8e8909b90efe344900e833f3a5c84b8a40828b0c4c0cf41398242081433a81451692050c2e486d708b6202c39584a9050e051433a83bf15b604841028b4909860e84813833b15b6176426183d7010204e422884f688b719d40a2865b1692048410284c310123d640a185c90a46157440584a9077e2b6c14385d90bfe409c31343bf8cea05145a48143068a048410284c30b92196c5018809100e1e1c3cd92270dfa2c4c2738b708773140c25e41d98b4a07621ccc11d09790b7e18b82de841313442698aa0840f021463f4121840a0e6409086750cb6081c5278a67243a20047108f031739081e1028399028619d47bc88011c42081c5948f0309be2c72103c20502863de440487871eb20ee426983af0b920a1c33a865b068a420c0b38207077e08244d343bf850e0ee41d7820502860e647bc88091eb2420c0b382070b920d144008e210f0e134c33a845b010a0efc2cf8efc88b73c0c60f43b9840a0e6433a865b165e2aec550921d1002388478184df155d0e660908145028608142e482870cea196c3248b49171a2a1c26886d510161cac1cc8adb0bb2108c1d084d514e60f6408e92f88733050c10285c90cea05145a484d10cb61b5440487871eb20a1c1d783452106059c10389c30413077c0428e6e840f071c103419f9dd61bb42d090b4824308140a281430b920a1c33a865b0c92191c0908b8d16520c4c772924b16fe0474871855d14fa2aec9a68e5d134e12fc6e5863d20910486102814302420c4c08f924a82430a1c2ff81450cf619d4323864502422b6c2ec8423074213548ad93411d120f4c0db820907020e342ad858c824319d40a28b49050e17fc10281430b92196c266834514fa1b542ae88090f0e04842d281bd0772270c1ff93168243196c0a18675028a2d2410285c914fa133436a88091eb2420c0cf88011cd6201c3cd83450622252c4a3828704ce3c5416f864108b63d64841878703be04840948399000d051632286750286081427181451652192c7bc8809100e1f3c78d84eb09d22bdc5a98439063e494c5bf85f506b21a2c9774783a5da119a0a2c675028a08140a187831ef2202c25488011cd60a1c2fd86470f323a240dd932e8f332a842638e6709d62b920a2c4e90f060c4410281431ef2203438083250582202c25484c3210a20041438675023e0c443968e6b0c9619143eb899b063e0ae40a28f2a8f071e0c3cc8143040a1724570479989c619d42758af68f07138c0a182050b920a1c33a865b0f061e6453387c3157613341a28397039a1b544048f590f0e420c1df8167040e02144d342078bb60bdc17d82068f87191c3d2c5d907423bba3ccc7830286081433a84c3201a202c2548799210a13a452d4799828608142e484c3201a20243c39227040a050c261900d101612a433a879909d242145574799850e176432383a1267d1e0e27182870bf6050c10285c90cea191c5948a4f09963b9c2008aa1039a3a223afc7990f69081633c8675040a41845da46fd887229e2102c6750cf21bf45888783150a0c5c14382050c8e4d344e08e570ec6206c3dd46fd8cea19e43238205221a27043c18a851cae19d433c8287040a105c0a18647221a27042e6839d0bb21e0c542865b0ebe1d847ac872b0dfa1574291833b1d660f4c04084bf25e51bf63b1881b062e438c7718ba8840b19d433c8143168e081456c8b190f862c443c18a85050e191c1d391ef13821e945d486870be61bf253cc48108a91e9633a867902862d1c56c87a51eb229e23d2c6750cf2050c5a3820515b22c643e18b110f4a055474b835516de1a2421c8463090213845c547c38b961b1c28985f7072e1f443e187bf102e097c75e855d0d0e438c5d44b198cf219d459a87838cf219d410286c7168e0a1c0a18513165e2b641a285cb099e38ec2708b110bee0e5c3e88783077e021458c4e3b95b22d1c2678e3782a613746cc4b2f839a0a1c142c5ff0c8e3a22102c6790cea2d1c14381430c8e0814542828516334c1c4e042859ea604742d2859b037617fc7448ad9068a133c0428135077e1e1c39442058c8e0a1c33c8675037a27048f783ad04824d342ed85ff037619ec10282851ede080c0488187031e018c05e858d2469081633c8675050e06ec0de89c10c8e176c8f78b4702864d3456c8345048216942cd90e1040a059c04090550f8e1e2426783be850f2cbc143867516322d042f781430cf22d1c7bc8e1d9002) (ReplayFast.packedGroup 6 0x24c1ff819f01ea13d43db87b50f5e390478e863d026a19e40dd931f039a2a22100c1350cf211e40908455067615540cf8093050a16ec2ec80f50286196c1e983d7097e08043fc86a48403024c25f819f0c7613dc3dc87b71eb21e6c3d784570d56037c16082010516059c0f585250b9a271222ac0f50242050c32d857b012611542e490b70dad1156090857b033e024c14280f5026a050c33c865b0386271495c87c71eb21e7c3fb8f1d0c76131422a457b850a16ec2da85d901ea04d409081430cf2196c21184df09aa0f642bd8b73268238bc0f387f7138a3d6495c457b81ea050c32d857a8dfb067c04985c90dae130c40488071eb21e6c3d7922d1e3a1aac0b3863b0582447c22b457b8b92148c3bb8807167115ce078830f029515562ec855488f3176407a81430cb617247bc88091eb2148c19d84790aab108c293c3a109aa0f4a23cc1431ef2202c254812101260a060cf84c309ed08062da85d900ea023c92440f78a4e097a07ac201028603dc2e481210ac204d496c8ad1167e133407a8b83033e1b5c2b9880916ce1e1c91384e7161103d60a181210ac204d496c80f509c22c2207ac0f7028604842b0813504024b6456880f5167d060e0c18ea6840304840a181350ac20a0459f80f70b92080423c8b82840304840a1856d026a15841408ba70bb22cfc1d080f70cb6137c21184d516ce0f4c24184390676134422a879b04010a062ae86450502155223cc19f09863cdc36b42818242050c2b6813505022d1407b835509a2172432d86d5100e202c78d84a908f22e240cf84f688f3137c5b6835f8d0a3f82140c55d0c8a063c7ad41cf965a2c842428f8b201903de0a181350cf204842ae856121c62eb207ac4cd02860d141d785c9026a048433d8649201a448c31588091eb21e1c12f8c7525ca489c2ae809301ea073c1c080f6839f050c090825f068a377c13e8dc90d46380c2858d8681ef191426f8b6d23fe2d9a07ac3df1c0a0e0493c83531c1212f403183e11f6a331204ec6fd026a02745598aa50242050c33c8add0b92438c2ae8e2f1fae471204ec1350dfa2a9409081430cf22b742e4889d113e471440488071eb21ebc23c81430b92048432d864b0c8a438c2ae8523245a059c0b2809d25560b0413e828126861aaa04ed0e30af605541c3818f0bf203d407b806b06be091404e81cf045111e633d86750c96495c0aa847925551bf618f86450c9613ac27492528ae31a042b8462b890615ce1a28a031fd6406a2b8d1c72295156e2f786811012201c40087b10f5e388430986a7064211ea293cf55140511162b692a2877f15cc0ce922c84a3063c92741c18d02156a0cfc4890125053691c8aa282733d6412f4135877e04d4090819f029a024c0a186790272094448d8139077e04d4090819f029a024c0a186790382094654082870906137c52e41c182720efc09081430cf20c640e08ea7174a0c549ab89b8827304e42228251077e04840cf814d0126050c33c865b0c96191440b88151eb21f3c3cd87af0a4e15c431586fd1fa2255c160818106320ada37ecacf16ca176421184d50742120c21c88f307a518ae1a28c75207a2d922b8c121033e053426f80928a4f246c2224251877e04d4090819f029a024c34081430cf211942938a8109c22c3426f89cb16d6094440a4527877e04840cf814d01261a0422285271e021ba42fb867912361bf2293c8150f5e205c3e78f59088a0efc090819f029a024c34081430cf2196c32586490c8a133c2b8856103823f444ab86a525fe0b040c0844d0b9a0aec29390eb02ce0a2c17d82e714e625e22b8c8150242067c0a68093088a0efc34084df0ae2094618c82508ae319e448d8b64888b0efc09a86790242067c0a680930d02050c32284e109be290c52e85f71396120c21c87ff102a111453d44658f3a301a1abc5c90d0215847808817102a204c7ac87af1de20bd697f900c83833c043158814826b048434081430ab60484340814d0c9219e40cf809308ca3c6c09a815506aa3f843bb814321c6157412f87af0626196c325907f0d4e204c1608e41255611e455892cd14e64b544ce4135826a04840a6819f012611943d786810286158475b89571fa2065c2f985411c5e1ddc63a82f506261bb44098e410381001e8d987d7000e0b720e0c1430242158433c82670cb6192426f8ab111ce29cc270811d15da46cc3eb82dd06ae001e2cd81c1000e149209ac1210cf20c4c0cf814d012611943d78777028615c456781350bee1bf62708b068ae319e4090868106261bb44098e410c92067c0a6809308ca1ebc0a1867b0c8e137c5398b65023a120c71787d7050e4a149a689b8826b24ac497825f255e15c42b986810dda206439788130e4e3904894811f1cae133c09a80ab14c21d22315c7af1d6e04840a1864b0c8a255c67b8fd088cb0c4c40a907e88b711fc1ff851084a30484241843908c905360908681028605342ad814d08b6067c1288a468b3f179c1e9455b9ef22004710891e84a304840a185c90d02196c3258f790c62201c40085f30f5e388448b936c829b116c33c8a51029a19e4090831713221a045a7414d8cf2116c5288317024223344688681028619ec33a82670cb607540a68b43139a301c2e08287223a483476188171026041c1be81a1015e3d64720870d0a4a1cd43ee87d504a2))) (q (q (ReplayFast.packedGroup 6 0x3eb41d084d91cb10cf619e8a090ec208cc9608a66867b0e6c3b0823314ce0cf44d381bd263d0cf61198a6706220e6c3b0823314ce0cf4202c59b05b50cf6180839b067a2e143f087610466299c16d81bb0b420c7c8928f1316ee2dfc2c3855f1bad0e6e1198a6706220e6c5c6880b067a2e1431b83bf171608cc533824f141210144d38e4f0962437a202c33d170a1db494c43bf8b861b3a1cdc63d067a2e1440c8ebe867b0cf41a18b8b07363c7c504439b8466299c2ff834317160cf482b82410386093c8cc85db0ea6243c3168391074e3a2c6598b29040619bc985434390160cfe98d8b28867b269c3b0823314ce418472b8b8c85eb3a8404742859fde0a063dd86ed1e022bdc3448b7f1d2e2d4a13ec5f51d6908ce7238201862a41845c641cf863636020d5c2fb05ee095c82991a11f8d069e0398020800f0bec003419382ce420a0c2c3171d79060e320863b0c6a05b618990c72286165c367415f89d60c5c5c6415d800200bc0168290800f000412b8af5000d050e0d381aa826b34042298dda8243131484240f58bea1ffa04ec5610fa500068308000800f060c17b4001800204d433c8b4b02863de4406870102ba264c0908a53000e2d141889298800f19e40ae8121061204d40008007154a03d432d8b4b02863de42e488091eb2148c19d809c824304d4000815d132603d409086791696050c7bc88091eb248b40b387b1000e2a9446d88d70c96191c3228e3f12363d4c0b28319039a09f459f82b90e8a29b40698b450bd60e8c298415d83aa050c07a81350cf200045a581211ef220247ac922d100e1ebc3d887cf000e2a942e488d911aa099c323910d269a3a2c9668ae9168a17ac59f86130c223f449678239080a0b1c79e409d8aaa1bba003c1350cf200045a5865b000e05743f84007824203d432d8135000205b459086850d4e057c0a186791696099c04e82c5101220044058f591cd61cac26985c90a460cf446c88d5000e294c7a99307023a386c4c940078622047c003416d89be05b204ec1350cf200045a5865b013905b609a867900022d2c07a81210cb62cb47d888070f5e05b42008ae9030a139c59041858d0a3a8a0b6c1210286196c09a867900022d2c5968fb110121e1c26385c902da39a457484e7039d05b609a867900022d2c07a8b2d098e057c1d7816d09ba36fc70a86251c1905b6040812101ea050c32d81350cf200045a58b2d1f6220247ac926f02ce057c11881db1326176c7b8415f875e050c09a867900022d2c2e480f5024219d432d8b4502be2cb47d884c7081620247ac87870f6249bc30b92c902ce08c404081db1326070c10184dd1c2a38346cc903123e1057e09a867900022d2c0908b450286172432d84e115d217c422287db02bb3bc404ec4d31f5d00de1c38364804f13541d0852707b6109490340018242009c0cf8093040219e40a1813500022ecc2e080f5098a00dc5b984e7162a4c9420384fc806f1314717902d2109009e33c8201026a00045d980f50242137c2708b73162a1a147268e2f175a1fbc3d08b5b1fc100060a18b39040203d409a8121100e202c3d784a91c5e00040af82811711000609080370c7a064c04e814301ea196c40387af1c5e00042f88185004e1bf413e816d09ce05720b6c5f10b42050c2e481350cb62c2448d8913148a0c3c78a415d826a19e43238aef16ce443448d8308804f17c409a816c8003048440487b101ea050c2e48001264a024c7ac809d0cb6148c19d88070f5e38bc0a185c901ea18441ff81350a4e009c2f39358804f03d476a4001824200dc31d819301ea201c3d78e2f0f3620243d88f591002080409a814304ce196c0c28233000223bc459815d09ca067a000c5c90c261844057922d0336148c1a1802701ee1c243c98411091200043554233891e4b6c3554185826a0484261809302db137c2708aee82bb04d433d86750c8a00e449a88ef11660d8483486031c0e3f8a000c5c90c261844057922d0336148c19f8343004e03dc36285130e1a1c1c39a8ed502da00040ae839b0fa100de4048f59101a1c040a185c901ea196c29183430326048440387af0d4e1a9424786c525fe110c81a8037058211440cf8e2f026a192c26f8b672556063c8538cee82bf04d41424037828603d4916815f02420efc160802704ce192c32280370302061439c87370e661c147f4823305173d0c1934193828603d409088070f5e38bc100813508aa024c0c985ed0509064e32d81430242201c3d780f510123d642e4868325fe148c352848f08aa024c1a18e2f0f62080409a81930c220a1626f8b6c8327048434180f510121f3c2a083550a86201c3d7865b0d4a11fc0a18f591fa20efc91688010e5a04d432486450e7602a40578ec716da11f42b98a6c813b050c2e480f50cb620247ac8523068648b440387af0f621f3c07b8201026a048456b809d15a21a0c2f68ed30d4a184c3088193091e02bc39d420181ea050c14280f702860a142e4820101ea04d4090865b013a2b44341845501260a2c3df87ef10020bd222ac68309864c82145c7bd026a080404e8ad101ea0a2c26f8ab285171f4c2708a94850b19e409a81210cb6050c07a820115ba0a14049825f1eb21fdc71784df16e50a1612f8f590fee12242608f1d0c763eca100c121050a115419d8555012611e410084c50242) (ReplayFast.packedGroup 6 0x126c7a8833716be30cc1ac8b01083a027c1fe46cd8dae09ba362cbc908a2302a22bc6eb08ae1c1c384445784de145c28c845716f63cfc5c144578dd609bc62286c5059e3e9c22b86cd046a305412580bf17e9115e13785190a2e1ccc5ca86c5059a2854490891d23222ffc23f9199174243a433488070f361cdc361849d16be331c21c929b098609ac22b4737900a2fd2399c6c523222ffc2908cbb18511c2673d8bf48dd71bac46487071f0a146428b85870c9a191c35e850717e91c1e28b85190dfb018c030858a8dd709bc32686470d761b5e5ba86c58a321b12366c5170a324b7a362c6c50ada157c5d546c58a2e14646e38b9e8d57183c60a4683817208b233cc6550c8e0a4428b8519188a2ffc60d8bcb04da166233ac5170a3a07bc0d7817a84df09bc33a8a210a2e2e6c28c8ba7059a19e233ac26704de06c433a8bf5100a3a1a33ac517173626fc0b58bfe84df145c32685190c8e19d42c388c904de1af233ac517173614645d3864d0c8e19d2137c3930b162fd4030814e83bb093c33681bd02d607747c6826e8cf716dc28b85ab0a360e241ec83508cf3021c2b08b748ceb1aec0438561188918d61c9858a8c2f475c2eec38f0865164e2c981368ba70e4419f45c5944a038c5a44599944a28542b08a1a8b2f17fc7d2459381262cb22bdcd45025a31aa2a8c55119d115ce1c78f3283b7358463581db1ad1156e04981368aa304bc63545438ba24712298c72702650bce97882f28a530c3471f452581c633b227ec66b04be1b5444d44f58afe397a263c5830b0a01aa247c7b309ed11e62fb936a88ab19c47dd44259b160f846c743e58b8619742ad91c4878315e496e43bd8ce245321ddc8c50cce224c3668922840f0d1410342338122025c2ed8ea0810f0e6c569823314fe021c27883bb023a054c1de83c117620c546cc904d099646145d743c1877a021c278815309d22da41e084a520f6364a1e0c087098a2d021dec233213229fa1ddc087046629fc2788b41098a0eec274815316d2129483d90991b250eee1cd8ad317621094043839b15a62d0426283a1046629fc5d7900316d210ec84c84bc874b1794372439b846629fc04384f102a613241ccd0991b3107ce04281f30fad08ce8308bb1062641845d88233102639041cd839920c22ec472b8859137a28748cc8b02873741845d880871c8a2eba1cccb4116d2021c1cc8819095204821ccd06117620c5c119433d8802131c7064285821a41d2100cddd1a0611446f44087826e021c26b8baf09aa2b4c2e79037097e1b544008e2104023c0c26f8b68810f138c5d88315010d09ce2f28f0a810f138c5d884df16d21384585908b010e2ebc4098e4104e629fc845881b0e02206439788170f9e17dc3449129064a08c416081cd1ea60c646e6811d1746051c75a80f103020ad2140c2fd256109ce08f827282e3047c3ad40879682134481b84e31762138458585f709be2da43448939126e0a0453f828507420cf40008087137a179c17b82fb03563a9c7819119097204940918e65172e205c2d8816702e217247ac90150a52008419d83390a4e15449204087a06e021a19eca1d09c62ec426f8b69213e3c0a142c4e31762137c2708b0b206e17dc5b4868915a6173c318428196d217dc344818510260c5c81b811f149109ce3eb9081137a437c50e42338dda3b8c3dd868917462c2c74b8b688403138c5d8413784020a145c581371f5a04dc1428b8b09b241845c6823314ce19240008e5d1412047412782dd0ec6206c1404137873628241198a67049e04dc16d8763103641841408b8c826f2ca41428b8b067a08cc53381bb07322e142eb8241073628241278abb0cde038c09b820302ce09cc3a58e6b258104de2ff8285171646642eb81370fe60ffc8ba439b850a2e2c78f833d95762ca426789a7010a08cc5338ecb067904e609c8816873341845c685ef157608cc5338399134e06f439f4399a0c218345c6823314ce2aec2e2828517160cf43c491990bca3c7c5048b29049e133c33780e302be2d4c0e192b315ee10ac95e84031bce0cec1a28d111c1a1b645bb80ef257e3ef48b780670d36163a1b3c38306cd0d0e31b86ce84fb1a2c13e4285a0c20a120afc4390d12167209bc33d0f1223dc040802b075e133c1cd833b068a2ddc28b813709ba19dc2ee8e750a760eec0fd83bd012e02541cb8063002e005403a8af720960e9492f4137867a1e2404084cf07360d145bb833b0466299c1d78137092a0d0c5c58e790b9e199c50483bd049e16941cb8f1502be2bda09bc33d0f120204267839b068a2ddc19d872b075e0eec1de83950782178473c81fb141214ec0718649073204da1e0c23314ce490c92c811f1aa10eee2df85cf0ba62e2c4d3867703f614ea1cdc3c10b320eea1a1d093248635c219fc5190a2e1632142cb8d0466299c142859b0b260c4c3758801067d0a165c6823314ce0c4c5c6839b0be62dfc1a18b8525fa2ddc332828487370d0c5c28b8d0466299c1cd81bb0b4a06f44d385db04820cfc4008b8d1c423af43448b531dc62dfc2ff833d0f1e18b41ff8155031e3a5c1aa822907ca2bda222c1bd06260e6e3ac839b0c6e43121cdcebd0c661d621a1cb8d0bde08cc533833f1002388473583131d7a18f4814433d867a0d0c5c5433d87361d841198a67067a2e341899028884b)) (q (ReplayFast.packedGroup 6 0x2fbc1498733036a36245f683fd17d60d448f48be30d7e0f841d78bf3020e1a8c20945658dd61592355cc450d5630e2399c5170701159661485652076018c03391be8dd71bac614470980ce40ea375c0b91a6e40ea33dc119029d159633d903a8547042c83a41a798524624614851917ea069c1f98e5509ca054a0d3c2a302a6140c81d80550cf6069c0698bd6854716dc2d8809907fa193432985170a3603c481d83511976018c033836d1dd20ebc23e91bf09e20a8c6198c3901520f8420887930f5630fc08084611886124c2688aec8827145c28c8b0515fa157c2b284128daf1934329803d008211f2366c03b20811b161348a5b06b2290233cc01522090d9e28c851b06cd069e28e851b0056069a2f8c0b91d0d174e3b78ee28b3317bc2f989b68b2f15842af80868b07184c76283be8ac70574435445780ca053a20ec0b304590cde5e6813b177d0c160a98be6859704643e242a38a2e146c3238fe506a10a361468bea8527145c28d8f40851b2f7c29f8bf285170a2c59684d1171d0a2e26584c5169507762308496836b09ec75641b18d8a3042084d067156a44ca036c06d0b56191c89d8f0c813f06dc19f406d8212027c03681b1235a06d40dc8596836b16c42d581dd036a18a20eecc9b184506c6084809f03ba06c4145828d0b6216ac9a9428da0760772145c5170a3206e42b141b183ba06c4084809f0a2e146c16782cd05a244d4146828b23d21662146c5b10b5618b2145c1f526c63d4c18241dd83ba16640d8809f066e07d49b1827f9ea60c220eec1dd1c7e077408481b1013e16c42d5827f0b061adc145862d26c63d4a145c109036200ac05e86c3083a236a13fc1dd021206e40d885170a32461c2c682fb00c6481c7a941dd821206e40d8809f0b6216ac0ee827f0ba63cb4316427f83ba0424166830683bb04240dc81b100560b0404f851704fe0b341688583051608c405d86c31e6a0904436884303ba2202145c109036200ac04f85b10b7216ac31680bd1f461b0a13fc1b90b62195428b85ab0a3a191c8c385d305263aec31641b182121464145828d03620b2c22b827f0be2439415145f182120a2c14681b108ae09e42ccc06d18450a8e28b85190b1a174c1c982a288af0424145828d03620b2c22b85979936309222bc45705160a340d886550c8e3dd22b1c38d0b190a8e2db85ab07ae30e45de8c29083a0a8a22bc09f0b7216ac1208202883b45e45e541b1821201b42dc85ab0362461c7b3830518450a36145810900da027c28b85ab23220b3c16682d1083a115c0ea830518462fe42c1828d1e6a05ac43644578516042416685ab0b72464404f841d1ece0424166806d013e16ac4218305051a308a20ec5b90b5610741018f76883b02fc124830517c9103671288408517042404f864d0caa0c647a98e3f1e8e3a3c1458e87021201b404f85b70a2e16ac28c8bf3176e2f1c0dc828d0b1a0e341c9839117d20f5c8bb8bed05470ecc552428d85a21d02145c5b10b5609142cb80b70c5906a608b910a821304245fa41679f062f1a084c10904de042c88541099df6027c32685b10caa16ac31680c10212465c15d41098b5616c4314862d0722193428b85190c8e04240d681190d7a1632084c5b10a2e16ac28c862d0c520e4406081ad0e821632065cbf50a1e3e7a036c64d0c8e157415186bb0aba027c19b80cb051a145c03682a3173e14740bd8167061a1034151851700da2e7c28e828d02f60a2c32e89b51ffe06a413786550c8e0a4420e81090d46053c5f7428d8482027a145c245013d06a628b806d013e1574151826f021e032c0d482451e6906a62d885ab071e189a065c243013d01b6151840d0c9a195428c85c908ae08c40368bab238a203438080cb03520a2a065c51900da2eac04f855d054617c422b8efb04de032c2d885ab0c4e19e48bd80c3021247e20b3c6550a2e1464323828d0b320b0c60b40cb8cea3092036c2a308ae09bc28c85f1081a19942e48efb013e183432a85170a3a191c2b186cd09e2059c36b90c30cea3aec0d7828f02f6032c08481d51d9e3d240368bb918423de43c883b3242d1b5e0b38bf90546115c137809f0dae146428b85990dd60c320b3c2a308ae1584137809f02ce1b5c0b385190a2e16640b589c30dd709243c29197192d1b5e13786550c8e49b2366c2a308ae09bc366810b17e91b367548bf488af115c04f45f1926615844a444578aba0cde2d585b10c510a8e2ae809f0b6216ac31482a3013e15742d585b10c4e309433a8bff0a42462461442a3813e15742d585b10c4e145c28c8b95066e30cc29f8c09053a0a8c1088c2717ae05045e243378a2e248448e80c3036a193432a85190c8e0e0c79a8f2f23020cda20ec231101a1c04194440d8aba027c32685b10a2e16ac28c8647174225444a78bad0ac22ed431386291f2a1aec65580c31e9d09be32686550572083c86541698bda17c4584409f84de145c28c86eb08ae13c404f858711923f4c35b86a1059a46441b68391070e0e345fd841d17fe30fc61c8c33185200e40778bcb020a11447a689f90f521eb40b487731dfe103487a441d813e1bac28b85191fa60e342c382cd0d6e232428b8b37187e30a42288ca8813f1bac366845704de1934323809f0d721ccc622409f859e19342d885b70caa145c28c8647123a24845ca8fa70942) (ReplayFast.packedGroup 6 0x1aa475987ef10e2388423c4779909e0bf4439477383aa48a421a875b84aa0574160800b06261d6a3b6d335033d1d6e32f800b0d021bb490688150f5e1a9c3548fd10aba067c87184db1f0e248a3acc15b00162434340875910ae020c17e887504aa0c4c0ae86ed05823dfa3acc15b121a22f41efc05900b6099c1ef4753874213641ed473b8aba107e871888e840f081c20f451b8386179410144c190f6011c41d4207840e0e6e1cd88c6886b197c005868106b60c4c37688150f5e1a9c7e8855d06b90e6e005835b26f1081e1cd84cf040d0e6e02c805700ba056c1d7802b005e135c2ad84af0982146c48688631cee20f40e18e2507361794101843508163aa46c8451b805a067c689815b0062038c42b83451c05130602c805d09ae12bc02b802d006209540ae8e7b26b9081e0ad802d005600c4103890d068a342c63f80e3010a377443183011079081e1038c4304aa000428d420782b60ebc02b805d040e070c71291990bca4acc21784c101c6215c42f91231095081e01580310e76207410388568e7700b4018873b068a038c685473b805a00ac419808501c6314a260c02d005600c46298d0f1a15107e20f8943119e1d4c39d88cf128619843ac800b0d0200bc0188e251276301c1438815122a1ebc2f093510d49107e39d800b1286233c2ad819f0982107c49d8e250eb3021441f473b80b201744a188cf075e00ac39d855b095e067c26084dd190d1cee4a188cf0e761d4e241873f89be23a239dc05900ba00ac018873b0e9631f239dc05900ba233c016802b0e761cfc2298c510e97137c255473f80b2015c015800900ba321c25585070a0a139423688af01421094625473b805613fc6444739806a3efa399c92d1072216c0b5934a8e633d4c12e8e97031e1a743fe47239e022412387cf0121c62412366d0e3125919ee71289088ac708c41eb440d994e34a409d8d4485270c446b7426f9a76327468f400ba0c2002a036c6091f1d002e00588d704de0a4c2b18841081a17949b0815b123a016402b84d709b20564036456391ae4b8c0ad891d10d6016402b802d005e05ac73b889d244a0564669451d8ce640821ebc5e704050a4e13788d7129e134443580e3005a341c68b828da1320c1a137cf6b001501b649f88ff00ae00c402e889d086a0d142058d8280170a34830806d11ae2524137826704aa0f5c160800b129e147425f829320c9147600088d700da134428dc059005a00c402e8e2d1d3612aa005c8d7005a00ac00580090062056c48e851b266a135c44e81271a99146e4a488d700b2015c02e83f9895e067c0ac8d9484df016c02c9061129209bc46b43df85ae0b0c02c802d0062017467d8dc908a611446e88dcf09fe12ba1ebc86b04aa158a1b3c30901050d7687188c086b70b04161884f04aa0572146c9e50519011e17f8046866f1fbc225870e851b38fc12e894911ae01b414682fb05fa0574420894f058242c4149c8070f5e1d340d888ec851b252446b805900b609be43582d725c60b0c02c8057005a053c66b421196ae419a0d8c69f0002095495b415b8cee4c32041c00104aa2bd2023c1c30bca46aa022c03f007616ec2d9822e8087426c00091d8800b0114002850902a60112002c045000a011c02180a31d0d011e0518167067616dc32985ab07a6435c25e404384de011c00286530caa020c02184b501b9020e8d38bc10152303a023c0450d060012022c0050ca6195428b851d02b601140ad80050b6e194c023800501062f620adc00502b62efc05381b117c1056e0ad923b17d906c69b18be482b702a40578bbf17c2085433d408380860cda023c015233e12f2022cbed015202bc5df8be100863aac75d80dd03aa011c5ee821117be056c02282670e623fa2023cead04dd010e015851d0a361b32002cbbd01560f5c1fc87330e720d9c0028c0d179e02ac608846117c2028c8d280ab014a2f04051816706762f240d8812901062f6c1ad83df1f69001613783d7177a02940518005042239ec5df400584de1ccc14983f90e720d9c1eb8043008e011405181670e7639ec5f78bdf051a2fac196846106ba1c8c3be800523751cee13783d7014639ec5e647398c9a194c39c847c8e670f5c5de80ab015a028c5f68c0f1cf609ba1fcc3d701463e6c5fa43d7977a0f5c28280ad18710f5e5de80ad0c9a194c1eb847d09ca1ccc61c43d7977a0fe41eb873f0e961cec2848bcc8e9714245f7473f82ce0cec2db85ab07b614345fa473b89e202ac0528043008e059c28b85190a122efc5f08beb052608441968461051a0d745558b590ef20d143d3849287af0fe45de80ad02ce0cec2db85ab07ae2fb45e88c2b186a11842818c3502ce30dc1db844d152d0fe65de80a5015a146428d836706d60fe45e14739870645fa39bc111237d1cc688087308e67146428d922085270e4414941998a2e14746008ebb03311c2628b85190ada159c483441186fa104479c84928dd7118415641b5836a30ba35fcc3d0f9630c233dc2110c9a195415f416782ce2fd46148bc50e1244222b2c04f02b1027e2d885170b5614642c3809f0c590a4e28b85190525104e1b992368527189479141b5987611845e941a7817219ea0b3cc290b6e194c0d3856502ce2fdc25e416797b200cc04c864d0b6216dc28b851b0c8e2edc0118167025a029465d8bf117ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c81f8226840f002c02d80571e02205c3e783191ea6073416c868702b2056c02384c1049649a476941df8106389441f81d98bae4d820acc15902b607040b5802d005e14920aec1cd063237320acc1d502b6020c02c8057005600bc02d815d10ce0764125885f046a077c423922502b2076a0efc1c100620d146db41d981060574433815b0b9a070433585d726c212fc10388171eb21e1c3548847068a420c0ec81de82bb056c0e0866b1ffe2004710815d10be081e041800b1efa3c0442d415d838219ac7ff88090f62002c2f7874522ae4b6442d415b8382020c005802f0062057442b815b1eba19cc29c839b10ce217c2ae881d0cce17bc8ab415d801605741dd883307be070c2f78207122a011c43a843586263bac4098e412581081e00585ef21d2170c40488010f6238847808eeb040e24121ddc1c10cde020c005802f0062056c7ae86730a7214ec2bb839b0b7e20e441f85990d0e18c20aec083001600bc01883bb02ba1f64710843502b619cc29c8577125a1a1c1ab4435877610d20aec3bb02ba10d648a84350d52223221ac1c1005a00ac071808518a90576041800b005e00c40ad86730a7205742ae83f88777020c01780311c9620243e787b1086a110c339853b0bbe0eea221c4351c96200471088090f62002c48483f90aba1c3a1ddc6cb03aa0704041800b005e00c42f483bb0ce614e4266855d07f2224a21ace4b10023884041800b00623d747be8722877716bc2d486cb03aa020c0058057005e00c402d824b0bd219cc29c85770aba0fe41dd8923061e357c3f243f98bde3b521cdc02f006214721b3d0431eaa38f21aec55d0abe1b321adc02b005e1844309840b04620f5c44d43578106002c78086e9125a17bc7be893a838307040418f6b0016213c46783571052392c40488011eb2388478088c1243e438c9b488bc86af070446780831ed6213c334800b0386389446285ef0b861b3c318880910021a1c3d88e21118209ae1038eea8383002c015802f03821aa444285cb04d620a40e18e250bca011c10188c510e608c42f783131dd6205c3d886130aba157c1ae426b8382020c7b5884f02d61aa4442802b005e021463641c182b622f20aec031122a3d7449d4083873609ac0e0800b01060d9c32e802b00620d6c1ab880910023d647108c0708f205742ae90e3124622a4759888f068a18ac0b38e3d11be06c442d415d8016020c1b3868106b6200471086ed061e201c3d788091eb209ac32e83570a2607040ea86cb0d8e4ae435386a50582110c22687e9049a49440ae873286b7020c0e085d1238a0d9a135c1c103aa002c04183670cba1a0402b802d0062016c7ff880710021ebc7108c071e0241fc23c830f062609ac2ae86a70d4a0b0c190835b08fe10d41fc824b26bd0fe62ea83f8886b21d4482873111490fe6017803125fa1dfc42d426b805e00c48718923120a175429b41c181060d9c005826b03820f942ae8567066d0706135800b01060d9c32e8681005e00c441d8435038220cc29b877f0aba15d440e883905861a9c8a287ee838310d4135883b07f2002c04183670cba015c00481c106ae20e40c788210a323d7c0e692b3014110d6135883b07f2020c1b385d50bb20f7c41180f70aba158419bd0e3107109ae1fc808306ce016c02e8e25086a09ac2f385e111260f7c2c880f70ac2438c491426b9c4a10d4005808307f20d9c32e86810d8e016c02e826b07be16447bc88011c42438c780892284d70164016802f0062016c29b8e790aba0b5c42f82c319f61a9c60c8dc91b4609ac19b44358016020c1b385ef0b8644e21fcc3670106002c01780311052389446283e50aba15b496588bc87bf19ec41943678106231c333800b06ce20f47ff88011c4239ac1ef81cd028a21f21efc3df010e17fc0058083118e199c1b3883d1ffe200471085d11e02249c28c8e89112e459c45692b30baa243496c8a7c87bf002c04188c70cce0d9c41e8fff100238842f791570aba438c780892686cf020c46386671c4a021c2e186cf0106389404385c3001617bc0e1880910021ec47108f0115fe249c103c30f1e25020e10383df0e76081c1b383df0106011c41186a907bd020e1ef815b040e0d9c04183f9086a0b0c02d805905ae00b402e8875104221cc712887b0b2215b40718cf8886b002c2d1843511790fe60ad800b005600bc42b881d108e070c71285e70406011c42f823107f22112041c3df02b60d9c103808305fa0c04410882910461d6c41943df86ce081c005802b005e00c44a1889b107e070c712916b0bce080c49d823107be219c73c82fb122a21fc1fcc31322390f7e4a183df119d0d9e00583f91286233c0ea866110fe168c1b388668cc3002c1fc8943119e00c43a9886704ae0c640ae82c10eb2198418a8df08eb300b418a8d088cc31a04330845122911d4e1fc81d504ce14a21fcc2070eb21d4c02d805907f2099c16b816b005e0b0c6d1475387f205ac016802f0a4a231a1fcc3f90e77225c354c5e3005600c43a943f987f2020c42386a91c7e2112354c00b0d020c4c37688131c821f5c08e8e5a87f3197c005868107f2211c17e886f06260954376815d102a0b043d786a71fa21cea1fcc05900ae01743b987790d5221147a983f90bc6075401880268d530bf432f800b0d0200ac01882550eda057414382c110f6) (ReplayFast.packedGroup 6 0x8169b18f73024e3b5c73e40eb840a0cf2008c417002203ac19e88131de242fc450433d80823c040aa88aa81d7004420b84cb067a105c0758011007613bc22185170082101c223884910c24344429885d0cce3c044098ef11f8a4d3440f4447880e0104223889521a2224484f8f00888f10ec2ef93011cba020408e90072071110e65e842580a2013c020815708490cf6008833d082d004600880eb8a2e06c42774011882e111c2258517002212544a2867301d624f42038443242a010401f86890d0e23ac49885770ab1110e23f84ef008200f422140eb90d21b1c028804f008200fc007803b007a3d9449881570a2a1a1c7808813103212a4277843b0d2211f432c80eb11a611fc1268d210cde13dc22487e68023105c223844b00a2013c7ef8945002224f420381571b21004600880530afa056431781ef02f1110e21d844288973f7c458444789de1a840288041007a015421d84af2431105e45184171175110e348847c883f1a048a389ca882f156c028804f0026014c02a841f22a6222c1a58fdf11e20d142678416883f01440278041007623ec2688151084a329220bc041007637fc65b83e11bf50fee028856487eb105c2ec839d07a60cec0b38eee87bf0fec1fa85bc8523000414840d7821a035c14d43c187b60f641c480b708650eee00491e08737008c052870486cf490c04881f91d410d7603180610b1d0d6e2a087cd07c50d5e004864f0d72488c0dc900884d73c1c57f425f8cba19a47704251804a008c6264043822a010a108c31f04a1042633681bd04221e8c1908108849736041908d6c841f179c0e4808b0405081e2058403147507066df927d191506de17380d3057d057e004806b1e5e06dc35d415b8012030c7398f2f0d7505662ea857d247904e62d486f681ef44cc0b58e6b1c3d020e36e85e50605017612e82be80b7175c43c4059800244da02bc5d70ce21b7a026c0e319c9011e86683268063388457f402f90262bfa016c5f9078100ae1a284cd06cd002e7358e21028900260418f6b02b200ac40e81c102b619ac00580570012016c017824b107600c44108313049e2bfc0af8813105a390416d81bb005a20e4302818f1d2e0284114402d80b601740ac802b005e20ec005803110420c4c57f88171eb22074127815b0b820704335851f005a14f4343855f0b1648a42ce852308963412018c02b00b6015c017824b02b203dc41f815d040e20e2017c08302b203dc015883f0ce201342eb86df24524264410402b81ee01340ac81c102b619ac28f800b00b2015c016802b005e00c402d805d03863894023885f1276179426082030626093c071815f19da343468488e30a42083c10b8d1907ba053c236935c808f070c25f800b005600bc2f78139058209ac2f2804704be080c422823106260d5a135c00b066e205c4098f590f623bc4135425f8b82002c2f781c3038219ac016802b005e00c42f28047040608c41ab825f0dd2038c40b8ced1a1a1ec429083ba86af3cc4775425f80161a1c31e85ef03820c3c1898877211e1d447894139801604e43ec8e21066d04e62e0800b0bde020c34981c3038200ac017813906ba0eec1ad823111f2080c2f3889b04be1efc71083570d121cfa135c5c103860704005802b005e0d741dd856309f904e60e18083001600ac01785e504063c94118855d077503de02684bf02b2056c80688011c4204e413588011c4207040058f010736248c871855d01ee4b34449439b80160cde18a8afe84d7056c0ac804d097e40344008e210272002c02b805b049620ec7808aff10720c4c0ae8820827338940418337001501360ac81c10106002c09c804d1c4a09ac50188011c420cde7be8f01107101360ad815902720f7c026839b1076157c19b439b82b604e40ac802b0062110c1cd841e888704e40ad81c100620d142668e04883f0f7c02688930abe107a1efc04d0b920704335800b01ee1b3c40488010f623884135844307be179c8718f01111d110e0158031104620ec1ea83ff25c109ae712882307424272026c5c90d960704335851f0106002c02c8057009a00ac018855d01ee1b3c40488010f623884135882307aa0ffc970883b0bb21d02135c55d0016016c02e81c31c4a162c1ef85e7112617bc13543df9c4a070c005802b005e00c410182310776077c44943bb8bde184a1cdc5e703bf0e841ed413982b2020c1ef839b02b2077c0ad81c1001604e449d85ef21c615741dd88171df90eee2e0802b00623d643d8825f0c2249ac44d413981060eec221855d073605640ef81c102b619ac041800b00ae016c125883b0b8205742238821105e0c4c9128aff0272208a223c1c1001605744108313049e2bfc0af8817105a1ec474b93251049110e871839b82b2077c0ad851f0106016c02e858b073620e41dd892c87370564041839b07bf207443383bb8bca4d821cdc39b00161a1c0ac81df0382056c335802d077624ec43f85c10abe0c4c127859d0c861ddc291844b088e34521ddc00b0be605640ad81c1005600bc0188f01102e204c7ac87b1077617042af825f0c22184c1ff823107aa146c41143bb9c820704005802d005600c42608313210204746a686a911250e6e0ac81df039a002c2f9868702b60704015803106323c0440b8f590f9e1ec4103893b0b82157c76986130c22097c0c0823107fe)) (q (ReplayFast.packedGroup 6 0x47c55b8147029218dc12984e7014e3efc4c1856b0922107a0e5c26504560c3c83089b50396256418289b3080a1fc44098ee3135a3df487189b10aba1a049ba43058396256483089b513120c1433885a313610c168a082648397099400081cb228226ca0e5c2650456418418289b104aa17fc000830f136a20dc19e89710a7a13541d0912d03950cf632e9061136a173c7138f61100226b47108ffd1e06265a182c5ff000241844da883700b63df47ca905d136626b433d86870be626241228745099a4d044b84265a0c226d418289b1135e137c4cb868904ca206c38088190e5e204c72088150f5e17bc115830f023e21644ac82550f3a2adc0a383250c6e03c416086a52556118485689ac860b41844da822b061e0c140b889b2860b26bc13288190e5e204c720822b061e047c42c89590d2641741668255028e128479280f125560c1415d426584560c3c8308aff136908ae83089b504ca258c18b822b06123762115c22b0ce209944b19061136a0c5c34989890f22256418180e3183a4afc67e4305835a162a115c9b1060a265c132896320c226d41898681023e41fc9bc88151026206440d82c105861ebc720872f0e02256416e91b3028e052419382550c6e06ec07880990462494474f82b5045626b432681812566172c4c14305860a137c4d0430584ca258c83089b509e20cf44cb830500161d9a182c26512c641844da8313064a0b0c4ac830503610cf683089b504ca258c189878884cb099419e89b10cba198c4d9842512b10cf641b869304ca196c19e42658f6e099219ecf530246049419e8661088509963b589b104ca26cc4c487b5098a133c3cc47b58ce241844da87b5134240644cb830516991e664b89225134109963b589b10d961e444ac830d1312099466c4791a22e43ac3c8476ba0c226d43b589b30f6e3fd426f89970ab21e6478147b7a0c20c544da476ba0c226d418a8e3f05fa25641619061136a1a0412e83250ed61d9c3d78e2124a21eda3c8cedf04b61e023a0d061136a0c4c3d189970f72204c7208ef10e821e423dcd0610f5626d23dbcee313591ed626b8df48f233bc43c847ad80020b3435d47ab8f763b8c83f8aff130626b44d88f17135d1e8e34483150dda2064254812113111e8612782da8f3f076426b8153023e12d46a2479d8aba159c87189ac8f1f1e7426284f90f66388457f83170f1e258a3cec40709ce260a3ccc9ad10263bc440a87af0f32268426f89971c4e25c426a879d135e159c71789888f3b20dc10287a48f331e3c40987939de219743c8c4cb0da11e3e780855913591e264c484c520311e0612a82cd0521042612781088a83157c833445f8d0a3adc3d7905f0a82117c35245598c0a073418c818f1ea6156476c8079045d06e6033902a836706cc0dc82908eff1e04494477d9d4247ea3bcc0b3236913b627680f887fb07347a98319008a0ff23bbc5170ce619620adc6710af23abc8b187811e4a1ae41c7811b02b51dce0de85ef046a35cc7ee476d8bf2175c2de475b812a025c00a906c8eb315f4239475398b232242308c828ea301cc093474586263af44098e411de21b443a0c63710211cfe2f288788e7717fc31347338a0a18ba398c6931f4115ce3e98ed11d990b8608f82e0801300242b944c78012131a27ac00909e9116600484588a8b00242a2457f801215fa0e5c00903951c8e00492e68e1f00248aa4175801205d2382c00924b91bae0048ef28dcb002446146cd80123d2212cc00904b11b0e0048e188d5300247ce467d80121b0a33dc0091ea119b60048f44874700241d1466180123b3a318c0091d250086004802080d70024035462b82021baa309c2e7060d172e13e8ed12115172670e83be8b83329c0a08d288b33040423083e1082116463338faa882700e420945658b964b922b1c5db1edd050e0008142882f131420b455b821646fa0c2c5f70309125632f84948ab30c64398453d8baa295a29cc00120290a3e000828e8a5b000433e41138226045436045258bb24d22291c5b320c514762f091ae8a37000470b42e18cda0b82289c68916a113f62ea8e6089831a0485d44958d02483223ccbfd02cd112e19991e88893000429641f183e248ca221ce51257510167788e41049e1014873416d8d1205b2212c2fd1c7d105e337909487fb002409285b3074e4c2219ec0090c9e4972102c009267a27820abc6710dc90546699813b198903ae6038f091e410046008860b0076010400883a707f90046008815101d6227a0a8c15100220e8490d820512a20cf40ab4205809e003c00686710bc63ea41029300867b132c4814157802222d401d84251989054600888b51206014401d8055129a05444a888db095e130c0cf84251981054600888b5120605444a084070886055c264889e82af3f7c19e41518022013c007800d0bae054444f83a1067a4c0490d82050929054600880eb916a240c20084c90885004600880eb07421122075c157082e03ac028804f0076054444384c5084a3292224c04f001a004c02a834f2401055e20b80eb0022004c02a83af069a100422183af00a2013c6098449076e055c6c1444980a2013c0ab8c64888f1914324847c888700ec22140eb8022105c0098055114e03ac458833d069a220c028804f02a2304c2648c671b1e0ecc6c2433d802601541d085e32149) (ReplayFast.packedGroup 6 0x102c234407182a601c2087c25d0fdd01c603884b5022901c60d383930fae185c8d49247021e01c23ebc1a70726185c3eb47e5826e024c54c47d7a3523db231ac7810605185e23881a70d221ac431a86170fae01c6038840c8faf01cc3eb4617822a185c34881a70d6218d47b680790faf036c09382e9256d185e25a840c834f054c2388115096a18343ea81a708190c2e0d8830a8bbb32140978d1087e343ac3f041a787e2177208ac1a7022a043c30b902f0fad1d1621d8e5c822b1d1430b8153034e04543ebd2470fa91d160d387d70fc91c7638e87448fcb054c8eb87e521ae1f823f2c4e70fc91f5e0d381530c2e475c21d84e71cba0e847da846f0fae0e4c3ea47d782a620f425787d702361edc37b88290b8120f63068fdf254e1f5230bc1a70c1a139c30b48379bea34cc0a08cc484d70c5413545c98bde17220adc5d702b520c607e9106902302e441846f781b21bda3a2c0fd0e891f1e35b91da8edb14643b6470f862e2e42064c02501911c1618c87048c6b045474e435b8bea0d6a23ac1250e1d11a657d8403157d077e4088df2834f1a440d391b713c2010a0d3c1e9034e077c348846908e2139c867840d0f8e435c030863508e91f1e0d387c708eb11d435887d488eb196406d86f6856f08fc3ee41e982a61f820efc49d0c1a0adc41e81e900020c1c18681c70ce6127430684e7086610ac2f3820308ea077a0f4c49d0c1a07a415bc4e721f507a630684e7085620dc41e8691093a1834219804f03d24adc1d0926283d30c24041843b074243f415b81e8907b183422a84e7085520ee1808eaa9073191c6ea483799761f0a41ac0c108650e168eb86170709092e1258d688bbb02dc2ee483398ae04bc66447fd988e04bc64747ef9d3e0c0a38ac7ef0ff204bc3fe439d8e2a356c0ce8d6286d30da4419423fa19e02c4755839d21fd08f611f823d00d518e631c9270903f04ac40f457b8af63662419cacd158920c68c1910484cb1fbc3fe812d04c920be32582ba905b0c2418381fb052120a60fd82910c25209605480af1961208e3fc87ef025609923d5cd970f56339a041c083060d20866ab8d170252322a3dccd3f0f7233821eac68d07a9098e13180208def01cc174812687ab182437b439f87aa178c7ef83d9073e0d3a31cc5e703da16f22f0c5e11a8901c601d910f00e218e240fc12f18b520760948c789023183c6fb48059c1a34440958d528dc319c437047ff997e354c09d8d3082a305446ab47bd8f7a363a09ecd451a5204f46c047fd98e232343078c848ff333c468c860f1a211fce050840c8fdf38343f4cdbf0c1e38523dec7bd19c11f9e0fa927c8c6b183428c85170c6a1aaa3f2c7e1219e10320afc0b502bd1f862a88d988fbb348c650813b1a7d1f5e306830d06124b4429c82570a321aac0d9858a8fab3a146b447d182ee1e0213ac2751fd91f36693814119491f2e6bd8d23027a34fa3e3ccbb0f8b16ac2db83d28f8716ac2db83da8f7f0b9c184465384aa0a3a31cc6550ca618e23dec12b1a7d1dae01a876a87170e2c917406980d21ef2255c06300be12aa3dec065095507960fb81e4856f16a42da85b1056e080a0f4c65903d2083c12c44ad8236466c25647ad9ace1eb466a41f983ce07e42de4385a40202421b4c56d0ace2b020fec38506d107a60f481fc8f7304a463247b78bce0f623dac25505211eb60978c5e8f5704bc63441698bde05a239ec5ad0e791e8e30693310ada283a335c66b026d1e4e2e185c725a51e3e4b2928317251dae01c876a8cc3183414f8407252918e606e866084df09bc31c8c990282346a1cdc39b0f251c560cd81a11ab90e6e057878e81370e6c38a809a8f3f32c46a3813b1a5517062e08d808f3b3334664813b191d1e6634987ac8f2735946168cae8b07170c32e85828f1f029c65047898792408a3b5c03319291d9605380ab188d1d1606380f28c5700d4315474180521d92347c68f1b5e066c6d0468f833a06846ce41959b5606546d8466b810e102c2038a908c7309bc09f813d192518962718152876718941d98c8b076232021d9c3b3076a3812312ce01190a0edc70643e199620f846dc45e19b3204ac6744343837a17441a182da89db25ac240896c885f000428c869d21b5056e347815a87770bfc76443a3822e03041dd42bf8a2e17842de42b78002268a117c60520ad002601d8008842704140838cd683c7030c3128391085d05860b08213007e0e34297825b03c60e8c8ea42278232129a0dbce3f1ea609740e6831f0d32182415b82bf044e08bc0db810d016a13b47da416d849e19a40b6456b8002407a29ec6390c1e15ca24ccf290649124642c8e432111123e1be8498888717bc8f3441f8992047c0f9433d8016123a0d6c03f035a01aa182d09b1f9d03de12780f6858b19ac3378a14840f081c51f8a64840f081c5178407145109966a38d530c1e3562115c21d07d216f20e5c1cb12c60c6411542538d121bb20e5d061136a072c4d08253135e1e8c4cb878f1311094e0e589a104a626c43cf89b309961d02129c22b061e41844da81cb13421e8c4cb87ab1026094c3c989b284a708ac1879061136a072c4d087a3132e1eac40d87010d3e0c94161843b12b21b9c83089b50a3226b42f9822b061e072c4d087a3132e1eac40d8701064a0b1c16283270d0220643978831106a))) (q (q (ReplayFast.packedGroup 6 0x1f3c78d878304f91ade30192768d5f194435e41c1846a0702022c3ad07560114010466f8b4a14f2165c43905950d6e1ac835a8c7f15742b9463581061b82318cf790d9e17440e545838ace160a30bc093164d173e07884668b9b199c3eb42cb8cde0b2a2b2c5ff048249522b1c015012215ea28ac31319863baa279c0e30ff1026e019809a893f09748ae449d8ca21aea229c6490c9e1aea1c3c3870979077e0ef8db4870f16b42d983a125010bb60cb81a11b5106b61c391c10359074622981d083a7019c02f843283a32a5c2448aae827f35f46a0813f194503760e882ed03a6037401044858d260b6a240c693105e1af2236c6b30d5e1962229c48509022a82222cd45194e04fc6c0420189da102c4c68481133104d609a820088871f346bf442d8d821af4339913c883f2cac03e9138876f480c55e84cf165504d609a844d089e33fa1ccc4531a2507e606181f8820f0404083438b817a0e2c9214107820e34720fcc36703f20e2e80583cc86f7178c980436f8c8a482a19ec4cb098a2d0a185c0bd21ad082e0319312822b045410542e39afa35fc2798d7a85b7000486d42d581fe3492169c65d20dd0b2e127863e855704545c442a789922ac2121c2431b310a6e2e8844484eb3904778834284df047c7c8424985aa0b4a123c067085907160e28020848b0a6c9b742439b2a13cc6c8423d8d260aea10cc7591645085e1e6862c84172b5c2008b0e8237059c1db83b11775027e2d885ab013e189a02ec25d0572046c8ce919b0c6201720c9c393071e18ba0afc16706f60dbc61840099e1a0022015cf4b00dd002624f8691093a002401581930ce2010c10581d902be0b2c10b8b4d0dcd085e0ec8301009a00f445d8855096a1732105c691032619c495b843b0416413c17184e721321c8a105c193005601c447a86910ce24adc1268009093e127411e820b09d22e22105ca65134a06f41188313253a0b6a0c9c009073209040c9800907320904184402b8056082c3388b4c841700ac0048691041607d4021916921321f82105c02b03271a4421d8539061900ae274800900560904004820b0d2219c402192b704ea18d2065c243048a01aa026c247049201aa015c009046201c40268009005645a434880430ce2127c24e807108fe10ec95b80cb03623eb419e8ce8819709344a08a830622107c10c84c515ae13646bf402b801208c4038802b009b2d145268315005900ae03880090462013423f802a809b2ecc54080cb005b002c776402b8986185c85f826f00162002004c4e900561a44338843b1ca21a44221802b0bae19c495b849f001100ae015843b08861a4423f820b0a7200b45968b2b00fa27b433486cf1ec220045928e211e2e425c56f402d8d2210ec29c830d0dfe013418a802d09961fba087c4cb09ed00b69a6802c809b2d2c4fc828b0ec213da016cae71546425c2008e28805710ec0158671229a1a4424f84430056175c33892b7001300b42ff86290c5a1adc2c280091e560894155810e805b1a4433892b71f5a0a9c0d88f950bfe0c0c88881630ac500ae21d84430d221ecc3d284e7032614e4015804d062a4c6c4008e21212e3b8c579846d0059013655e8a0b09ba054c02184cf009900ae348843b032614e43d284e70f66110c5c78afb157e283433382170b9e1b5440487870aca00ac8f789aa805700ac5bd85d51ddd064e3d284e70f66110c18583150326199c41f8a8f0b9e3d847be8af28327127455e8a6915f217dc7be8b810a2a3b8c40b8f590d9226a42ed91ef03860e2c41e8f5d19662de40c9820286171e9427387b308862e3c57d8abf0cce085c2e786d510121e1c2b291ef0615159655f838b107a3d741ff856516f520fe53190968f67110c23f883f09ce20a442087b31c42425c7808f7d160d210623f929e90530c54414483f8f4a0a2c71b47a588861e94105483d8b5a16cc316482989861fbe27b84a920e51f5e33489ec8ec3200c81c46e783620c0a169c2d300d5110e1cc8671169a1a441cc8671256e09347d686e7008601c423f8153088629945938ab90626047c26781f3232626940718301140d110e67481b1067b020c25f844301c60cf45264443939e277c18984e713ce110c20090a08e173aac20646e78d220e643388071171210ec7d692b715ae093420f8e511505107e5a284c50622107c08f82dd137e1d84180872b1fe10e66348807108fe10ec0218153041614e43738b43164e132c1cc46e782a61b9c47e8a068dcf33a437384c314951b9e0718a1e8c2f01c423f8b8917662d141458a4a8b9b038c3ce4471802e3f22237d093191509be5268a4b14c903de2e680f6842f13342618abe81970c5c540407180e2032c8b48bf4819709bc2378071008645a406581f50fc1032e03880cb04de11bc021860d08e2085a10cc6e7043109d60d7827488e345a422a861684df032c36d8071059611c425a820d896608340d3826e8c2f1f9c3f04469997249ea03dc07b04190866171823d0605057e01d815e819701c421d846903ea45a4065847108de010c10c84dd0fc108660fa81f707424c040f284b504321032234c0710c1a0c3418482170d2214e210bc58923ae3c442574115822a11a42038a94841706c418341a78416085c2de40cb8c1a01c41c784e70e1501c603881a701961aaa0d3c0710c1a23243838f84822b) (ReplayFast.packedGroup 6 0x18b42c386ab22fa021a169c3b118710abe2268c3e8557113431540098936002213dc1670a2e222445b834511b909e600484a6843b2fd410e8152848709e4101421d97ea141c7d386470c9a1af408b85090b6216ac743910b0c5a1c1a0f7c0d30ea106e62eb86de827f01546bc40758a7e238202ac15300e9014e02a8053067d01d65fa8074819b32244178d1280eb054c0088243019a20ec03a813f03de15ea066c01104864ca403a84e9027e03340dc8095012e005402f80f981f210320dcc13f1eda43ac206407580ea06c40084075848604fc0668011000213bc99481b90db612c410e82db21d6035c32882911eda02543f3809725ee006400b8075070a018c030860324c205ea10ec011019a04fc121932903721b6c277840d027a08741ef42438486033484c83088487033409f820d8bc20aac2bd41b9841a178209fc0110362033415782a5002209dc13d80010372090c25a84b920b219642c4813e848706e415790eb05d906e606682af054a017c90391b70022000427784b505a60bf499486dd1fbe4a5c2eb835103720ecc12187e485a70abc152801104f6033418487bf05a60fd42c4824a85a7033418482eb0f7e0abc25d82a5236e004413d82d3048606e4311824a85a704dc0498593165601f41db831505a50bb606687bf00220abc13d84eb04963edc2e042af896a0abc066801100021f8475593630496035c2e042af819a00443df9329097237943f042aba1d61c2a10bc61b0c4108363ad857a819b054c066820d042d033600881b1019a07b40ff92b309dd085e0668217055643ac887840c8557004410b80cd05f6217a10bc0cd00220c042f0807305f60004093910f0dee034c06d882d05421702106c01103df12c402c413f8de6092a066c153027e03340fb81ef042e43ac1064217896a04fa0f7c13f032b12d47b6413f819a07bc008813f1d5242f408887b4827f03340fb801105f615ec3f0937f0af60fc425d81a70b8103360a98011060203341f38f6d0506070c10185e709b9033625a801102a61f8413b82fb26fe000406683f1097216a432c85c1021b0abc80240cd85f612d43f08283019a080c2da8af080233c34008405d85da0652008c3cb0556004409f86ef02a60b9c9b182ff240e46741254011896a1bbc0a982ab027e443c173936300221704125810d07dd0046155813f00ba107c18681ff05d6054c008824307a604dc04983d10bd60fb2008c2ab027e0044186841f011a07fc0fd83c906ca10cc2778391088501761559363027e0b9c0a991cf049612b434f805c802304fc20f82eb05560c340ff936305ce054c03982170bf617e425c83a9094a004431783d3071a17f41a4852b09e917f68e8824a894b0aac09f936305d60c340ff841f042e17ec1d481fb07921864221d2cb027e14b45a6441f8556435c8ce9363027e0b9c0a9824a87a712ec1e943ef89d241d21f6c41f0b250f9e0a9857a85570aac1e5cf53027d0ea61d484ee870b17f42de83e70c590aae25a82aa86cb0f9c1f793228557054c123d18b0fc105060f48c61028220cc22141e98ffa329209fc2ab0dde091c09f83070db2466425992bf21fe1a64434413f848e0c1c26c830723321794123838506ca0f2c11f81fb03ea1b640f48153096612c42a783ed0c021bd427484a5088e1f5430b813e888f0d742c380910a76006494643ed860e46640a98d9121fe0fb42238d8123ba35b21e5c3cb10cd111e42d866a870b0c1c1239199096647ba1b2c1e902a63db2123c3070bca07a40a980831fbe19241b28785213603bc0768067003a0d3c123436583d2054c2f0424780be21ac72e91b9074e091c12187e51f26327c1d887dc83d307a4155c3030ddd07a68c581531af20c1c8cc84bb03d2153c30481e90ea2034c25d830700e612d404186451fbe21b42f284b9252e08bc87f84ef05560e14223885d10820d92436c4bb060e46648f741e9896a07a2435ce590db9219e05e886707de4a02434c69f09dd219e1e5842a8c2f021c83e8616906b0fbc41a4863802e05e240fc81f189e04b4667484b8bf216322a6c54d0b0d0e1e6c58cdf025e318a1b8cd9110960dc2155ccb905550b564f08386820f041c16a8d6a90c314641d3909090bf03343a8485d9d320d9242dc2c3053d215e173830290ab00940148d0c90a7374467d812f18e5213e6f68c79025e341a39ccd4b1a0e04ac6f640ff81fe1ce22d7c5af1ed1212e1b983791bf9212666e812b1a79211e07780ed00be47b23bec0bd0ef90dc61bb83711bf1153e0f681ff0b7904a663b81291a910fb6103831302290e0669d812b19b502de05b83ec835b06b42a7835c8427084c1c043ed87da211a1c0cd6b0206338a155c38108f9045608a82aa8cc30df4156429f8cc20a7a423c38308651986278866120a104a60948d028c730f0c31c48458222474a153c4cb054d210e34082c3049e0c4c52a90f09083018c048483f8992131454b482f825235520adc5f902b51fe68c580ed087e39723f7cf0115551f5e975878087b3108c2ec83d88f9b1f2483b896a8d770d6440486bb100d1ece12085ff26811e962a1896a85971a24189908b0596204a31ac6710c6918562418dc4872b432430a8081072a4cea3c3d0eb1ed91e0e63d8df5025e34223b0c35906bd1c8e45c896a8dcf3ae484346c98d2641740218fc08d77)) (q (ReplayFast.packedGroup 6 0x2acc1538771155d0a9e0368ab1077a222401f426f807e0ef2135c4e1000907860368ab104ce00140d5c4d70c6901b60368ab30207138c002409b8cba1a049a7406d84de28b412e806d062a026c5548103155e197485c8e3313b206ac4b685d10ab23d8455541038d263d743bb8fa1066633d204dc31504de28b47c0809a80db2ab41378a2d00da1a1c04dc559155501b654b8667062a4d3a005c3170016101440088131c6100162188aaf000a01b4559402d862610945164005862a00144b6802d03c22ab2016c00512da10c45578153005a38d4516402d9cae1d8c7be881b0fdd00160a98431155e00b42ed809b145a047c2ff81c3000a351204dc2a720f21372016c431155e054c15384bf062a2a9c5568aff10263bc48938ab10a760c5457f881b0e02206439788130e4e09ac203840f023e4bcc0168325029204cc11b810301350a9e18a82a70ce207645568aff1026206c7208701253225b486f83a513b20bfc9608a2c854f2a9c1538d98886341845598aa7107e2a9c34086a103a210c229dd07914590bd62eb8fe51d92136c9a0867705ea149229cc4b101d107160e481c48a3316bc11445178c26127a101c6b5093d058e27f8490811315fc0b18089040514062b2839b07d23caa06bc0d70d79124626b849089eb19dc34e84fc899b093c0719192895b0c440f944a78d0244aa252c30f2409124628080a086b71a2c1ad422b8cce19945994223844608aa242c3151b0100160028e90842f001410b4479800a1df2236c00526451136002854e888f00144224443800a3f32219c0050d91107e002846c8807001453b41f9800a07e21c5c00507150b6e00282da877b00141de43fb800a2bc21fac005209d0ac600282b087e3001431c422b800a08aa0b0c00502c1035e00280d686cf00141b343ef800a40720d8c0050361010e00280428467001411942f5800a0bd21f6c00509e90f9e00292b687bf001495f43d3800a3bba1e8c0051d150f3600293328797001437543a9800a4aca1cdc00523dd0e3600286fe870b0014760437b800a14e21b8c0051d41036e00280da86d300148ec4365800a47721abc0051d490cfe0028e9c8677001472842ed800a443a02cc00500b1035600280d485a7001488942bf800a0f32067c005019d0abe00287f4855700142de42a9800a1962146c5c325c1028626a80a084ff0c5c2c886670b3616843874277862a1722122c6e722bd046e18a90b9064d03a600284848143028484c85651201028608d80a123c643ac26f84b5213216046a2811f01d229620fbc70f0c6618dc55b40e9a1d6138425a81f7071a0d2c00c801d01d2017c3f94243a10e419483b8aa0843f4c1c29440a1814212d425980051ea647bc4804215a2c2200205ac21f057501ee00280b500f5044e17385c08143046c0508113042a12d4002808721d604f49528fca842b028408d81f7a1d612d407c87d48227046c05092e9022603ba08dc1f7000212d4258811a83ef0a346bc41e5800a091207cc40d042a04f2050c0f90486426425984e1096212d400281f7000235e413b8659000a0c2473c858704164aa42a6854701d2079400a80a1200909ee56d84031625090e07c84e120ba12d40fbd0eb01de03b402f80150fe5069e00281f7034d087630282be823700147b6811b01620aa4206411b9eda3604058811a81f303e425884b51af23db47a98309060e07fc0fd8001085e111a07cc0f90329084e00282a8840b00145a641b5800a45320ccc64b0d5d03e607c8d79000a16a42d6854f0bd219cc184815f800a12c48a640f9896635e426f84b509e2057c07c86730a7607ec13f40f98fce12d405880f90a92152c144839b0d420dc420681670426017442a8d9526ba3cea0b3c0050d66035a07cc0b110ca1bf407c809082bf00142a792f681f3005407c411b861e111201fc64f007d027e284883480eb13641bd40538c920d5a020c0a90b3100fe21f870480530c5c2484005805200141fd8bf4800b2fd428384f10052001408d40299e1a00a45fa82ed02ce0cec3e2850f08460aba014c3a917ea059c2d885ab007e143c014862705a60da201fc2ed10720bb45fa85b713c203441028b550a12090c4274029843a146428b858717ea143c1c9809e800b08740298041007a13c417681670a2e191c36b8075000a108c1e5827b0d7e00a4266834520b22462014c00f001a087428b86e51196158445f400580ea0bb410e8053008200fc01e8167067619342d8838506ca1f0c0cc8005067e1c242268c030efd00160af800502ce00a461e8bd5055630c203ac6d7043a014c020803f007a0bb428c8c41180a30bc0da807482370bb40b3833b0f8a0874029804102be00f4002803f00521b5c13d81b50796046c1d88199186a30ac1558bd08797010401e821d00a61b5c13d86bf007e146444c88910796120c6014369843a2dd410e85190a2e0da4561859715950f2e10e85170a3246321a4ca9b1f022a72157c16707520abc10e834887530bb46214385807a010410e80530dae09ec35f851706ca1c2423c891086cb1b5c10e8053008200f428b851911ca242c49285970d7d0bb65fa82ed02a50d265ba833f843a145c28c8a33067d0bb62818bf4848719541848307048602fc33a8e870521090e2dc85ab04860bb219fc21d0a2e146451e42ed843a16c428b85ab0a32) (ReplayFast.packedGroup 6 0x204c720804688b313d47718a9c808f0c4c22c8a9f0bde3c7c023896a88b70c0428e44599cae1c8a225c9d7086b093c55b4431823e12b2212c2c3062243cc96043e7836213ba131c25507cd0036006826284b3003412c426f801a09ba0e2c00d038902260068088874700341d140dd801a0372124c00d0491032e00680ca809b00340264053801a014a20ac00d098d0fb600683ec800f00340034411801a1162207c00d0a890fae006857e87c3003423a4175801a05d201fc00d007d0f2e00683ca822700343664083801a1dea035c00d0d850146006867c809f00343364021801a008201ec00d00d500ee2ae84730401003e8a791c4801b020c007800d007600f41f080831af2020c01d803d0226013c028814f07d5100e2fd82aa87ef17fc28c43f3862e1eea11ec2cd04790fae01d803d08190f86093840c84c70364131812687a715d42ab4395a4fe39e212cc00104b20aa21b0c3650d7907f60fe90f90d71075e1b081d713a20f4c50990fd072a04dc27184e1144a27a418b85f709be28048448f19102e256c3e791df14321f4c2ae890f0b2d0e56278801086c30d841ca8a2287a70d845118fdf072b135c008436186c21b2c0eb83070ddd075e00881d714460d862718a2506c220041ca41d783ae28941e7c4e300210f162818162872b4c6c4fa43838bde171c11a81bd23861dcc3ec839486c338847358f05028a27421a3c315062228e217ac5f905e90cb61c190fa863b00b489443058622081a09cc1390db90af6126826a856311b41fd427986264a620d6d1d7001239b2020c0411ad105ce2a483f721f103ee13c84ae80bb0024257404182a6010407d8dbd020a017467840fb8a0e35a2020cd690082141c6de4041808234ac07d90eb19e103ee07d8dbf089e0104695812b1a8e35a4151850909ca05cc6dd9213104905ce0208d2b0546117408580d301f636fc278850923fa13946dd921307c210441d783b502e503ee07d8dbd0a1635a207dc47f0a06124202ec05d008335a42818509035a36fc2838dbd008233c415883051b6e36ec6a380fb063a001415e83c501a10c761d783b5102231c2182cdbb0202351c0788347065a1e7c6dc91f705790ac66a382b1057b04b463842b188c236e407891f70f3d06b60d6877519e106b628180419b7e010405982ed18e208b4678812f0a0636fa020c12f18e2010473f417396aa31c207dc05d1ad21dd4078879f09ca19e40b9406587d634e202ed0eb1a55010602085091b750106033806509e2042c69581191b7a0444678811701f602e4658805d1b721e7c2818b551b7e0ebc020405d9b7a33c402e844f26be36fc1e790d280bb0df441280251b6234ac14482af1b3e06b402e83af21ae1e7a0d6c83104ce36cc74081fb10c501761be8db10e321c6c3ca8eff0f2e105402e81a5091e18346e086a103590abe06382bd04da4d6a020c44f00810a9e40b88150f621ebc308845b0d490a6e2eb83d284af1314189901884a710a48ba40bb96963b8c59e408380a2013c0a740138026094c2be84d50a49004e12b84230026135428840138106004c129857d19721552041c253244a108c12b85850536028435880bb26821a4c2be84d524f6112c16d833b010635e2050c0a10a210a6e91286a90cf6028212bc0b90f660aba129c4230bb21cea10cc60b0c0a0fca049c093026d08062b3855f14e1024e049807c819f033c18241e19f320ac203ec1e1148e01f41008219165a094c59585cd0ab23d84592425384a62c9c2eb81e1148e0ff41e9425383c2291c12982ff130e0864596912b0d0e1564592425383c238fc523421983c2291c1008f7b002108060f08a4704ae080410c8b2d00aa4c5210cc21904022cac09b807d238a2004710831504a508660f08425148d08060f08a47084a086459681e1148e2cac100898704ae00040e6826b162e1a24781912b10262c9c7788403076e1f2210cc1e1148e095c00088bb063a4c54838868d0d860fd2100c1e12516291a0f0c2a713da4184596831703c22c9c1008aff1656206c78f87012532261a0f0c1e120c22cb20f0c36100fa086409b865d0d9e0784400421986c20a9c4f683131efa2c942f9829b1f0208644c343a5801241721b0c2a713da2cac1b0853903b10d8615389ed000201540dc433382a604fa153d061165a0c4c96087631036094a135c69107cd094e3dd8adf09ce094c58b4201862e0784400912f0ec6206c84b8f0315be139c58b41e1862e388477190971e062c940aa8b1706c22b7a081c5ed0b0500b611a802d20c225ea016c235020625740168005036217bc21a8952820700b40028103036214a2081c23506323d4c212896b2316254c18a80e31a1100b6081823512ba08d401689691d9a204c189881b0e0220643978e410bde047c19291b30a2a051c16085a5049a03c4955853d12e5040e11a8315005a25a4766881b0e02206439788170f9e08d418c8f530ab2097408e8973028e48ac19280f112ee0b048ae402d846a00b4270896e80db02647d2402d846a3bdc40c84a9005a13dc262896a805b00b422e82350c1a0802016c68908ba08d42769214800b00140368ab109ae01b455881e113b23c7c4b6800102062acc1358a8d0bee4ac482c82fd155a00b45168047846a06f402341e1854e0ccc0f08aae86670a9c51681031566168c54b42a78206)))) (q (q (q (ReplayFast.packedGroup 6 0x10f40389290806301fc01c83a109b63c7c91283af0056179416c90fd252202041898031023a29cc72d843f00e100c62f783af1d7a205440987af1c821c9c84081d700624b343d14031806238bc4fe846525e501fe9b2803880e3022c0fd804782ca008201cc039240a18340c38f1f0bca004427786710d2613641d090fd08761d141358fa901b60fb437b807107f6071403f83db0a4643bc0618089041e14bc0f2821908f900e6306818703723c7c2f284d90742004496683d10dc6486c338869301b61d4429181ad042213ba015d2cd0882179426c83a121fa00ac01c8fdf0a124a44293808d1a6e0d3a01cd22509b217941d090df0c1a1fe40238ec91fbe161c948808b011e1f548fa850526b900ae26c8187259a110487e85e50742217486f860d02a6004490d86710d26055c23880db0ea2049c1fd83c126020f6c29181d30186028c221820f070e07a43d690a90f5606b41ba81a326de0b0487e83a110ba054c90d80db0ea20e1c01c81d504a2062c0158a0d04e229aa0c5cae914a62cfc188835903160844590402b898a364c633848b0055090e875804301de03b423e80671fa908461d090fd08762174109847c83730bfc8c2418ba1fa318404583eb055210fc09383811afd061e1d390fe82c728c42d189dc821327cc4218a4c81ef061c802404b8d3e0b6a023c031008e0f3c5a490af13f20b0c2128a530ab22cfc2f6856725861fdc3fd87b10e023b5471984a51325011e99480068063001c0189329002100c62f78007266a00c40eb80470776263c11a81088063129c00384db1fbe17bc02583bb01ee00c2025c681000e136c7ef933509e2011c4e48851109a27bc0b18313223a1254761857108f608e411b82c706fa204c0258e410bde44a408f84df259a0b7c4f5866f13e1058e34085ef0bc6257c189847b10263904894811f05be0e8426f81bb0b4a0aac4c283a90c0a25f429e898a808f001c26d85e3062a011c5278383131e4b3459d8ee3028b204c720885882130c54894832724b61d9c2728e21212e2b9207bc4db0bc615ac11a831508f6206c3808e3312aa27bc0e182ff20d5011e18a847b1c4638ca018c98f0d0244a2003c02f1546001c8308aa50c1a00c4023859b239a171c54d896b038604245158145062603dc2bb8a9d1dc6204c72087a108b6275a084c0070062011c2e3896b005e11045514031805e2a8c0039061154a1f8c0188701145638fc17f802d062a0c9a023c16310361c040178aa3000e4184552810914560514023827925c225ac2f281c30e7e01f420383a91515058e0b181091455058e0039061154a0c4c57f4109805e2a8c0039061154a17bc0e6825d06320bc4789831d0d0e2a72017c00720c22a942f785c3005e28ac08489d721d219a440487b1039a0c647898f61153904260d89061154a00bc5158a970d12001c8308aa50bde4a2c18e406d82c61442003c18b03722a8c03689d702122a5c0038a9d153e17cc0148a2b03a30ff414d41b980da1b2c54f81b9154a00bc10f8a2a83732a7c34c8eb080db001c54e8109152e1a2c54f806d145606e4551802f154a095434c8059063e13ac21b84b7101e2a2c1cd8aa10d761e920dcc06d1456042454b8007153a2a7c8308aa50be6051402b83011e3225aa036ca9f03722a940848a97062a001c54e85f32112206439785ff00d906e601f8058821306c4084818ba0c22a92084c9d7062a001c54e85f30d0e2a7c2ff8ee310321cbc0368435145501b618a8f53023a174c0a4823100d9001e54f80070212062c1088aa48213062c55289d712d606e454d8f7d1542156422c8109145506e62ba85d507a61a548b992888317275c7be87711541001e54f8007154600047be905903720f1402a40078002001c34d8262800f3df455085f9152e062c552814514563c0c4098ef10a8625ac2ed800683173df4271807d03a22a8432e91212021060e2fc818b048245c439e402f828a0c4c0c188131dc62a740178f7d153d00be189802f030705141898e411de210143f683431ef2275c08e896b15360e5494787591cf20cc454f9045224d00c618980310fb103de0a285e510f22a7c2f7804701ee2a5c344844b0602054c6bb40f7953e051433885ef023e0af428a40478626157496c8a9d0d0e17cc0238a9f0abe3afc54d881b0e024a644b584730895011e96c8a9d0be61a1c0a2804704862a8c02b80f712d60c0422540f7828a011c54d81830aba0c4c349879901ee275a121c313069105160a282430aba093c0a28243154215842b38a9b008e2a7a121caa10f5e1a04189937513ae090c5508681153e3afc1f2881715461ec41fc8f1f12d511662ae8561049f438c54e41458eba20540a242439542011c54d865f0d021ebc35382c11e360c4c42189d70486190412a824f153a10bc0aa92ab06aa11dc0788467152d093e55087af1086275c0d88aa1008e2a6c32f86810d4a2a5c0e8857300fa138454542438cbe1a0436386430b3a10dc16d842f0d3e2a7454b85f30ac2117a0c1c00113ae060c33888431541060e0238313154614b47be8348808f0c4c02388130306116455141838626060c7718a9d0d3a13f432d80010ce6275c550824f0d021672023c3131c823bc40238aa30fda10141a1811d13ae25ac1ca928f0eb20eac8228242808f011c96089d6808f13d454e83131dc6) (ReplayFast.packedGroup 6 0x1c3fc80750fc2006c042800708aa004427185e30dba192472e86e3011649c421182ff003a021c0848b448117021400385e30dba192472e807300ea006c22a801109be1b8c7ef81650a4e12ac65c8e7d05fe4a5a03ac01b010a001c22a80110bc61b743248e5d0dc63f7c0bc807501724d8c7b992091dae43f404540ed8af60bb42064085875e02142f280ed030e2d5405c809100ee21aa0c3c0850bca4d8400d8011003602142f293610dba061c0b280ed0c920ebc26f84ab21ae0b520c3c0850bca1b8c07681ed075e0c2c23c85b310d50596288801082c30d141a090b281db03b41d78fdf02ca1f82076c3af003646548c580ef01da017c2b14097908e1782018cfdf03b2175c01840958036426c2884085875e02540428187012e33ac2f040978036211c635409582c2133c1d7801b012a496404b8153204a138c4c983150092215c3c14097812a006c8c583af012a49642a88160812b05841d7801b1fbe061c2bd9243012e211c04a87bd00c600641d8834d1091061e1d78fdf212605920bcc509002105866cc8161075e02047ef816582a649d41a98509076505861d7846f1b3100c6921927d012e33cc317806300c2212a00dc0010dba175c95882fd0062006c86f8967266e28d40428fdf14de43f41a88a4d068a133c6c2909318fd00c600d816100021b742eb90df0062059427189be82cb00c400d816100021b742eb933709c62b5c5a284cf086100c600d816100021b742eb933721be00c44ba84df0a260012018c16109be006c00086dd0bae4ac417e933721be3f7c01881cb21fa0d449b9898c8063006c00086dd0bae0c4c08f851303e6133c58d401b830e000436e85d7266e437c9588031266e4ac417e816121fa3f7c1a880010dba137c0b285ef030e16fc86f81cb00364dcc4c7895f24b615b432f83131d7e3b0c15383ff21260eca0b2c0010dba175c86f8fdf02ca437c7ef81790396061c0b084e309be270c4cf86850c2a264a0bcc18700021b742eb92b1266e437c018c23502f200c402092590b12442c1528550830f4cdc0b081870323137c0024187830e4cdc86f802d25620bf40c88a39254225ea0c8c5ef03171a24894416582ca1e420c3c4e302c105e602085890fce442c2bd416584aa1a4c166879920ba010c7ec80d503664aac2c5416182c2006e12a8001266e437c9588fdf0d260b343cc905d0086027c0d9878102f6096c00b801b057602548ac87e082c301549584157a27a4c6431741298252029c6374129995a02ac62440ff887a0ce207ec64b093903ce0bc8f57003e0d2c7ae40a9822e02a206ec2e501b9039683287cc81bb0bbc06e40ad82160d5a054c1190b29029640f812881470bb42bd841d1041027e34880090d790236030845680cb4a1c3498446809335e402480a300ca32d405480a5014e379c63c8db30a1202340568ee9013d02b61c5836703ce0afa046c61d04660f0c0fc406585da012463c80ad1bce06740b28152809302340d18deb030e34bc02484611bc601940728d79033a341c8fb8779031501960d18deb030e34bc2308de308ba0df41bc806481cb012422e81a3030e35e465a8deb1a5e11846f18197033a341c07e8025006a03946e182af1b4a04ec6a591f3109e2d5490481f1075e179c0f580410fd63a540d08d391e76377c6a1874106560d8a072c19d0be2031e8f9884e8093068c6f581871a5e067468380c701fa012407980ff0322055c24987a90e2e03941338d79022e0aca0abc0f31af2068c6f5819d1a0e113c6f685030e2212d40c540ff8092068c6f581871a5e067468380fd004a00d41568497089e06940cf40f38092061c697819d1a0e031c0128dc301fe068c6f581871a5e067468380fd02c24d14249871d0f4d01260d18deb030e34bc0ce8d07018e03f4024837d06f20dfc0ab8de71bbe37bc6bc83a31b8603cc390871f0eae1c5c0d68f891062123416441ada0461e241e3884e80cb01946f34197834637ac0c38d2f08c2378c22e819d268a120c0d68197026d06b60d18deb033a341c22781a5878a37b20d1cd790a0e1bba0cecd79030e34bc0ce8d4b034a02cc0d141a5834a1cdc6bc41a5834a31e46f6819d025a352a0d2c19d1a96061c69782ed034704ec65a419d8eea35e2032c0651bbd065e69c8e550df243542a986b6831720746a54187830e35e43ba82a3021647cc42784df2345061e6bc90eb1a0e352c39c881d0172156a0b0cdc3033a05846d241658a1a213a0b0cdc3032e06840d28dad1b6637bc86c816082af0dcc1bc8de3065e377a02ec1570a1e046402e4157871e143c11340fb87120f248e591f481b703f4012803506e6077206bc67101ad034e08f8206818706dc0c48699063238fc0e6825d061a00041e540a1842a150a047c1190a0e03ea046c4f10ddd022621f802080ff29d47ef8a8880e3426c8ca80a08073426c8ca8490806302140e0402b853a0f7200ec03909be00e491283af0056007434086870d124b345b1401d80fe0e8401c84db0bca007494883bb21f9007601c9347074200e403f83af030e136c044801d00e2048c13080d31d92113404680310bca3a0c912802b01b6196c04585090b8217bc18782211d7a4b3415d881704d20b043e782010fbe1304362408b8a4e32e41a78d370a21022604580710776049a038c3a109b617945398e5b087e)) (q (ReplayFast.packedGroup 6 0xc06d862d0a12076a038c02709ae006c20c85e526c21b8c17f84e100ea01fc0eb80850d0201c44e389d5023e01e40c289df01d60a1c232881308a214c203fc4d7004e01d426b85e50dc60bfc270877126c2021451b8a9105960642013c4d700ea009c2f184d7074221ac8c284df09c2115400d8419077643f404b81f5089a17ac03f801d010e0c547758771102e205450889ff13ce1f3c78d80f680ff155421181be809f135c00d8419010a01d4162804f0bca1b749b086e30c920bfc27090fd017e137c1d0801d14e64a4408e8081089a006c03f85ff144101fe36580e302621ca439287cf1cd64b0403f8a87148a297c541809d05ea09a205fc9e3068e28e49938ada809f135c20c8075010a006c01389e312f62b2402780c71471013e20c84d7010a009c564807509be135c042802709c2013c002405ba2ca44fc229404f89ae021454a843909ae02144bd801b13c61564568811315ae016c56d848301e9009e26b85e308aa0e84013886b0a1249d4904839e807317bc016818b0009000e17f8003011a49d405f926502a6013c116829b245e135c045807480070bfc93e82fd0006135c01c87e08007000c17f927d05fa033425a878701f103360ec8010807349f401c80cc80070bf417f927d0b12000c077819480071f84001857a82531a4c1b04113958e1f042a04109a4ea02342c740fd803618d207bc09d06be2d6c50b400f8b86003a079d1e52126005c8198370809711ac02540dba27e3d5c31440c781c60b82060c11f099902962658ffb1006421a03dc3090091014687585e0807f00fc0da401f822e007a015c01f221649d40a9808d029e020c01580ef00a201ec26b80c124ea0e7c7ef80850416001c38a80db13be0b0c429407b80a200ac0a780c124ea02340a9910b107a18bc2d7876d08321632028c0ef24ea0234041801f2216054c02883c510a50146028804102a60f14427861306421e0a028c15300a20f144108065825a04ac62a405182a6334462e812f078a2082015c153003e1a4c01586710a0e1af2015c0ef02a60f140a9801f24ea0234041802b00a2126c8e4884f0a2e03ca028c01f03321a4c01592230eee053c06081530d82138426f84bb241e0134240818f0df900ae0a79275011a020c00f910b0d260304046815324ea47cc05284df09c20974207830d0a0e0134360922307721ddc2d983350e7a0a541ee401f803e442c0a9808d05ae053c06080510d2649d404183c50a0e1384032807b0ce206ac9b08fdf0d720cec2d4806b1e4e00aa03dc153078a0144052840f04ba0c3403d90f7070901ee0a983c50a0e49d403d83b9083e48bc07e407ba00201ec05d40a5860e029200fc08d05ae054c06380f305ce0ba417590252216053c06080510d2649d404180f7061a007c1e586b50ce61acc0be83d706a60f1407e401f818e442c04682d724ea020c0a780c102a60f1400f815300a2409407982e901ee0c3493a808f097612e43db841f069603f638a83b3000e2b542688e2c81ef1a4c33883e081e706ac18340c7811a49d40419025018d014602887c70c5d036e04384f303ad022e065808a819b006c123857a81970564716408b9c22344c097812b191248246aa407b904203342278c55025a3342013cfe50c92022c2f18fdf1cba009c87e809702120d3a03cc51f03b2175c82c801b0c8a13844ea85f703ae0c4c3408ebd10321cbc4098e41060644a408f8231029246cc04c81bb0bfe1594487839b01ee08a423c842703061632038c1631589013628181d900a21a4c35e800100e2013400984df09e201e40859211221620f203cc6a103b21b040cc85790b0a15f435e800121f2120415c807b16aa12ec90986130436085c094807880f7488c25e85ad107a01ec0a840bb8766001a03cc74f02fe1a3c6818de91a5a036c6f04051878a01440268079085202fc059862f02ce02ec14c841f0972054205dc0bf01660fda03cce8700a30144036404d9efa013425f81d900f202ec2718b4a8177138425f81d9009a01e459e84df163e2b9c31f80bb01e618bc36084a30942032a05dc0f3097e076426f804d00f22c7c59e8013000e0ffc20d8ae7072e0d642fa84e306b60f8c2ae878b0f1a03f475b881704fa02ec0c0830f218103ce25f81d9009a01e426f8b1f167a138c5a585f3059a27dc014821f14a10146214842700a101e60098196809b01e402684bf03b2004c82e80f3059e0b44089806d00e2442c0ab8135030e0c32079c6c1002612fc07985110836078c30f8619085241740ec84df046635e412586130446103485387e082b3113c99640f38d261af43608579002610b4911819920ba12fc0ec84df0a124ce403884e309c203cc25e883d2216042c1b782bb061e06040cb84cf15ba2a4c2e58ace81e712fc151836f0c2604d2026c731002605642be84a309421414299804d035e1e64079419789a6134400340798946061c03c40c580d60dea03cc4ff0942128c00984df0bfe032c88893110e661ab420a8579067e10a441e84e10a0e43e407f85e10972496416980c500f200320c3c5ff121e094c20a417981d20c0a0b2c3eb055104262f18063084239f400c810906e1025e94b83a12521022e045857b0116006c1dd80968213006c7ef846902c9022e1dd801b0116481c938806300be1d2c0b2408b8036091a03ac0850036) (ReplayFast.packedGroup 6 0xc544068701101612a4400872d1c42201c3cd8667098620a419b8105064a0c9c24584870dda02bc0d0863b04764b143a380330e9104362738980820b130c27c4033a47e00cc0a540fd901a206c71840f9818e0dec01b40f7836200da062c01101d6031427881530d320dec26584b11b31031627181530d320c7c0628961018e0a4a062ce3f018a00da075c0370091032618a8a8281630c6c06240ad80aa054c17b820d0002057a053c1531ae9028e34e800106d1024683a805080ef024c2688b4880bb02445b8807700ba2baa03bc07709c204da02ec0a3212e204c778805c812301dc271813680ef13c4199405da6362c72022ce0b1d1a384a013d2131f6e092a012d209109d00762ff85db0736070c12085650a020eac1d683e9045201140c4808880331a0440388151fee471200ac0570091001e00d85e10172024403b80190e72424c0fd8025097a017400384c5004e141c075400780361784849873903f602e4048801900ee009425e805d0c92005432b80ad0162001c26480eb0a121ffc00e83b11a9d017632483512526440a012c01b0bc202e4048801901620a2439c909303f607543f380411aae345c6628da7004a029c0cd80f700ba03e4708810501921c34716873506a2147c0b740f98bc2345c39c801b212607ec6d380f70fce01040cd80b1198a029c01280b90122006414481ff03aa33d470280f9071e064c1c988050fd2385429b852116622b0c070816081f31784047873880bb0db41a58e0506f20ddc02e40f784ce09b400f8dd080bb383402e8e10818743ac00dc01b1041022604482588007000c06140f58006087a077c003067903ae00183b681cf000c41640dd80061e3a06dc0030f25036600187be81af000c17940d380060a2a067c0030299033600193388197000c7cb40c780060c2205fc00311cd02ee0018aec816f000c56c40a380062dba04fc003170d02760018a5c812f000c50f409580062d2a049c0031769022e0018b72810b000c5d6408180062daa03fc003161901ee0018adc80f3000c5d9407580062a02035c003174901960018a2680b7000c5ae405980062d0a02bc003060d013e00184dc808b088c0864039804e02ea01bc003061900c60518f92805b028c0a8401d82561a0c665813b1921006e0328cd1025e3172008c00300f500263b786ec800700dc00181530036007401680110ce200242779153008a1a3421581e1006218d41ef84bf096a016c14f82070182001c200840b15c500c6001802d001213bc00e8153039d00260018153003a00c46b7800300360044348800901ae006c0018011001200c4348867104d610ec01b8153003a00b423e8039096a04f201cc00303b20b8c0e9832d016e039c0a040318006006c008867108760d9404f8030806f000c049803700fa006c022815b00ae07643388153003a00b427784b10d22002412180d70d72157402780e30071013e50686f1140900de001802d006e13bc0278037000600b402c842b012619c40a9801b0d1a078403e83df00b60a7c071879d047e3db2027c04f006e000c0498671003600b4035868d097212d41fa863480d7000c277404f809e000c04984b50dc1013e01b8003005a016421580930ce2054c00d807d09de1a340f080cf009e016a01bc003005a016421580930ce2054c00d8691006e0f7c03e8d71009f14d414f40378006024c3388205006e000c0498009087619c40a9801d0252013a01bc003012619c4274843b00b200b401b921b075a0eac1f64037801219c4135824d0d2210ec001802d0856054c00d801d023a03641fa8127060643f41d685e5056200dc2f58d7b040e145408a40598006454c049401b805a000c00d83e6809f00b400184d9096a10ac69d80d31af5006e00d84b100b1011627486710d1a07848a9802d0bae203c2fd841102b607649aa81fd0966033c25880ff009e037420140398252336a00ec02d061e000c035807509de1a7c03c80390ce20114018831100060c545358a4502a60c0c1cd8a83080e007434b407589d201ac187802d00ea19c43468625101e454c0f08139096a000c215830f00fe1f2a035c03100060154187806a80ff000c1824079805a000c1f340458b7616cc1d683ab13b60fac022843f055100b603a802d00621b6c1d384b121fe0fbc0bc40758062000c02a403180061bba016c02d01fa000c00d8010805b000c0a9803104e600b2018c00303b204fa016c07509d6139c016801b08aa021401889e280eb000c140801080d701ac1de402d874e43fc133802d06060122016c26f000600b201cc039062a0c444e94039807201c618a8311150d00de348867104260a5c117847d006e4df202dc2b70f71013e27480fd09661a3427591530ce2175c2fd841100ae056c201935509620c0c0fe81c901fe059201cc0030d4200b613380108007138c0014027819638b41cc8e028007000c027807109ae169c00d81d10605000e0278419004e01c400184d7003600e401680ef012a1384995402d89ae006c03a80e3010a00b44ba8ac30ee205ac3f0808719a6016c6f2402d89ae021400d802d0ed21f8201cc419004e01c426b801b24ea46541a9801b00ea00ac08c808a800701c401384d70036000c0eb81d909be0214018c03913bd000e038802708321a0426b801b010a254c895804913be0c0c2eb80310bfe))) (q (q (ReplayFast.packedGroup 6 0x9740e382f9023a39244f2928b00aa137c065808109c205a402a8315225241341188509012e0262013c1c704ba0be44f2928b0ab202041fe802700ca021404982c30ace198c9618fdb0ff6060438083290462499c031919d0066374a013d28b0102279412e81c705f2047412f85c30d9e202c395802700ee17140994027a516097c0e38e4913ca02042e186cf100e1ebc2ac825d05f2015426f84e1004e286c5b382c30e9a2cfa013c5c30d9e201c3d788090f9e040c96792c3046206041608027044901863ed87d91c823bc47108ebf0c6618f434483bf05ba0272019c0610066087403a400f8bda159c00740098a1200243bb80948133077c0144025821600aa00ec1970049000600e8000812f183408440098012000204ac60d0151023e9828000810f1834932408181ea000203fc565000101f61ec800080f320f400040758c1a082a035c60d26ed015e3068864809f18341ae404d8c1a38aa025c38d000100fe30690ec806718342c740318c1a161a014c62f0001002e12e80d6801301340364003875603fa000c0010052000c0d889f309d22d1418a800b01fa29343808205064a0b0c043867316623de44008e2109ce425c57140038002000c8308b448007000458d800900022634001800100523c0c18a88131de209d47ff8a4d0cb600fa004c00100522c6c0018f0310263bc47bc8b310ce600fc0008b1b000600a4526816d009627ca001c0010052021c0248315000605c45264003800200a4050898d05f61dc44f940018052000c26186670da22034380880b095213c427b847f0912021c004830f064a0b0402486fb24464264094800100ad002600184f11fea000c01484c30cce1b4440584a909ee122404383d5000613c4188802909861c0c7a980c88007000c0198031001200a40278315263603f440087011c420c9c780823102ba2d82027c003001200a45318f02806300c401484d120ca000c004803314b23bd401440318006002413f80288007138c0014009809e00c49458029001242c44038f1b00620004019804f16da000c2ac803f09c22e9c0438761161d00c651080e30052134400183c50062465468b404f80662db40148a83023e1344333831109f6292406080090fe22884025808709061a14352855d08e62e6c8718597174d012e12a800100961e6434980e9059a417406a82bb087e0e4c02192ab02861f442c5403389be000e019800300d600a40a9827f06222e241e6831f009e35fa019c00300d629940a9803305f6281c0719099006333948c58785006100ce84c80a6800701ac0148667134a174485888011cd6000c5c48e5714ca2e242ac803316f9000e4d280750006299203ac1bd265d01ae2688028806700a436a9145100100a6014803300f2137c273807f00d604740d88097062a425c4098e412102391c03a406b9ea600a40d88097006601e403a831709ce01fc0a283f300f100ce27480298052023c014803309c2027a019c03300ea0294040405989720b6a019c0290632181c03c831509c23fd2014c08100fe016403c80290066047418a908b1032206c2ac83190e5e1c040358149028e172c04c80f103020ad411282c106450166014869909c602c404f80970102016407790850ebe105a014c07500fe00cc0408311252e01f48ef906100d601e434585f521161d0c2e58029102e20543208181012e1f3c78d80950fa6118c04386a326f100ce019906100f1023e275807880670204344808f00661bb440c84a902420162047c09f09c2023c03f40a584ae0162019c3130065023e0408315011e06040c785cb00d5023e7a980750bee02040478029012d023e04085f70d120c5475e88151e3601f4047409584aa1a4c07482cd086e173c15d408f84aa016421c835f08ce021c078823c80fb02041aa835902aa01aa03dc3c50fc101c6000804b8d26445c82e804b03c100ce7a98074805f17048e78444804b01ec26780948033009439c401396920b6403880930092252c4a3801100ae004c08f931b09a2099c043880b101a0954395870125e604cc19283270156037c07082c103421ed416481770eaa2e7c77f856f0a35004e0248057003a0042004c0c5015e00240478315006610ec03e89851e06206440d84a90e020c941608013244611fc0874013806610ec4c2800900fa02944c74009818a02bc004808f09be0c540198437130a263c92d8f030cba026c96b811b00320914409898d04623c6c0cb8ef1084618c489884e1131625f42b983591f71002604784df09e20c5401986a101ca10dc413882b130a1a247818009102a204c40d8f1b1de21c047bc86d3064a12640e5802f03421384009897d131a08e490f898b0ae60d642b48f3b08c5039605780c5809219fc327808f062a031407b8a730dda204c778819701c903de04780c509be00dc063867f062a00cc091812501ee0e8427086ed10263bc47bc81cb02ea177c4c2897d0aba11b42b98547131503de04784df0066261478188131de21b4c01740c5818e023c18a8153018a047482640c5806e02b406340af81f20122047c033018a264a019d31b018a202c2548033011e130c842899f01ee0122047c04901ee00cc06289ab078a0314019899f009200dc2688d9924ea023c708848320ba270a019c8011c420c543dd8f03006602bc26f84e112fd02be08689948067) (ReplayFast.packedGroup 5 0x740138c6b0eca08c4083876b09e2008c1ce8d951ada076c65385811b1a0dcc20982ad0e26133c03740278a12366200ec4bb0082069c06c40138a1235e2007c5091af248ec284800f21d61702007c4df24761414284800f06160fc493881fb00e647d41e180bd0dee108425c8013003a048c01086c102e60ce40234021850a170200ec0150492039a009c5c1004e07ba007c50900f500261e291b70a21001626f84e309c214242838503000e000c909877505462d5400280391a720024013808701b61c542ae800f006620da007c01d001e17740cb80ce801f17bc06687530d121ba440b88150f621ebc9708e2f076a082405b400980062d543ba80070a06141c28480090d8206a438a40098a12141c281800316aa1dd401c8005097244f429581b4800b49d428485070a06000c5aa8775007243f41a54003a4ea004c27084df0a06493400185070a12001408b81110012003c01c82550522194c0fd90928013044408b810b00be141c27080530d2612040cc86c107720aa486e8449001216ec1d68020800b141c002905d005500160469275007a02cc28485030026001c88580830082138426f924d0a0e003c01c83b300ca028c00287ff012e183c0224013a00248bc1dc40078026142428180070222034488580788027140c0098b550eea213a009c4e109c6137c284850316aa0a8c3ba9213002620dc3c183150039004e03f80d8801f01d400a4001878a009c034801504aa070c27884e1000243f48ef816906d6003c009802d007600c403280970a0e34d42398e15008a384c01a810100ba02fc04580bb00b61a04894840908ca08dc3304031878a01440368d991b3646dc01f8d7901ce1542016c4e1004e00542848d9b009e39c41c88031246205dc73c80fb07ad003e0138015000201a41e290fd09c2477c01683ff0a12003c08e8050805b009c00a800100d20f1487e84e123be0134028927500ca025c0168473032e0d3c1d0859e809b009c00a800100d20f1487e84e123be047425d800f00c211cc0268e7880c30124018807700c601842f393030b3e07d41a787d500ce39fa030c031032e09ec9398e148077364404b8e0e8027157423980dc801f099c01381d50b86003c2f7831503ee0184134803b0519003e0078013150d003e2e191c5100239ac40487b1001e09a48d985a10c2215742b689ba80a3014407640778cba08aa005c00b002901d601380ea80d306c400a40658216053c05c82a30a06030a013c319004d00860c68020809b025c026806900d900ce173884e804f00cc0134063877e200471085c3062a3d8484b809b160900ce019928b04be09dc04040338ab2)) (q (ReplayFast.packedGroup 4 0x13a003c3c500061424004800b0222442c341807900fa001a005c0050006142404683c50002002c00d909323ca02e400b8e870f6a03cc0bd927b0a5e208c014400b84aa06a41478f53018d000e00280028013000407540058012002c09183c5001a000400780d9000a01b48de80010b823aac3f04005897200040078037085e00241e2800d011a4824002808f00d6025c38a400f80120f1400080191af1002600687750011002e008800180020122001c3c500a10006830800300020154001c6930006054c005801500b2095416680270039002e001800b02a61a4c17d81c713ca13bc025800f096a0b9c1f0918b0fc219cc17681ff004200bc2e088610d82015c048400f82a6004c0284003801e141c82e8015003e0094911849f05ce29cc001400f8056097417d800b005a035c007806d0972472410181b4805b00ac1e282e700a100ae0058693002a0954166905d09fe01642f08283214e1f5c05a840c8017137c1d2801513ca0c6421d8153001612d46cc848501a5009e349804320b9008e1328028803b039c7b6400b81d2002a009c1531af212c402a80e9096a3d4c00a400d8a120f140078013003a1f8403980bd1d020b9c2389297002a022400682a10521007626f800f00260b9c94b91eb002a48ec2828509078a43ac747885f0506) (ReplayFast.packedGroup 2 0x490006000402a80c7006e00240564003800a001c3ba83c5000a0004003920900061a4c25c80f9109d002606c8070800f000c3498005000212e407c8d78800b000c0008f53002a031c2194003800a0f1400185090012002c0888683029e442c01180070146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28562 : (runProg 6 (evenMask 217) (s28562,get4 s28562 0) p28562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s28562 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1124,Z5387,Z1124,Z1124⟩,⟨Z2032,Z6402,Z2032,Z2032⟩,⟨(R u117 Z2843 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4420,Z228,Z228⟩,⟨Z1330,Z5582,Z1330,Z1330⟩,⟨Z2243,(R (R Z6862 u64 64) u128 128),Z2243,Z2243⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z555 4),Z4671,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1544,Z5742,Z1544,Z1544⟩,⟨(R u111 Z2482 111),(R Z7132 u30 30),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3339⟩,⟨⟨Z917,Z5141,Z917,Z917⟩,⟨(R u68 Z1848 68),Z5845,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,(R (R (R Z7460 u16 16) u64 64) u128 128),Z2706,Z2706⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1173 87),Z5414,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2067,(R Z6546 u30 30),Z2067,Z2067⟩,Z2898⟩,⟨⟨(R Z329 u79 79),(R Z4516 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1374 91),(R Z5669 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2285,(R Z6940 u16 16),Z2285,Z2285⟩,Z3052⟩,⟨⟨(R u14 Z607 14),Z4692,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u32 Z1611 32),(R Z5760 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,(R Z7194 u16 16),Z2576,Z2576⟩,Z3428⟩,⟨⟨(R u4 Z987 4),Z5172,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5862,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2729 53),Z7518,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4186,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1212 87),Z5539,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2137,Z6694,Z2137,Z2137⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z378 68),(R Z4570 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z5693,Z1394,Z1394⟩,⟨Z2359,Z7027,Z2359,Z2359⟩,(R Z3103 u128 128)⟩,⟨⟨(R u15 Z722 15),Z4720,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1723,(R Z5783 u106 106),Z1723,Z1723⟩,⟨Z2634,(R Z7302 u16 16),Z2634,Z2634⟩,Z3530⟩,⟨⟨(R u53 Z1043 53),Z5190,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1950,Z6054,Z1950,Z1950⟩,⟨(R u53 Z2754 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4300,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5566,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z6784 u16 16),Z2198,Z2198⟩,(R u57 Z2949 57)⟩,⟨⟨(R u14 Z453 14),Z4604,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1472 u30 30),(R Z5711 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R Z7076 u16 16),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u65 Z840 65),Z5108,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5807,Z1808,Z1808⟩,⟨Z2668,(R (R (R Z7410 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3595⟩,⟨⟨(R Z1101 u30 30),Z5360,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1984,(R Z6302 u16 16),Z1984,Z1984⟩,⟨(R u117 Z2786 117),(R Z7750 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1156 87),Z5400,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2040,(R (R Z6446 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7829 u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z257,Z4480,Z257,Z257⟩,⟨Z1334,Z5586,Z1334,Z1334⟩,⟨Z2254,(R (R Z6877 u64 64) u128 128),Z2254,Z2254⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z574 68),Z4678,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5746,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2489 111),(R (R Z7144 u64 64) u128 128),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3353⟩,⟨⟨(R u91 (R u87 Z954 87) 91),(R Z5151 u106 106),(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R u68 Z1857 68),Z5849,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2714,(R Z7468 u16 16),Z2714,Z2714⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4150 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1178 87),Z5521,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2076,(R (R Z6626 u64 64) u128 128),Z2076,Z2076⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z341 4),Z4534,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1379 91),Z5674,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2291 u106 106),(R (R Z6958 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u14 Z657 14),Z4700,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5771 u106 106),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2585,(R (R (R Z7201 u16 16) u64 64) u128 128),Z2585,Z2585⟩,Z3455⟩,⟨⟨(R u68 Z1002 68),Z5176,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z5866,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4268,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1224,(R Z5545 u106 106),Z1224,Z1224⟩,⟨Z2143,(R Z6721 u30 30),Z2143,Z2143⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z392 1),(R Z4579 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1418 u27 27),Z5697,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u14 Z2363 14),(R Z7038 u16 16),(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),Z4726,(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,⟨Z1744,(R Z5787 u106 106),Z1744,Z1744⟩,⟨Z2645,(R Z7358 u30 30),Z2645,Z2645⟩,Z3550⟩,⟨⟨(R u117 Z1059 117),(R Z5330 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z6122,Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R (R Z7711 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4308,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1291,Z5570,Z1291,Z1291⟩,⟨(R u111 Z2216 111),(R Z6791 u16 16),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4614,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1479,(R Z5716 u106 106),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z879,Z5127,Z879,Z879⟩,⟨Z1816,Z5811,Z1816,Z1816⟩,⟨Z2672,(R (R (R Z7433 u16 16) u64 64) u128 128),Z2672,Z2672⟩,Z3615⟩,⟨⟨Z1107,Z5370,Z1107,Z1107⟩,⟨Z2007,(R Z6318 u16 16),Z2007,Z2007⟩,⟨Z2805,(R Z7759 u30 30),Z2805,Z2805⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1161 87),Z5404,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2052,Z6474,Z2052,Z2052⟩,⟨(R Z2880 u64 64),(R (R Z7845 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z4496,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1338,Z5660,Z1338,Z1338⟩,⟨Z2259,(R (R Z6900 u64 64) u128 128),Z2259,Z2259⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z583 68),Z4684,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5750,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2506 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3373⟩,⟨⟨Z970,(R Z5155 u106 106),Z970,Z970⟩,⟨(R u68 Z1863 68),Z5854,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2718,(R (R (R Z7478 u16 16) u64 64) u128 128),Z2718,Z2718⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4165,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,Z5526,Z1182,Z1182⟩,⟨Z2080,Z6646,Z2080,Z2080⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z361 68),Z4548,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1386 91),Z5678,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6981 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3092⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4704,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R Z5775 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,(R (R Z7282 u64 64) u128 128),Z2606,Z2606⟩,Z3488⟩,⟨⟨(R u68 Z1010 68),Z5180,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,Z5870,Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4275 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1253 57),(R Z5549 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z6743,Z2151,Z2151⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z422 65),(R Z4583 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1430 91),Z5701,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u14 Z2367 14),(R (R Z7067 u64 64) u128 128),(R u14 Z2367 14),(R u14 Z2367 14)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4732,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1763 u106 106),Z5798,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2656,Z7384,Z2656,Z2656⟩,Z3568⟩,⟨⟨(R u117 Z1067 117),Z5337,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R u53 Z2762 53),(R (R Z7729 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4378,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1311 u30 30),Z5574,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u111 Z2222 111),(R (R Z6828 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 Z2973 121)⟩,⟨⟨Z493,Z4650,Z493,Z493⟩,⟨(R Z1495 u125 125),Z5732,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2454,(R (R Z7117 u64 64) u128 128),Z2454,Z2454⟩,(R Z3237 u47 47)⟩,⟨⟨Z895,Z5132,Z895,Z895⟩,⟨(R u4 Z1825 4),Z5815,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,(R (R Z7447 u16 16) u30 30),Z2680,Z2680⟩,Z3620⟩,⟨⟨Z1114,(R Z5377 u106 106),Z1114,Z1114⟩,⟨(R u111 Z2012 111),(R Z6334 u16 16),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2809 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1165 87),Z5409,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2062,(R (R Z6529 u64 64) u128 128),Z2062,Z2062⟩,Z2891⟩,⟨⟨Z281,Z4504,Z281,Z281⟩,⟨(R u91 Z1369 91),(R Z5665 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2268,(R Z6917 u16 16),Z2268,Z2268⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z590 68),Z4688,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z5755 u106 106),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3417⟩,⟨⟨(R u4 Z980 4),Z5161,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1877 53),Z5858,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2724 53),(R (R (R Z7485 u16 16) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4170,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1202 32),Z5531,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2086 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z371 68),(R Z4562 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1390 91),Z5689,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z7015 u64 64) u128 128),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4712,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1706,(R Z5779 u106 106),Z1706,Z1706⟩,⟨Z2610,(R Z7296 u16 16),Z2610,Z2610⟩,Z3500⟩,⟨⟨(R u68 Z1016 68),Z5185,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,(R Z5990 u30 30),Z1945,Z1945⟩,⟨(R u117 Z2748 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4291,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1270 121),Z5555,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2160,(R (R Z6763 u64 64) u128 128),Z2160,Z2160⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u65 Z430 65),(R Z4587 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5705,Z1447,Z1447⟩,⟨(R u109 Z2382 109),(R (R Z7072 u16 16) u30 30),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3203⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5082,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1782,Z5802,Z1782,Z1782⟩,⟨Z2663,(R (R Z7397 u64 64) u128 128),Z2663,Z2663⟩,Z3589⟩,⟨⟨Z1082,Z5354,Z1082,Z1082⟩,⟨Z1974,(R Z6234 u16 16),Z1974,Z1974⟩,⟨(R u117 Z2782 117),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4404,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1325,Z5578,Z1325,Z1325⟩,⟨(R u111 Z2233 111),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z541 u79 79),Z4666,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1499 u125 125),Z5736,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z7126,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,Z3317⟩,⟨⟨Z911,Z5136,Z911,Z911⟩,⟨(R u4 Z1833 4),Z5841,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,(R (R (R (R Z7452 u16 16) u30 30) u64 64) u128 128),Z2697,Z2697⟩,Z3642⟩,⟨⟨Z1118,(R Z5381 u106 106),Z1118,Z1118⟩,⟨(R u111 Z2021 111),(R Z6362 u30 30),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2833 117),Z7798,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1125,Z5397,Z1125,Z1125⟩,⟨Z2033,Z6430,Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z243 14),Z4472,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1331,Z5583,Z1331,Z1331⟩,⟨Z2245,(R (R Z6868 u64 64) u128 128),Z2245,Z2245⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z560 4),Z4672,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5743,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2484 111),(R Z7133 u30 30),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3341⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5142,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u68 Z1851 68),Z5846,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2709,(R Z7462 u16 16),Z2709,Z2709⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4142,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1175 87),Z5415,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2070,(R Z6562 u30 30),Z2070,Z2070⟩,Z2901⟩,⟨⟨Z334,Z4528,Z334,Z334⟩,⟨(R u91 Z1375 91),(R Z5670 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2287,(R Z6941 u16 16),Z2287,Z2287⟩,Z3072⟩,⟨⟨(R u109 Z644 109),Z4694,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5768 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2581,(R Z7196 u16 16),Z2581,Z2581⟩,Z3430⟩,⟨⟨(R u4 Z989 4),Z5173,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z5863,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4188,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1215 87),Z5540,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2138,(R (R Z6698 u64 64) u128 128),Z2138,Z2138⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z379 68),(R Z4572 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1407 32),Z5694,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2360,(R (R Z7030 u64 64) u128 128),Z2360,Z2360⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4722,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1726,(R Z5784 u106 106),Z1726,Z1726⟩,⟨Z2635,(R Z7303 u16 16),Z2635,Z2635⟩,Z3531⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z5191,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R u53 Z2755 53),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4302,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),Z5567,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),(R Z6786 u16 16),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u14 Z459 14),Z4606,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1474,(R Z5713 u106 106),Z1474,Z1474⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z7077 u16 16),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u65 Z845 65),Z5109,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5808,Z1813,Z1813⟩,⟨Z2669,(R Z7423 u16 16),Z2669,Z2669⟩,Z3596⟩,⟨⟨Z1103,Z5362,Z1103,Z1103⟩,⟨(R Z1998 u47 47),(R Z6306 u16 16),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2787 117),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1157 87),Z5401,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2044,Z6462,Z2044,Z2044⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z7832 u64 64) u128 128),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z264,Z4488,Z264,Z264⟩,⟨Z1335,(R Z5653 u106 106),Z1335,Z1335⟩,⟨Z2255,(R (R Z6880 u64 64) u128 128),Z2255,Z2255⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z577 68),Z4680,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1551 u78 78),Z5747,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2493,Z7148,Z2493,Z2493⟩,Z3355⟩,⟨⟨(R u87 Z956 87),(R Z5152 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1859 68),Z5850,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R Z7470 u16 16),Z2715,Z2715⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4151 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1179 87),(R Z5522 u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2077,Z6630,Z2077,Z2077⟩,Z2908⟩,⟨⟨(R u4 Z346 4),Z4536,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1381 91),Z5675,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2292 u106 106),(R (R Z6970 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u14 Z659 14),Z4701,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1659,(R Z5772 u106 106),Z1659,Z1659⟩,⟨Z2600,(R (R Z7237 u64 64) u128 128),Z2600,Z2600⟩,Z3456⟩,⟨⟨(R u68 Z1004 68),Z5177,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5867,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2738 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4270,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1234 u96 96),(R Z5546 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2145,Z6727,Z2145,Z2145⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z415 65),(R Z4580 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1422 91),Z5698,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u14 Z2364 14),(R (R Z7052 u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3158⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),Z4727,(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,⟨(R Z1760 u106 106),(R Z5788 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,(R (R (R Z7361 u30 30) u64 64) u128 128),Z2646,Z2646⟩,Z3563⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5333,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1965,(R (R Z6166 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2759 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4310,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1296,Z5571,Z1296,Z1296⟩,⟨Z2219,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2219,Z2219⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z490 u106 106),Z4616,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1481,Z5722,Z1481,Z1481⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z7085 u30 30),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,(R Z3233 u64 64)⟩,⟨⟨Z882,(R Z5128 u106 106),Z882,Z882⟩,⟨Z1817,Z5812,Z1817,Z1817⟩,⟨Z2674,(R Z7439 u16 16),Z2674,Z2674⟩,Z3616⟩,⟨⟨Z1108,(R Z5373 u106 106),Z1108,Z1108⟩,⟨(R u111 Z2008 111),(R Z6322 u16 16),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2806,(R (R (R Z7762 u30 30) u64 64) u128 128),Z2806,Z2806⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1162 87),Z5405,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2053,Z6486,Z2053,Z2053⟩,⟨(R Z2881 u64 64),(R (R Z7848 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z277,Z4498,Z277,Z277⟩,⟨Z1339,Z5661,Z1339,Z1339⟩,⟨Z2264,(R Z6902 u16 16),Z2264,Z2264⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z586 68),Z4685,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),Z5751,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7166 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩,⟨⟨(R u4 Z973 4),(R Z5156 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z5855,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R Z7479 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4166,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1196 32),Z5527,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2081,(R (R Z6650 u64 64) u128 128),Z2081,Z2081⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z365 68),Z4551,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1387 91),Z5679,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R (R Z6991 u64 64) u128 128),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3093⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4706,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R Z5776 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R (R Z7289 u64 64) u128 128),Z2607,Z2607⟩,Z3489⟩,⟨⟨(R u68 Z1012 68),Z5181,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4276 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1254 57),(R Z5550 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2154,Z6744,Z2154,Z2154⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z424 65),(R Z4584 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1435,Z5702,Z1435,Z1435⟩,⟨(R u14 Z2368 14),(R Z7068 u16 16),(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z5076,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1764 u106 106),Z5799,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2659,(R (R Z7387 u64 64) u128 128),Z2659,Z2659⟩,Z3569⟩,⟨⟨(R u117 Z1069 117),Z5339,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6218,Z1971,Z1971⟩,⟨(R u53 Z2763 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4382 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1313 u30 30),Z5575,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2224,(R (R Z6838 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z517 u27 27),Z4652,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1496 u125 125),Z5733,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2465,Z7120,Z2465,Z2465⟩,(R u111 Z3256 111)⟩,⟨⟨Z897,Z5133,Z897,Z897⟩,⟨(R u4 Z1827 4),Z5816,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,(R (R Z7448 u16 16) u30 30),Z2681,Z2681⟩,Z3633⟩,⟨⟨Z1115,(R Z5378 u106 106),Z1115,Z1115⟩,⟨(R u111 Z2014 111),(R Z6342 u16 16),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2817 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1166 87),Z5411,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2064,(R (R Z6530 u64 64) u128 128),Z2064,Z2064⟩,Z2892⟩,⟨⟨(R Z304 u23 23),Z4506,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u91 Z1370 91),(R Z5666 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2274,(R Z6934 u16 16),Z2274,Z2274⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z592 68),Z4689,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1592 91),(R Z5757 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7173 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3420⟩,⟨⟨(R u4 Z982 4),Z5162,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1893 u45 45),Z5859,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2725 53),(R (R (R Z7488 u16 16) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4174,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1205 u23 23),Z5535,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6674,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z372 68),(R Z4564 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1391 91),Z5690,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z7021 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z716 15),Z4714,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,(R Z5780 u106 106),Z1712,Z1712⟩,⟨Z2611,(R Z7298 u16 16),Z2611,Z2611⟩,Z3505⟩,⟨⟨Z1023,Z5186,Z1023,Z1023⟩,⟨Z1946,Z6006,Z1946,Z1946⟩,⟨(R u117 Z2751 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4294,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),Z5556,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,(R Z6769 u30 30),Z2161,Z2161⟩,Z2946⟩,⟨⟨(R u65 Z431 65),(R Z4588 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z5706,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2388,(R Z7073 u16 16),Z2388,Z2388⟩,Z3204⟩,⟨⟨(R u1 Z814 1),Z5085,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5804,Z1787,Z1787⟩,⟨Z2665,(R Z7399 u16 16),Z2665,Z2665⟩,Z3591⟩,⟨⟨Z1088,Z5356,Z1088,Z1088⟩,⟨Z1975,Z6246,Z1975,Z1975⟩,⟨(R u117 Z2783 117),(R Z7743 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4406,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1326,Z5579,Z1326,Z1326⟩,⟨Z2235,(R (R Z6855 u64 64) u128 128),Z2235,Z2235⟩,(R u121 Z2981 121)⟩,⟨⟨Z546,Z4668,Z546,Z546⟩,⟨Z1531,Z5737,Z1531,Z1531⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R Z7127 u64 64) u128 128),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,Z3331⟩,⟨⟨Z913,Z5137,Z913,Z913⟩,⟨(R u4 Z1834 4),Z5842,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,(R Z7455 u16 16),Z2699,Z2699⟩,Z3644⟩,⟨⟨Z1119,Z5383,Z1119,Z1119⟩,⟨(R u111 Z2023 111),Z6370,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2834 117),Z7799,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,Z5398,Z1126,Z1126⟩,⟨Z2036,Z6434,Z2036,Z2036⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7814 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4474 u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1332,Z5584,Z1332,Z1332⟩,⟨Z2248,(R (R Z6873 u64 64) u128 128),Z2248,Z2248⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z561 4),Z4674,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1548 u96 96),Z5744,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2485 111),(R Z7135 u30 30),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3351⟩,⟨⟨(R Z941 u27 27),(R Z5148 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),Z5847,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2710,(R Z7464 u16 16),Z2710,Z2710⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4146,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1176 87),Z5416,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2071,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2071,Z2071⟩,Z2904⟩,⟨⟨(R u4 Z335 4),Z4530,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1377 91),(R Z5671 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2289 u106 106),(R Z6942 u16 16),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z645 109),Z4696,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5769 u106 106),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2582,(R Z7197 u16 16),Z2582,Z2582⟩,Z3451⟩,⟨⟨(R u4 Z990 4),Z5174,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),Z5864,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4258,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1218 87),Z5541,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2140,(R (R Z6710 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z2930 121)⟩,⟨⟨Z384,(R Z4574 u106 106),Z384,Z384⟩,⟨(R u32 Z1412 32),Z5695,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u14 Z2361 14),(R (R Z7033 u64 64) u128 128),(R u14 Z2361 14),(R u14 Z2361 14)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R (R u15 Z727 15) u16 16) u47 47),Z4724,(R (R (R u15 Z727 15) u16 16) u47 47),(R (R (R u15 Z727 15) u16 16) u47 47)⟩,⟨Z1729,(R Z5785 u106 106),Z1729,Z1729⟩,⟨Z2639,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2639,Z2639⟩,Z3546⟩,⟨⟨(R u117 Z1056 117),Z5192,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R (R Z6098 u64 64) u128 128),Z1957,Z1957⟩,⟨(R u53 Z2756 53),Z7707,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4303,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1280 121),Z5568,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),(R Z6787 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z2951 57)⟩,⟨⟨Z464,Z4608,Z464,Z464⟩,⟨Z1475,(R Z5714 u106 106),Z1475,Z1475⟩,⟨(R u111 Z2432 111),(R Z7078 u16 16),(R u111 Z2432 111),(R u111 Z2432 111)⟩,(R Z3209 u125 125)⟩,⟨⟨Z859,Z5110,Z859,Z859⟩,⟨Z1814,Z5809,Z1814,Z1814⟩,⟨Z2670,(R Z7428 u16 16),Z2670,Z2670⟩,Z3613⟩,⟨⟨Z1104,Z5366,Z1104,Z1104⟩,⟨Z2000,(R (R Z6310 u16 16) u30 30),Z2000,Z2000⟩,⟨(R u117 Z2788 117),(R Z7754 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1158 87),Z5402,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2046,Z6466,Z2046,Z2046⟩,⟨Z2859,(R (R Z7839 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z270,Z4490,Z270,Z270⟩,⟨Z1336,Z5654,Z1336,Z1336⟩,⟨Z2256,(R (R Z6883 u64 64) u128 128),Z2256,Z2256⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z580 68),Z4682,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5748,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2495,(R (R Z7151 u64 64) u128 128),Z2495,Z2495⟩,Z3357⟩,⟨⟨(R u91 Z958 91),(R Z5153 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),Z5851,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,(R (R (R Z7473 u16 16) u64 64) u128 128),Z2716,Z2716⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4154,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1180 87),Z5523,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2078,Z6634,Z2078,Z2078⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z347 4),Z4542,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1384 91),Z5676,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2293,(R Z6972 u30 30),Z2293,Z2293⟩,Z3086⟩,⟨⟨(R u14 Z661 14),Z4702,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u1 Z1663 1),(R Z5773 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,(R Z7253 u30 30),Z2601,Z2601⟩,Z3460⟩,⟨⟨(R u68 Z1006 68),Z5178,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5868,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2740 117),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4273 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1235,(R Z5547 u106 106),Z1235,Z1235⟩,⟨Z2147,(R Z6733 u16 16),Z2147,Z2147⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z418 65),(R Z4581 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1424 91),Z5699,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2365,(R Z7053 u16 16),Z2365,Z2365⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4728,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1761,Z5796,Z1761,Z1761⟩,⟨Z2648,Z7373,Z2648,Z2648⟩,Z3564⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5335,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1966,(R Z6174 u16 16),Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z7723,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3787⟩⟩,⟨⟨⟨Z175,Z4312,Z175,Z175⟩,⟨Z1302,Z5572,Z1302,Z1302⟩,⟨(R u111 Z2220 111),(R (R Z6805 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4618,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1484,Z5723,Z1484,Z1484⟩,⟨(R u111 Z2444 111),(R (R Z7094 u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z885,Z5129,Z885,Z885⟩,⟨Z1818,Z5813,Z1818,Z1818⟩,⟨Z2677,(R (R (R Z7443 u16 16) u64 64) u128 128),Z2677,Z2677⟩,Z3618⟩,⟨⟨Z1110,(R Z5375 u106 106),Z1110,Z1110⟩,⟨Z2010,(R Z6326 u16 16),Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1163 87),Z5407,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2056,(R (R Z6490 u64 64) u128 128),Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z279 u78 78),Z4500,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1340,Z5662,Z1340,Z1340⟩,⟨Z2266,Z6910,Z2266,Z2266⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z587 68),Z4686,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5752,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7168,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩,⟨⟨(R u4 Z976 4),Z5158,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4167,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1197 32),Z5528,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2082,Z6654,Z2082,Z2082⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z366 68),Z4552,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1388 91),Z5687,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3094⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4707,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5777 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R (R Z7292 u64 64) u128 128),Z2608,Z2608⟩,Z3495⟩,⟨⟨(R u68 Z1013 68),Z5182,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,Z5872,Z1939,Z1939⟩,⟨(R u117 Z2745 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4288,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5552,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2157,(R (R Z6747 u64 64) u128 128),Z2157,Z2157⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z427 65),(R Z4585 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1436,Z5703,Z1436,Z1436⟩,⟨(R u109 Z2376 109),(R Z7070 u16 16),(R u109 Z2376 109),(R u109 Z2376 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5078 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨Z2660,(R (R Z7391 u64 64) u128 128),Z2660,Z2660⟩,Z3585⟩,⟨⟨Z1076,Z5352,Z1076,Z1076⟩,⟨Z1972,Z6226,Z1972,Z1972⟩,⟨(R u117 Z2780 117),(R Z7736 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4398,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1319,Z5576,Z1319,Z1319⟩,⟨(R u111 Z2228 111),(R Z6843 u30 30),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z529 91),Z4660,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1497 u125 125),Z5734,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2475 u47 47) u64 64),Z7123,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R u111 Z3257 111)⟩,⟨⟨Z899,Z5134,Z899,Z899⟩,⟨(R u4 Z1828 4),Z5838,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,(R (R Z7449 u16 16) u30 30),Z2693,Z2693⟩,Z3637⟩,⟨⟨Z1116,(R Z5379 u106 106),Z1116,Z1116⟩,⟨(R u111 Z2018 111),(R (R (R Z6346 u16 16) u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2818 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1169 87),Z5412,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2065,(R Z6534 u30 30),Z2065,Z2065⟩,Z2895⟩,⟨⟨(R u87 Z310 87),Z4510,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u91 Z1372 91),(R Z5667 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2276,(R Z6937 u16 16),Z2276,Z2276⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨(R u87 Z1594 87),(R Z5758 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7191 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩,⟨⟨(R u4 Z984 4),Z5163,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z5860,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),Z7508,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4178,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1209 87),Z5537,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6682,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z373 68),(R Z4566 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1392 91),Z5691,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7023,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u15 Z717 15),Z4716,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1718,(R Z5781 u106 106),Z1718,Z1718⟩,⟨Z2613,(R Z7299 u16 16),Z2613,Z2613⟩,Z3506⟩,⟨⟨(R u53 Z1032 53),Z5187,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,(R (R Z6026 u64 64) u128 128),Z1948,Z1948⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7681 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4296,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5557,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,(R (R Z6778 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z2947 57)⟩,⟨⟨Z436,Z4600,Z436,Z436⟩,⟨(R Z1470 u30 30),Z5707,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7074 u16 16),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u1 Z817 1),Z5103,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨Z2666,(R Z7400 u16 16),Z2666,Z2666⟩,Z3593⟩,⟨⟨(R Z1098 u30 30),Z5357,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1976,(R Z6294 u16 16),Z1976,Z1976⟩,⟨(R u117 Z2784 117),(R Z7744 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4410,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1327,Z5580,Z1327,Z1327⟩,⟨Z2239,Z6858,Z2239,Z2239⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z548 4),Z4669,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1533,Z5740,Z1533,Z1533⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7128 u30 30),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3333⟩,⟨⟨Z914,(R Z5138 u106 106),Z914,Z914⟩,⟨(R u4 Z1836 4),Z5843,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2703,(R Z7456 u16 16),Z2703,Z2703⟩,Z3649⟩,⟨⟨Z1120,Z5384,Z1120,Z1120⟩,⟨Z2026,Z6394,Z2026,Z2026⟩,⟨(R u117 Z2835 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,Z5399,Z1127,Z1127⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R u117 Z2846 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z251,(R Z4476 u106 106),Z251,Z251⟩,⟨Z1333,Z5585,Z1333,Z1333⟩,⟨Z2253,Z6874,Z2253,Z2253⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z566 4),Z4676,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5745,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3352⟩,⟨⟨(R u91 (R u87 Z948 87) 91),(R Z5150 u106 106),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R u68 Z1854 68),Z5848,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2713,(R (R (R Z7467 u16 16) u64 64) u128 128),Z2713,Z2713⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4149 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1177 87),Z5417,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2073,(R (R Z6598 u64 64) u128 128),Z2073,Z2073⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z340 4),Z4532,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1378 91),Z5673,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2290 u106 106),(R (R (R Z6945 u16 16) u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4698,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5770 u106 106),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2584,(R Z7198 u16 16),Z2584,Z2584⟩,Z3452⟩,⟨⟨(R u68 Z999 68),Z5175,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5865,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2736 53),(R (R Z7563 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4266,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1221,(R Z5544 u106 106),Z1221,Z1221⟩,⟨Z2141,(R Z6716 u16 16),Z2141,Z2141⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z389 1),(R Z4578 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1413 32),Z5696,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2362,(R (R Z7036 u64 64) u128 128),Z2362,Z2362⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),Z4725,(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,⟨Z1734,(R Z5786 u106 106),Z1734,Z1734⟩,⟨Z2644,(R (R Z7342 u64 64) u128 128),Z2644,Z2644⟩,Z3547⟩,⟨⟨(R u117 Z1058 117),Z5328,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R Z6110 u16 16),Z1961,Z1961⟩,⟨(R u53 Z2757 53),Z7708,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4306,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,Z5569,Z1288,Z1288⟩,⟨(R Z2215 u47 47),(R Z6789 u16 16),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z487 u78 78),Z4613,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1476,(R Z5715 u106 106),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z7080 u16 16),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3211⟩,⟨⟨Z864,Z5111,Z864,Z864⟩,⟨Z1815,Z5810,Z1815,Z1815⟩,⟨Z2671,(R Z7430 u16 16),Z2671,Z2671⟩,Z3614⟩,⟨⟨Z1105,Z5369,Z1105,Z1105⟩,⟨(R u111 Z2005 111),(R Z6314 u16 16),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2789 117),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1160 87),Z5403,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2047,Z6470,Z2047,Z2047⟩,⟨Z2878,(R (R Z7842 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z275 u78 78),Z4494,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1337,Z5656,Z1337,Z1337⟩,⟨Z2258,(R Z6886 u16 16),Z2258,Z2258⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z581 68),Z4683,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,Z5749,Z1553,Z1553⟩,⟨Z2498,Z7159,Z2498,Z2498⟩,Z3359⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R Z5154 u106 106),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u68 Z1862 68),Z5852,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2717,(R Z7475 u16 16),Z2717,Z2717⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4162,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1181 87),Z5525,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2079,Z6638,Z2079,Z2079⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z353 4),Z4546,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1385 91),Z5677,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2294 u106 106),Z6976,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3087⟩,⟨⟨(R u14 Z670 14),Z4703,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u65 Z1689 65),(R Z5774 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R (R Z7256 u30 30) u64 64) u128 128),Z2602,Z2602⟩,Z3465⟩,⟨⟨(R u68 Z1008 68),Z5179,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z5869,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z7639,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4274 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R Z5548 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2149,(R Z6738 u30 30),Z2149,Z2149⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z421 65),(R Z4582 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1429 91),Z5700,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u14 Z2366 14),(R Z7058 u30 30),(R u14 Z2366 14),(R u14 Z2366 14)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4730,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1762 u106 106),Z5797,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,(R (R Z7376 u64 64) u128 128),Z2649,Z2649⟩,Z3566⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5336,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1968,Z6186,Z1968,Z1968⟩,⟨(R u53 Z2761 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4374,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1310 u30 30),Z5573,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u111 Z2221 111),(R Z6819 u30 30),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4619,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1487,Z5724,Z1487,Z1487⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z7106 u64 64) u128 128),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z890,Z5131,Z890,Z890⟩,⟨(R u4 Z1822 4),Z5814,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,(R (R Z7444 u16 16) u30 30),Z2678,Z2678⟩,Z3619⟩,⟨⟨Z1113,(R Z5376 u106 106),Z1113,Z1113⟩,⟨(R u111 Z2011 111),(R Z6330 u16 16),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2808 53),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1164 87),Z5408,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2059,(R Z6494 u30 30),Z2059,Z2059⟩,(R Z2885 u64 64)⟩,⟨⟨(R Z280 u78 78),Z4502,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1368 91),(R Z5663 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2267,(R (R Z6916 u64 64) u128 128),Z2267,Z2267⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z589 68),Z4687,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1569 15),(R Z5754 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩,⟨⟨(R u4 Z978 4),Z5159,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z5857,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2723 53),(R Z7484 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4168,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1200 32),Z5529,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2083,Z6658,Z2083,Z2083⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z367 68),(R Z4556 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1389 91),Z5688,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z7012,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3098⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4710,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1700 65),(R Z5778 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R Z7295 u16 16),Z2609,Z2609⟩,Z3498⟩,⟨⟨(R u68 Z1015 68),Z5183,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,(R Z5970 u16 16),Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4290,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1268 121),Z5554,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,(R Z6749 u16 16),Z2159,Z2159⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z428 65),(R Z4586 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1446 u96 96),Z5704,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u109 Z2377 109),(R Z7071 u16 16),(R u109 Z2377 109),(R u109 Z2377 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5081,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1777,Z5801,Z1777,Z1777⟩,⟨Z2661,(R (R Z7394 u64 64) u128 128),Z2661,Z2661⟩,Z3586⟩,⟨⟨Z1077,(R Z5353 u106 106),Z1077,Z1077⟩,⟨Z1973,(R (R Z6230 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u117 Z2781 117),(R Z7739 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4402,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1320,Z5577,Z1320,Z1320⟩,⟨Z2230,(R Z6844 u30 30),Z2230,Z2230⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z535 91),Z4664,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1498 u125 125),Z5735,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),Z7124,(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z908,Z5135,Z908,Z908⟩,⟨(R u4 Z1831 4),Z5840,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,(R (R Z7451 u16 16) u30 30),Z2694,Z2694⟩,Z3641⟩,⟨⟨Z1117,(R Z5380 u106 106),Z1117,Z1117⟩,⟨(R u111 Z2020 111),Z6350,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2820 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1172 87),Z5413,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2066,(R Z6538 u30 30),Z2066,Z2066⟩,Z2897⟩,⟨⟨(R u87 Z317 87),Z4512,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u91 Z1373 91),(R Z5668 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2278,(R Z6938 u16 16),Z2278,Z2278⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4691,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u91 (R u87 Z1597 87) 91),(R Z5759 u106 106),(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨Z2560,(R Z7193 u16 16),Z2560,Z2560⟩,Z3424⟩,⟨⟨(R u4 Z986 4),Z5164,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5861,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4182,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1211 87),Z5538,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6686 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z377 68),(R Z4568 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1393 91),Z5692,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,(R (R Z7026 u64 64) u128 128),Z2348,Z2348⟩,Z3102⟩,⟨⟨(R u15 Z719 15),Z4718,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1720,(R Z5782 u106 106),Z1720,Z1720⟩,⟨Z2623,(R Z7301 u16 16),Z2623,Z2623⟩,Z3527⟩,⟨⟨(R u53 Z1041 53),Z5189,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1949,(R Z6042 u16 16),Z1949,Z1949⟩,⟨Z2753,(R (R Z7684 u64 64) u128 128),Z2753,Z2753⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4298,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5558,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2191,(R Z6781 u16 16),Z2191,Z2191⟩,(R u57 Z2948 57)⟩,⟨⟨Z440,Z4602,Z440,Z440⟩,⟨(R Z1471 u30 30),(R Z5710 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R Z7075 u16 16),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u1 Z819 1),(R Z5105 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1805,Z5806,Z1805,Z1805⟩,⟨Z2667,(R (R Z7401 u16 16) u30 30),Z2667,Z2667⟩,Z3594⟩,⟨⟨(R Z1100 u30 30),Z5359,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z6298 u16 16),Z1977,Z1977⟩,⟨(R u117 Z2785 117),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4414,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1328,Z5581,Z1328,Z1328⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,Z2999⟩,⟨⟨(R u4 Z554 4),Z4670,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1535,Z5741,Z1535,Z1535⟩,⟨(R u111 Z2481 111),(R Z7129 u30 30),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3337⟩,⟨⟨Z916,Z5139,Z916,Z916⟩,⟨(R u4 Z1838 4),Z5844,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,(R Z7457 u16 16),Z2704,Z2704⟩,Z3651⟩,⟨⟨Z1122,Z5386,Z1122,Z1122⟩,⟨Z2030,(R (R Z6398 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7804,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28562 ok28562)
