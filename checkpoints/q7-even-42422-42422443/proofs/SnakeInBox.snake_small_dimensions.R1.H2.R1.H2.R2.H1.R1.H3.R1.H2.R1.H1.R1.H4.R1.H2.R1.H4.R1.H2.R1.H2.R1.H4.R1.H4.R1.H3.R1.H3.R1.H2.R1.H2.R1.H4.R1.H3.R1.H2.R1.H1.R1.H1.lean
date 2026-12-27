import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s35139 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1044942872669356052) (lf 90117)) (node (lf 15503532199) (lf 1035953265466703877) (lf 140750642446404) (lf 15503532199)) (node (lf 5973286983) (lf 1135009369000886330) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 124805710577702) (lf 909411) (lf 909411))) (node (node (lf 1646737) (lf 3539325) (lf 8560172038198548529174) (lf 1646737)) (node (lf 26941189349415) (lf 112160789872716) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 117655261069390) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 891789696731086860) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252850316) (lf 1116988373152940039) (lf 1153025968949411872) (lf 7674638256168252850316)) (node (lf 1098981675319574692) (lf 837765193437495342) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885015) (lf 8486529217773582450784) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 78071499751438) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539877081226) (lf 117656804573262) (lf 7010609521500759752752) (lf 8043618172539877081226)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 124804904730644) (lf 827491) (lf 827491)) (node (lf 3293455) (lf 738672804676943892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3342681) (lf 6789095455934860443670) (lf 1597573)) (node (lf 7046897705) (lf 138546787516421) (lf 140753058463836) (lf 7046897705)) (node (lf 15638077641) (lf 1008908578629353530) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 1044959920468590648) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 95668115193863) (lf 6789194537325686030362) (lf 13624270987)) (node (lf 105015240155279) (lf 136350046027854) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151171) (lf 126451354222670) (lf 5839151171) (lf 5839151171)) (node (lf 8389599349) (lf 6789122472035066576908) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022086067363844) (lf 1026919677798285317) (lf 1153049058693939232) (lf 1243022086067363844)) (node (lf 1107989974287270054) (lf 963865983540903982) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 51133398278171) (lf 9298194966416557129828) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050138345532) (lf 6493974567954688507918) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 87421577519247) (lf 136348502523982) (lf 1153030368069730352) (lf 87421577519247)) (node (lf 4228358201) (lf 1116991671688085556) (lf 4228358201) (lf 4228358201)) (node (lf 9003074085041039229124) (lf 1022401787874983958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 828750296124751892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3408231) (lf 6789140491931134230550) (lf 1155205)) (node (lf 10994520702000933650442) (lf 963865988372807726) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458639373) (lf 1035940071326990412) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 140752723689542) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593089371192508422) (lf 123155906601056) (lf 8560027928508030550048) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 1026943870946803808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16376332498) (lf 8486511197877514797142) (lf 16376332498) (lf 16376332498)) (node (lf 8121147495) (lf 792710506405560332) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 981886979388424197) (lf 8560181053094384680996) (lf 3825410071)) (node (lf 1531963) (lf 8265123225404600696878) (lf 1531963) (lf 1531963)) (node (lf 8523620443) (lf 1144052852273938544) (lf 8523620443) (lf 8523620443)) (node (lf 1148555360443678910) (lf 6789194530728616263694) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15100813471) (lf 1117010364258517078) (lf 8560172056890246201400) (lf 15100813471)) (node (lf 13356277955) (lf 1008905280094470196) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1022418280818081818) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326247) (lf 792724797103849492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 204817) (lf 3391859) (lf 7969786155846221561878) (lf 204817)) (node (lf 11879620749) (lf 1035926880945750068) (lf 11879620749) (lf 11879620749)) (node (lf 1062963875027648652) (lf 8412724216084984234060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510992464) (lf 5534662810227242549260) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 810743599364210734) (lf 1153018272367902752) (lf 2214731789)) (node (lf 33538930286629) (lf 138549069316208) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068102) (lf 9372081014206750490710) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66527500640313) (lf 1153030365653811212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1270046982567772170) (lf 963882479369502796) (lf 1153024869840420902) (lf 1270046982567772170)) (node (lf 9224227824150619963546) (lf 9298194936729743179822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288929) (lf 124804099375118) (lf 6510288929) (lf 6510288929)) (node (lf 3178761) (lf 7305793436785970806798) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 119855828041818) (lf 7969930291925018607676) (lf 10773348927598900822020)) (node (lf 1630279) (lf 9372062981116543303732) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 140752723378208) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473723) (lf 882806686598234132) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 90119) (lf 3457357) (lf 1044943972181000212) (lf 90119)) (node (lf 15503581351) (lf 1117018059967332359) (lf 8560226107782356140102) (lf 15503581351)) (node (lf 7047028805) (lf 8486466146488078221370) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 1022425978875985968) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 1153030366324899862) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1026932875830526028) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 1008926169741606990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 1044912086343385100) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 837768490630152197) (lf 7674737335355692335136) (lf 5570207763)) (node (lf 12819308711) (lf 8412553062806469427246) (lf 12819308711) (lf 12819308711)) (node (lf 123709622509721) (lf 9371972933313251541088) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 6051207674188580175886) (lf 1024123) (lf 1024123))) (node (node (lf 12684894349) (lf 119855827861582) (lf 7231979457584931782704) (lf 12684894349)) (node (lf 69823216705583) (lf 8043699249423435006004) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 124806381305876) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 846759197344448532) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3342685) (lf 6125039690877872898070) (lf 1597575)) (node (lf 15637749927) (lf 139646433361927) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 9150611983537613340730) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 1044959920737026108) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1206973497100812292) (lf 98966650806324) (lf 1153024869035114522) (lf 1206973497100812292)) (node (lf 105015105872015) (lf 1008923974879150166) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 136347495825486) (lf 1794259) (lf 1794259)) (node (lf 8389566517) (lf 8560009903114404757516) (lf 8389566517) (lf 8389566517))) (node (node (lf 1252047977019793414) (lf 98963563118597) (lf 8560081973902582349860) (lf 1252047977019793414)) (node (lf 1107989973884518550) (lf 1035923578652573742) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 137453652033690) (lf 1144039658134306916) (lf 137453652033690) (lf 137453652033690)) (node (lf 9445872513900345131196) (lf 7674566188674247294990) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7010483411371519295630) (lf 139646903238734) (lf 1153040263674527792) (lf 7010483411371519295630)) (node (lf 4228325409) (lf 8265105214304626065460) (lf 4228325409) (lf 4228325409)) (node (lf 1892455) (lf 1022420479572934678) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 891800691847462932) (lf 3244321) (lf 3244321)))) (node (node (node (lf 122887) (lf 3391851) (lf 738672808435154966) (lf 122887)) (node (lf 1400971) (lf 1035923582410866734) (lf 1400971) (lf 1400971)) (node (lf 100344827939107644646129676) (lf 1144026463994495052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 1130531063778312272) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938927759) (lf 10604118021) (lf 7305658338692754096160) (lf 96217938927759)) (node (lf 1466419) (lf 1135030262003892320) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9371954913417183887446) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7305739392490930634764) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 102262098051077) (lf 1153035864822644772) (lf 5972893717)) (node (lf 34638576050203) (lf 9150566940944269787182) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107619407) (lf 1022399588180606988) (lf 6107619407) (lf 6107619407)) (node (lf 1157564759124410592) (lf 8560081961807954444302) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1335331) (lf 1144031962022789206) (lf 8560226100085774745656) (lf 1335331)) (node (lf 8338874188302428700867) (lf 8486529193584326639668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 1044959918455324698) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408175) (lf 828759092217905172) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3375481) (lf 6936804516513626652694) (lf 598057)) (node (lf 15906250893) (lf 1144013272002838580) (lf 15906250893) (lf 15906250893)) (node (lf 5436465167) (lf 9371954907919625748556) (lf 5436465167) (lf 5436465167)) (node (lf 13577312604388730732592) (lf 7674485122781442850828) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436088337) (lf 95666571952174) (lf 7305739403486046912544) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 1144052854421438588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270018969750) (lf 9371954915616207143002) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496542763149099064) (lf 8560262104693537964044) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671579283) (lf 1008918475643289676) (lf 7674737338654227218470) (lf 10671579283)) (node (lf 4094124085) (lf 1144009971320356910) (lf 4094124085) (lf 4094124085)) (node (lf 53332555735073) (lf 1022407284896333838) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293449) (lf 7969885230639977381902) (lf 3293449) (lf 3293449))) (node (node (lf 15369281699) (lf 1144034161046044762) (lf 140750105575484) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 8043699252721969889338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899561) (lf 1022424878559035428) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408193) (lf 1044936275599491092) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 140751447654420) (lf 155659)) (node (lf 3288670247) (lf 1144039658604183652) (lf 1153049061244076102) (lf 3288670247)) (node (lf 13490512069) (lf 9371909862027747311674) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 1044959919931719728) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 117656804573189) (lf 1153035863883120662) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1135019266887614540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159329734856) (lf 1135026961187029070) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023603) (lf 6493929530858903093260) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 918833289090400308) (lf 7969930276531855818784) (lf 14161207443)) (node (lf 16577405079) (lf 9371783754641110941742) (lf 16577405079) (lf 16577405079)) (node (lf 15101272217) (lf 9371981940512506298464) (lf 15101272217) (lf 15101272217)) (node (lf 2072827) (lf 6936651389728249266190) (lf 2072827) (lf 2072827))) (node (node (lf 12617728140) (lf 123154362794062) (lf 1153025970023153712) (lf 12617728140)) (node (lf 105015911243935) (lf 9150503893848021368884) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 124807857881108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 720660604922314772) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7010483406417541988374) (lf 1335443)) (node (lf 12416589993) (lf 1144050653250650119) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 1135009369001164858) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 1022431477373730878) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 10604290126) (lf 140747823874074) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 1135024764445753430) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1144050653250650190) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 738667310877016076) (lf 2040053) (lf 2040053))) (node (node (lf 14429659287) (lf 1116991671687872519) (lf 7010609514903689986084) (lf 14429659287)) (node (lf 8120639513) (lf 1144009971320078382) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817037) (lf 1117019159479058534) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089087) (lf 6493992582353198022670) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802154638) (lf 981902375571374166) (lf 7305757431078695960632) (lf 855771900802154638)) (node (lf 4094042145) (lf 8265123228703135580212) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563297027211302) (lf 124804636835862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 140748226035732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3375473) (lf 7305658333195195957270) (lf 1171591)) (node (lf 12550758563) (lf 1144009973467955246) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 8486466156383682871372) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 140754334384208) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 136350046150776) (lf 6789194540624220913696) (lf 783705509597364358)) (node (lf 12148170915) (lf 1117018062517633124) (lf 12148170915) (lf 12148170915)) (node (lf 5839052823) (lf 9150621006130030886998) (lf 5839052823) (lf 5839052823)) (node (lf 2040055) (lf 1153022669072302092) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 1135009369605242938) (lf 6789194543922755797030) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 8486511175887282241582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1576312652178309198) (lf 1022408384273760268) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 141304291852512) (lf 7674674275065304383502) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 12013838499) (lf 1008926169741606919) (lf 140749837140024) (lf 12013838499)) (node (lf 13490495683) (lf 9371972909123995729972) (lf 13490495683) (lf 13490495683)) (node (lf 62129454243881) (lf 1022418281220735008) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391797) (lf 891809487940616212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384583) (lf 3539321) (lf 828744800982728726) (lf 1384583)) (node (lf 15906349197) (lf 981886983952089146) (lf 15906349197) (lf 15906349197)) (node (lf 44535523156041) (lf 1117004865827897420) (lf 44535523156041) (lf 44535523156041)) (node (lf 958515) (lf 720652908340871180) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 1026916381478387758) (lf 1153022670414479392) (lf 11879456911)) (node (lf 103916265447603) (lf 7896017207143898185774) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691900407449987498056) (lf 9150621008329054142554) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956283609) (lf 675618010907705358) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 1035940071326973957) (lf 140748629180454) (lf 12550627475)) (node (lf 12685107381) (lf 7527109350565335220276) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 1022425976594284558) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244301) (lf 7969930266636251168782) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 1026943869403299936) (lf 8560226103384309628990) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 9371864826031473524794) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150634525732254580904) (lf 124805576359972) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195205) (lf 103360267517972) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3211609) (lf 140753058463764) (lf 548883)) (node (lf 3825541157) (lf 126452897808486) (lf 140751447752784) (lf 3825541157)) (node (lf 14027399365) (lf 9150566947541339553850) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 1022420481854636088) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 9060614149) (lf 1153049058022850582) (lf 11476770955)) (node (lf 97318524510351) (lf 123155906297934) (lf 97318524510351) (lf 97318524510351)) (node (lf 123159329702032) (lf 1135030259721961550) (lf 123159329702032) (lf 123159329702032)) (node (lf 1859763) (lf 8559964867118130970636) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 981883680853491717) (lf 8560262115688654241824) (lf 10182836929063844724740)) (node (lf 12819161239) (lf 8265060175009817395246) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930329) (lf 9298276029010826690656) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072701) (lf 675618015605342222) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282395) (lf 126452897726542) (lf 8560172052492199690288) (lf 105014166282395)) (node (lf 17114325167) (lf 1008905279020580916) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 127558583386132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 1044919782924828692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3391845) (lf 720658409925640214) (lf 106501)) (node (lf 1400875) (lf 810743601041932334) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 963882476215320652) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 140752723673156) (lf 1941733) (lf 1941733))) (node (node (lf 13758505101) (lf 117658348478550) (lf 6936714450018637217824) (lf 13758505101)) (node (lf 1450033) (lf 119857371545690) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 981902374027870294) (lf 14564352197) (lf 14564352197)) (node (lf 2007269) (lf 7010555458514021908492) (lf 2007269) (lf 2007269))) (node (node (lf 7895918115861830975622) (lf 1144013270325116980) (lf 7674701308757696561188) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 963865985285799982) (lf 16711622837) (lf 16711622837)) (node (lf 1567305453124927564) (lf 9372063008604333998182) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 1153061709118619886) (lf 1153011674090078222) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 6509830161) (lf 1026938371710943318) (lf 7674701319752812838968) (lf 6509830161)) (node (lf 1441185969645944864) (lf 9298140896832749518900) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 135805189808295) (lf 1022405086678351898) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 882795691481792532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204807) (lf 3482023) (lf 6936768487716607623190) (lf 204807)) (node (lf 11879669901) (lf 963869286907691060) (lf 11879669901) (lf 11879669901)) (node (lf 936861435992506508) (lf 9371909871923351961676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718383) (lf 17181925468) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 139648580960261) (lf 7305703374689027883040) (lf 1140973581)) (node (lf 1466515) (lf 1117019162029260902) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1135024762163953750) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 7674728317161321299980) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 112155421147141) (lf 7674674288259443916838) (lf 14563942553)) (node (lf 103916399648923) (lf 9371954891426951331886) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321753) (lf 1022425976460066828) (lf 6510321753) (lf 6510321753)) (node (lf 3293443) (lf 7674692289463813898254) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 1035947770123173978) (lf 1153029269363392572) (lf 55528894308389)) (node (lf 13758963909) (lf 9371981916323250487348) (lf 13758963909) (lf 13758963909)) (node (lf 62129454227497) (lf 1022431475360464928) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 1044931877552914452) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384581) (lf 3391869) (lf 1153024868766679062) (lf 1384581)) (node (lf 1062952877965000844) (lf 102265185501242) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843434569) (lf 9372081008709192351820) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 828739301008375820) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 95665028186117) (lf 8560136014899087638560) (lf 14026940557)) (node (lf 846777897163571364) (lf 810743597954924590) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103972048137830297584074776) (lf 1144034160576168026) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303956054201) (lf 828740400520003598) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698373275) (lf 1117004866700378188) (lf 7674674293757002055728) (lf 14698373275)) (node (lf 1548469) (lf 8264979113515059462196) (lf 1548469) (lf 1548469)) (node (lf 140752589619360) (lf 1044959917650018318) (lf 140752589619360) (lf 140752589619360)) (node (lf 3162383) (lf 1153040261392826382) (lf 3162383) (lf 3162383))) (node (node (lf 10847144904496058220550) (lf 1135030259721961479) (lf 7674737355146901635140) (lf 10847144904496058220550)) (node (lf 1035945575395639430) (lf 1026922976333381690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893027) (lf 1022420480646676518) (lf 893027) (lf 893027)) (node (lf 3342661) (lf 891817184522125332) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 140750642249748) (lf 155653)) (node (lf 11745419427) (lf 125351842578437) (lf 1153049061109858372) (lf 11745419427)) (node (lf 7047028807) (lf 1144016568389845050) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 1044959919260631078) (lf 909355) (lf 909355))) (node (node (lf 1384601) (lf 3359103) (lf 7674737329858134196246) (lf 1384601)) (node (lf 34637904994347) (lf 963882481047224396) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843418129) (lf 1117010363385823310) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 936825693675880460) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 1135002772535476270) (lf 7305793446681575456800) (lf 1204243)) (node (lf 1098981675520925860) (lf 7896044228741662457902) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384921) (lf 1026943867859796064) (lf 14564384921) (lf 14564384921)) (node (lf 9187586568371679461560) (lf 1044913185855012878) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805797005) (lf 119852807864325) (lf 7674692308155511570480) (lf 10805797005)) (node (lf 4228341807) (lf 9371783757939645825076) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 124805307432980) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 747680004065902612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138823) (lf 3359067) (lf 7674539171474529533974) (lf 1138823)) (node (lf 11342766245) (lf 138547391594608) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 9150593969139103825978) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 140752723574840) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 95668115922990) (lf 7674638252865355120666) (lf 11476885643)) (node (lf 131404458762415) (lf 138549069316174) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586627) (lf 1117019159478976590) (lf 6107586627) (lf 6107586627)) (node (lf 8121131109) (lf 7231844329804901122060) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 1026919677798285319) (lf 7674593222366639472676) (lf 1237015)) (node (lf 1107989974287270038) (lf 981880382318821422) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 51133398212635) (lf 9371981942711529554020) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852565098911132447113276) (lf 6789122473134578204686) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014032031895) (lf 138546787237893) (lf 936845485690978352) (lf 105014032031895)) (node (lf 4228358193) (lf 1135006070466002996) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041039229092) (lf 1022405086409916438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293467) (lf 846764694902669332) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1351813) (lf 3424615) (lf 6936714444521079078934) (lf 1351813)) (node (lf 1433771) (lf 981880386882322478) (lf 1433771) (lf 1433771)) (node (lf 100344827939109294114947140) (lf 112157702864972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 1022435876628267088) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 123155906617440) (lf 1153011675298037792) (lf 81605370723237347941498886)) (node (lf 11879702697) (lf 1035951070201561184) (lf 11879702697) (lf 11879702697)) (node (lf 134154915823812) (lf 1008923971792142422) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121147479) (lf 8560081960708442816524) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 981886982408585274) (lf 7969930278730879074340) (lf 5972893719)) (node (lf 34638710399019) (lf 8412697177994545545262) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510272591) (lf 9372081032898448162936) (lf 6510272591) (lf 6510272591)) (node (lf 141304359002361) (lf 7231916388498450808846) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15100813465) (lf 1117010364392734806) (lf 7674737348549831868472) (lf 15100813465)) (node (lf 13624713411) (lf 9150593965840568942644) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1022425977399590938) (lf 1908841) (lf 1908841)) (node (lf 3260715) (lf 855775192826560532) (lf 3260715) (lf 3260715)))) (node (node (node (lf 335889) (lf 3424627) (lf 792716003963699222) (lf 335889)) (node (lf 15906250917) (lf 98966650617908) (lf 15906250917) (lf 15906250917)) (node (lf 44535523139599) (lf 8486511192379956658252) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992432) (lf 5903597691702104670220) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 6936804522011184791584) (lf 3288473613)) (node (lf 33538930286613) (lf 139648580960368) (lf 33538930286613) (lf 33538930286613)) (node (lf 972895731106496662) (lf 8412724223781565628506) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466164312) (lf 7969930265536739541004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1270064574753816586) (lf 963882476215304199) (lf 7305766428382346068006) (lf 1270064574753816586)) (node (lf 9224218816401005428890) (lf 9371981913024715604014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510223393) (lf 1022399588314824718) (lf 6510223393) (lf 6510223393)) (node (lf 3211529) (lf 7674728318260832927758) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599102173188) (lf 1117012562409111557) (lf 8560226102284798001212) (lf 10773348927599102173188)) (node (lf 56630151028807) (lf 9372080995515052818484) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 1022408385884373028) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 891813885987192852) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 972891874627551252) (lf 155655)) (node (lf 8486285992611741450374) (lf 1135032458745249797) (lf 1153035867104346182) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 963872582355566650) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 936845486160740400) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 3473791) (lf 7969930271034297679894) (lf 1138699)) (node (lf 34637904994319) (lf 1035940075085283404) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461164236816) (lf 1035947767908483150) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056439) (lf 140746883760140) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 918833285130780677) (lf 891800693324169248) (lf 1812127763)) (node (lf 12819308695) (lf 837765195719196718) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043033) (lf 1035951067114553440) (lf 136903762043033) (lf 136903762043033)) (node (lf 1040507) (lf 6124994650483552600078) (lf 1040507) (lf 1040507))) (node (node (lf 10738679948) (lf 123151745400837) (lf 7674701315354766327856) (lf 10738679948)) (node (lf 12819325103) (lf 8265060178308352278580) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 124806918242324) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 855766396733407252) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3162463) (lf 6493974572352735019030) (lf 1204363)) (node (lf 11879653541) (lf 139647037456496) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 9298185936127558189114) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 140752723607612) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 102265185689658) (lf 8560226083593100328986) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 1035945572643422294) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728707) (lf 138546787516494) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 1153009474932572172) (lf 7852564533) (lf 7852564533))) (node (node (lf 1252047976952643590) (lf 98964972896308) (lf 1153018272636338212) (lf 1252047976952643590)) (node (lf 1515577) (lf 95665028448302) (lf 1515577) (lf 1515577)) (node (lf 137453651968154) (lf 9298276031209849946212) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153060609606975676) (lf 720654011879129102) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 720663361889681550) (lf 139646433083399) (lf 140749300269104) (lf 720663361889681550)) (node (lf 4228259873) (lf 9150548929844295155764) (lf 4228259873) (lf 4228259873)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 936836688792256532) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3457387) (lf 8560027923010472411158) (lf 188423)) (node (lf 11745452195) (lf 95668115734574) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 8043744298613848326220) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 140751447810128) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911371) (lf 10604290160) (lf 7674593220167616217120) (lf 96217938911371)) (node (lf 3959857203) (lf 1144037461258649696) (lf 3959857203) (lf 3959857203)) (node (lf 5973401671) (lf 1026938370301657174) (lf 5973401671) (lf 5973401671)) (node (lf 17114800375) (lf 7674674273965792755724) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825475609) (lf 102263507779642) (lf 1044925280483508260) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 9298140893534214635566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523571287) (lf 1022401787203895308) (lf 8523571287) (lf 8523571287)) (node (lf 141304291885304) (lf 1153018271159943182) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 2617548835) (lf 1144031962157006934) (lf 1153035866164822072) (lf 2617548835)) (node (lf 1613893) (lf 1026919678603984948) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 1022407286104293408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 846773490995822612) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 7231952421693516349462) (lf 79791760605869320014184452)) (node (lf 12684927117) (lf 918836589168787514) (lf 12684927117) (lf 12684927117)) (node (lf 5302181903) (lf 9298185946023162839116) (lf 5302181903) (lf 5302181903)) (node (lf 974965) (lf 7969633027961332547596) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 963865983540641799) (lf 7674674284960909033504) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 6862999539014284247086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 8486529214475047567450) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956299993) (lf 1153040261258608652) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10671579275) (lf 1008918473160097799) (lf 8560226090190170095654) (lf 10671579275)) (node (lf 8389107771) (lf 9298276001523035996206) (lf 8389107771) (lf 8389107771)) (node (lf 53332287299617) (lf 1022418280012775438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 891790797719519246) (lf 3326217) (lf 3326217))) (node (node (lf 12148088997) (lf 1144034160575987719) (lf 1153049060572987452) (lf 12148088997)) (node (lf 127007083520195) (lf 8265060181606887161914) (lf 127007083520195) (lf 127007083520195)) (node (lf 1117020816129425608) (lf 936838889090973732) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473729) (lf 140749836845076) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 1044953867785797652) (lf 286731)) (node (lf 3825541159) (lf 1144039658134208519) (lf 8560262142076933308496) (lf 3825541159)) (node (lf 14027399367) (lf 8265123232001670463546) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 1130531061630828592) (lf 1941707) (lf 1941707))) (node (node (lf 5033385995) (lf 119855827861509) (lf 8560262110191096102934) (lf 5033385995)) (node (lf 91277957880799342247591950) (lf 1144026466142371916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1008921229187940496) (lf 1144034160575987790) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056419) (lf 6789077436038792790028) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 98964972617780) (lf 936836689597956128) (lf 12013756563)) (node (lf 12819259559) (lf 918829986730311726) (lf 12819259559) (lf 12819259559)) (node (lf 16711885001) (lf 1117015860944175200) (lf 16711885001) (lf 16711885001)) (node (lf 2089211) (lf 7231799294908138962958) (lf 2089211) (lf 2089211))) (node (node (lf 12617777292) (lf 125353251864654) (lf 7305793455477668479024) (lf 12617777292)) (node (lf 140200551866543) (lf 9298077846437966217268) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 114355853721620) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 792718200033984532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3342687) (lf 7231844335302459260950) (lf 1597587)) (node (lf 15637815465) (lf 1144052852273938437) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1144016568390123578) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1044959920871243838) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 10603839495) (lf 1153049058291286042) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 1144031963700510806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1144052852273938510) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 8560027917512914272268) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 1116991672695062580) (lf 7674692301558441803812) (lf 10671546515)) (node (lf 11511308765289616048152) (lf 8043744282121173909550) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057755) (lf 1135033558256975974) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093884496544902529086) (lf 6789140487533087719438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 855771350710796430) (lf 1008923973201428566) (lf 7674692312553558081592) (lf 855771350710796430)) (node (lf 3825606689) (lf 8412697181293080428596) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777095) (lf 1044959918186889238) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 792723697592205332) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3408241) (lf 7969741119849947774998) (lf 1237127)) (node (lf 12550758539) (lf 837768497341087796) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 963882477960216652) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 140752723837016) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206245908614) (lf 138549069316101) (lf 6936768493214165762080) (lf 783713206245908614)) (node (lf 12148170899) (lf 1135032461027147876) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 9298194958719975735382) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 7674692288364302270476) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 1135009369739460666) (lf 7674638259462424887334) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 1008901981559586862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576329145255411798) (lf 1022413881831981068) (lf 1576329145255411798) (lf 1576329145255411798)) (node (lf 141304157634784) (lf 828740402936217614) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12013887651) (lf 1008926172358901850) (lf 1153049060304551992) (lf 12013887651)) (node (lf 13758931139) (lf 1035926877858742324) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755017) (lf 1022420480244023328) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424565) (lf 936845484885409812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646727) (lf 3187075) (lf 8560117995003019984918) (lf 1646727)) (node (lf 846773498378748044) (lf 1008908581716361274) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 53331750412365) (lf 1144026463994773580) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 738667307118788620) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 1035923578652311557) (lf 7010609512704666730528) (lf 14026940559)) (node (lf 101716973740197) (lf 8043591159733843034158) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 9371981937213971415130) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303956283577) (lf 720654007852498958) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 112157702848517) (lf 1153049059096592422) (lf 14698111123)) (node (lf 12685107381) (lf 837768491972378676) (lf 12685107381) (lf 12685107381)) (node (lf 141302345375905) (lf 936826794463068174) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260685) (lf 936826793993306126) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 123154228707424) (lf 1153035866567475262) (lf 1368103)) (node (lf 1035937878814244998) (lf 963872580610670650) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129196200) (lf 1044959919126413348) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227973) (lf 1044938474622779412) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 5903651740395191353366) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135033558256893957) (lf 1153049061915164752) (lf 7046766629)) (node (lf 14564270277) (lf 9298140900131284402234) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 936849884207251512) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 136348502523909) (lf 6493974574551758274586) (lf 13624254603)) (node (lf 105015240155303) (lf 125354929586254) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229187940496) (lf 1144037459110920270) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 1153003977374351372) (lf 1728691) (lf 1728691))) (node (node (lf 1243006692703223812) (lf 1008905281503756340) (lf 1153040262600785952) (lf 1243006692703223812)) (node (lf 16577454231) (lf 918829989012013102) (lf 16577454231) (lf 16577454231)) (node (lf 9150593986187843141784) (lf 9372063005305799114848) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347548) (lf 1153003977508569102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357582479) (lf 8926396494) (lf 1153029268558086192) (lf 88521357582479)) (node (lf 17114325151) (lf 1026919677798498356) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 138004279394324) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162395) (lf 738678302235164692) (lf 3162395) (lf 3162395)))) (node (node (node (lf 172037) (lf 3424613) (lf 8560009908611962896406) (lf 172037)) (node (lf 3959808043) (lf 837765198806204462) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 981896874993238092) (lf 51132727140421) (lf 51132727140421)) (node (lf 2072813) (lf 1022431477910601798) (lf 2072813) (lf 2072813))) (node (node (lf 1679501) (lf 119857371365381) (lf 7231862355198526914592) (lf 1679501)) (node (lf 7583703087) (lf 1117012564959494234) (lf 7583703087) (lf 7583703087)) (node (lf 16443449541) (lf 9150566962934502342742) (lf 16443449541) (lf 16443449541)) (node (lf 16443547829) (lf 7231916387398939181068) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 918836587625283642) (lf 7674728330355460833316) (lf 1253401)) (node (lf 16711622825) (lf 9150548926545760272430) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846489067596) (lf 9372081023002843512934) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 9445881521099734106302) (lf 7305658328797149446158) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297089471455625232) (lf 1035945571099918422) (lf 1153025970560024632) (lf 1297089471455625232)) (node (lf 1441184869865881632) (lf 9371927873127721943092) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076870068535266394310) (lf 1022407285701640218) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 936838887815544852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335879) (lf 3506545) (lf 7010555464011580047382) (lf 335879)) (node (lf 12684976293) (lf 981883685417205812) (lf 12684976293) (lf 12684976293)) (node (lf 8707800064226900869260) (lf 8265123241897275113548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017630382) (lf 140753059471464) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2214731791) (lf 139648581017726) (lf 7674638256163890004000) (lf 2214731791)) (node (lf 12550824099) (lf 1135033560538775654) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1144031961552912470) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 1153029266142167052) (lf 2023655) (lf 2023655))) (node (node (lf 14564139161) (lf 112159112151116) (lf 828753597075750950) (lf 14564139161)) (node (lf 105015911276699) (lf 1026916380069101614) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321745) (lf 124803965747212) (lf 6510321745) (lf 6510321745)) (node (lf 3416479) (lf 1153024868229808142) (lf 3416479) (lf 3416479))) (node (node (lf 10773132748219717271556) (lf 119854284357637) (lf 7674737350748855124028) (lf 10773132748219717271556)) (node (lf 15369576645) (lf 1116991671688364084) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 1022435873407041568) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 140749299908628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646725) (lf 3416479) (lf 7674701301061115166742) (lf 1646725)) (node (lf 1062952877562298508) (lf 1116994972773449786) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192783) (lf 981902372551442510) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 846753699786293260) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 95666438012974) (lf 1153024869437767712) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 9150395804158429397038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987383320) (lf 9298276025712291807322) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136904835801273) (lf 855761998686879758) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815008776339) (lf 1135019265209892940) (lf 828759094633889840) (lf 102815008776339)) (node (lf 16980091061) (lf 8412553066105004310580) (lf 16980091061) (lf 16980091061)) (node (lf 140752589553824) (lf 140752723230734) (lf 140752589553824) (lf 140752589553824)) (node (lf 3211535) (lf 140747018567694) (lf 3211535) (lf 3211535))) (node (node (lf 11342766243) (lf 1144037459580928096) (lf 8560181070686570725444) (lf 11342766243)) (node (lf 1646665) (lf 1035930175722340410) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 1022421580158320678) (lf 1007725) (lf 1007725)) (node (lf 3211591) (lf 936853181466918932) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 936857579513495572) (lf 286725)) (node (lf 127005338427555) (lf 125353251962980) (lf 7969930297422576746566) (lf 127005338427555)) (node (lf 5436416069) (lf 8043744288718243676218) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 140752723427366) (lf 811083) (lf 811083))) (node (node (lf 1646745) (lf 3383707) (lf 7969885235038023893014) (lf 1646745)) (node (lf 26941189349391) (lf 981896879556739148) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192777) (lf 1135024762163740750) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 972854491231715340) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1144009971790233646) (lf 7674728328156437577760) (lf 1543675923)) (node (lf 12819308723) (lf 8043618181331607306286) (lf 12819308723) (lf 12819308723)) (node (lf 123709622509769) (lf 9150612004428334268512) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445854497302006923448) (lf 140747017977870) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684894363) (lf 119855693643854) (lf 8560136023695180660784) (lf 12684894363)) (node (lf 8523341883) (lf 918833285265195060) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 124805575901204) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 792716001010696212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3178845) (lf 8559982887014198624278) (lf 1204359)) (node (lf 11879653543) (lf 139646433361925) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 1022431477239513148) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 98966650126341) (lf 8560081968405024210970) (lf 13624369291)) (node (lf 131403519221903) (lf 139648580960334) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 1135033558256894030) (lf 6107586579) (lf 6107586579)) (node (lf 8121131061) (lf 7305631306099873546252) (lf 8121131061) (lf 8121131061))) (node (node (lf 1252013892092182534) (lf 1035926877187244037) (lf 6789194542823244169252) (lf 1252013892092182534)) (node (lf 1107986675349635222) (lf 1008901980485697582) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584816600607743361050) (lf 1117018059967430756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304224719037) (lf 6936696425724523053070) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014032031887) (lf 138547391594574) (lf 8560226095687728234544) (lf 105014032031887)) (node (lf 4228358177) (lf 1144013269854961716) (lf 4228358177) (lf 4228358177)) (node (lf 9003056068993060733092) (lf 1022407285433204758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 855771894291628052) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3457383) (lf 7010501420816051503126) (lf 1613957)) (node (lf 1400995) (lf 1008901984646594606) (lf 1400995) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 1117004865827618892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 124808529150032) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863934074886) (lf 125354929872996) (lf 6494001599448057430048) (lf 9961593105863934074886)) (node (lf 11879702673) (lf 123155906429024) (lf 11879702673) (lf 11879702673)) (node (lf 16376283332) (lf 9150593984532266614870) (lf 16376283332) (lf 16376283332)) (node (lf 8523800679) (lf 1153018271025725452) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 1008908580172857402) (lf 936838888621211684) (lf 2214797333)) (node (lf 34638710399003) (lf 8486484154289517969454) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620439) (lf 1022395190134030348) (lf 8523620439) (lf 8523620439)) (node (lf 141304359002337) (lf 7674638246268285353998) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15100813457) (lf 1135024762163740677) (lf 7969885253729721565240) (lf 15100813457)) (node (lf 13624729795) (lf 9298167918430513791028) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 1022431474957811738) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309867) (lf 882796790993436692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 598033) (lf 3539315) (lf 8560081966206000955414) (lf 598033)) (node (lf 12685025421) (lf 1116991674238566452) (lf 12685025421) (lf 12685025421)) (node (lf 5436465223) (lf 1008918474234003532) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510795824) (lf 6493893502061884063756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 95662746484741) (lf 7010591498306157215776) (lf 5435957261)) (node (lf 31339638464533) (lf 1135043456143425656) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 1008926170815397978) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164280) (lf 8560226075896518934540) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1270064576834265106) (lf 981896878013235276) (lf 7674701309857208188966) (lf 1270064576834265106)) (node (lf 9224227823600260169882) (lf 1116988373153480750) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 1022401787338113038) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 1153029266276384782) (lf 3227913) (lf 3227913))) (node (node (lf 11342749859) (lf 1135026961187028997) (lf 1153035866433257532) (lf 11342749859)) (node (lf 56630687948871) (lf 918836583800078394) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 1022418281489170468) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 936849882931986452) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3457359) (lf 114355383959572) (lf 286727)) (node (lf 1384489) (lf 1135032459349426276) (lf 1153040265150922822) (lf 1384489)) (node (lf 7047094345) (lf 9150548933142830039098) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 1022431476434206768) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 98965106622469) (lf 936831192039817238) (lf 1006739467)) (node (lf 34637770743823) (lf 112160790151244) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556937) (lf 119854284357710) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 5903633720499123699724) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 918833288956182580) (lf 8560181050895361425440) (lf 10403111059)) (node (lf 16577454265) (lf 9150422825756193669166) (lf 16577454265) (lf 16577454265)) (node (lf 15101272265) (lf 9150621011627589025888) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 6493929531958414721038) (lf 1007707) (lf 1007707))) (node (node (lf 12617777306) (lf 123154228576334) (lf 855780692398161968) (lf 12617777306)) (node (lf 12819325087) (lf 8486421107193269551156) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 124807186710548) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 936831191234035732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3244383) (lf 6789122477532624715798) (lf 1335435)) (node (lf 12416524453) (lf 1135043453861691397) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 9371981919621785370682) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 140754334220348) (lf 8389533805) (lf 8389533805))) (node (node (lf 1207006482650996740) (lf 112160789856261) (lf 1153035864151556122) (lf 1207006482650996740)) (node (lf 7010555477762724118670) (lf 117658348290134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 139646433361998) (lf 1728659) (lf 1728659)) (node (lf 16980582645) (lf 6936714439023520940044) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421443301523) (lf 1116991671687872517) (lf 7674674287159932289060) (lf 87421443301523)) (node (lf 3825639449) (lf 1116988373153202222) (lf 3825639449) (lf 3825639449)) (node (lf 1126020317460381850) (lf 9372063007504822370404) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606910140) (lf 8560009904213916385294) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 855771900802187414) (lf 139647037456462) (lf 1153049059767681072) (lf 855771900802187414)) (node (lf 4094107697) (lf 9298122882434240004148) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563847118798918) (lf 1022431474689376278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326241) (lf 87967104499732) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3506539) (lf 6494001593950499291158) (lf 319495)) (node (lf 12550791339) (lf 1116988375703683118) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 8265105227498765598796) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 140752723771472) (lf 7449927727) (lf 7449927727))) (node (node (lf 6420178585566483398790) (lf 10604306544) (lf 8560036935707285307424) (lf 6420178585566483398790)) (node (lf 1482931) (lf 1035953269224816740) (lf 1482931) (lf 1482931)) (node (lf 5973401623) (lf 9371972927815693402198) (lf 5973401623) (lf 5973401623)) (node (lf 16712130791) (lf 828739303424589836) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959257) (lf 102263641997370) (lf 140748494962724) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 9371927869829187059758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523571279) (lf 1022405085738827788) (lf 8523571279) (lf 8523571279)) (node (lf 1157564759124410592) (lf 6936804512115580141582) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 11208532131) (lf 1008926169741606917) (lf 1153040264211398712) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 9150611980239078457396) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642343) (lf 1022408385615937568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 855780690384781332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187975) (lf 3424633) (lf 7674674279463350894614) (lf 1187975)) (node (lf 15906349221) (lf 102265185222714) (lf 15906349221) (lf 15906349221)) (node (lf 100949364581849158054887438) (lf 9371972922318135263308) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 1152999579327774732) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 963865986829303854) (lf 828750298540867616) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 7527082325669036064814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1026940569324912730) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 140746884349964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550660251) (lf 1026932871938015237) (lf 1153035864956862502) (lf 12550660251)) (node (lf 68723570860085) (lf 9372062977818008420398) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345441489) (lf 1022420479036063758) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178765) (lf 8560181040999756775438) (lf 3178765) (lf 3178765))) (node (node (lf 15369314469) (lf 1144034161180262490) (lf 7674737351848366751806) (lf 15369314469)) (node (lf 127008023060679) (lf 918836586081779770) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425576) (lf 1022431475628900388) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522881) (lf 855787287454646292) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 127550328897556) (lf 548875)) (node (lf 7046766631) (lf 1144039658738401380) (lf 1153040265822011472) (lf 7046766631)) (node (lf 14564270279) (lf 8486484160886587736122) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 140752723509296) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 125353386082309) (lf 1044917583902113814) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 117658348077134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912656949392) (lf 1035951066443415630) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056403) (lf 7674521151578461880332) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 98965106835508) (lf 8560226086891635212320) (lf 14161240211)) (node (lf 12819259543) (lf 7896125293534955274286) (lf 12819259543) (lf 12819259543)) (node (lf 16711884953) (lf 1135030259722092640) (lf 16711884953) (lf 16711884953)) (node (lf 2056411) (lf 7305586271203111387150) (lf 2056411) (lf 2056411))) (node (node (lf 88521357615255) (lf 126450682937349) (lf 7674728336952530599984) (lf 88521357615255)) (node (lf 140200551866527) (lf 9371864822732938641460) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 124808529051668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 828746997589819412) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3514795) (lf 7305631311597431685142) (lf 1597603)) (node (lf 15637881001) (lf 1144052852743716988) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 9298276008120105762874) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 140752723623998) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187981) (lf 10604306510) (lf 6493992592248802672672) (lf 1187981)) (node (lf 8781505959783715618958) (lf 1008926173902405722) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 8265123247394833252438) (lf 14698569923) (lf 14698569923)) (node (lf 2072821) (lf 7969741114352389636108) (lf 2072821) (lf 2072821))) (node (node (lf 14429642899) (lf 1135006071070359604) (lf 8560136017098110894116) (lf 14429642899)) (node (lf 12416622761) (lf 8265105211006091182126) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605901) (lf 1144040757645934694) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953151) (lf 7674584203072756809742) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1318945) (lf 1008923973335646294) (lf 8560136028093227171896) (lf 1318945)) (node (lf 1441185969646010416) (lf 981883682330198068) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108608413863) (lf 140752723296278) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 828752495148040212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3441009) (lf 747680007689912342) (lf 1368199)) (node (lf 11879669925) (lf 918833290633904180) (lf 11879669925) (lf 11879669925)) (node (lf 130306155323533) (lf 9150548943038434689100) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 127558583386204) (lf 17114718439) (lf 17114718439))) (node (node (lf 783713206178758790) (lf 138549069389948) (lf 7010555469509138186272) (lf 783713206178758790)) (node (lf 1532083) (lf 1144039660281905252) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 9371981935014948159574) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 1153024868095590412) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 1144016568860000314) (lf 8560081975002093977638) (lf 14563877015)) (node (lf 105016045559987) (lf 9150593962542034059310) (lf 105016045559987) (lf 105016045559987)) (node (lf 1576329145255411790) (lf 1022418279878557708) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3227907) (lf 8560117990604973473806) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 1026940568519524357) (lf 7674701321951836094524) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 9150620987438333214772) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 1022421579755667488) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 972874282441244692) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3219847) (lf 1153022669743390742) (lf 1187973)) (node (lf 1062952877965000868) (lf 1026922980225876026) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843434573) (lf 9298276018015710412876) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 747674506507747340) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 1035923580733145134) (lf 7231970441589584003104) (lf 10805715085)) (node (lf 103916265447589) (lf 8412526041208705155118) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900407449987498008) (lf 1117012562409291866) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956185305) (lf 738668406630416398) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627467) (lf 112159112429644) (lf 7010591507102250238000) (lf 12550627467)) (node (lf 1548475) (lf 7896044232040197341236) (lf 1548475) (lf 1548475)) (node (lf 140752589619408) (lf 1022431474152505358) (lf 140752589619408) (lf 140752589619408)) (node (lf 3293453) (lf 8560226076996030562318) (lf 3293453) (lf 3293453))) (node (node (lf 10846892702916925472774) (lf 1117015861816655968) (lf 1044939574134669374) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 981886979388588090) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020815994978472) (lf 140752723410980) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260741) (lf 140750105313300) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 6051225692985136201750) (lf 1138821)) (node (lf 3825606697) (lf 1144040758115811430) (lf 140751984623704) (lf 3825606697)) (node (lf 15638012101) (lf 9371927876426256826426) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 1022431476971077688) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 139647037456389) (lf 7674566195271317061658) (lf 10403045515)) (node (lf 97318524477583) (lf 126454441230414) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1117018059967332430) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 6051252709085342334988) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 1008905279020367879) (lf 1044923081460252704) (lf 10182836929063844724740)) (node (lf 16577257623) (lf 9298077843139431333934) (lf 16577257623) (lf 16577257623)) (node (lf 1794139) (lf 9372081019704308629600) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 6051252710184853962766) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282391) (lf 9060614222) (lf 7674737344151785357360) (lf 105014166282391)) (node (lf 140200551768223) (lf 1035926877187457076) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108474179749) (lf 17181728788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195163) (lf 747685501624123412) (lf 3195163) (lf 3195163)))) (node (node (node (lf 303109) (lf 3457381) (lf 1153009475603660822) (lf 303109)) (node (lf 3959775267) (lf 918829992099020846) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1008918473160114252) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 124807858061382) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 119857371365383) (lf 7305649331493499338784) (lf 1171471)) (node (lf 7583703081) (lf 1135026963469008986) (lf 7583703081) (lf 7583703081)) (node (lf 134154915823812) (lf 9298140915524447191126) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007221) (lf 7674638245168773726220) (lf 2007221) (lf 2007221))) (node (node (lf 1677910037) (lf 102263641718842) (lf 8560172045895129923620) (lf 1677910037)) (node (lf 16711622809) (lf 9298122879135705120814) (lf 16711622809) (lf 16711622809)) (node (lf 6510305367) (lf 1135043453861691504) (lf 6510305367) (lf 6510305367)) (node (lf 1153061709118619838) (lf 7674593210272011567118) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10805829785) (lf 117656670568534) (lf 7305793459875714990136) (lf 10805829785)) (node (lf 1597507) (lf 8412724202890844700724) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1022408385213284378) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 90166127788052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335877) (lf 3539313) (lf 7231916392896497319958) (lf 335877)) (node (lf 12684976269) (lf 1008905283181477940) (lf 12684976269) (lf 12684976269)) (node (lf 1062963875027697804) (lf 981896876469731404) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722499121) (lf 140754334580840) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288473615) (lf 139648580960263) (lf 792721501521838112) (lf 3288473615)) (node (lf 12550824083) (lf 1144040759793533030) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 9298276023513268551766) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 7674737324360576057356) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 112155421147143) (lf 8560118003799113007142) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9298185929530488422446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321697) (lf 1044959917515800588) (lf 6510321697) (lf 6510321697)) (node (lf 3547567) (lf 7674701296663068655630) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 119855693824090) (lf 8560181066288524214332) (lf 10773348921001831055364)) (node (lf 15369609413) (lf 1144013269855240244) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 124805307924512) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 846777889042399252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253521) (lf 3441021) (lf 8560145016600784257046) (lf 1253521)) (node (lf 1062952877964951692) (lf 1135009371282964538) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62127843434513) (lf 1008923970718318670) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 855760899175251980) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 95665028186119) (lf 7674701306558673305632) (lf 14027071633)) (node (lf 1098981675520925874) (lf 9297969756748374245422) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101272279) (lf 9372063002007264231514) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302812360920) (lf 936826793187508238) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008776331) (lf 1144026463994478597) (lf 8560118009296671146032) (lf 102815008776331)) (node (lf 16980091061) (lf 837768494254080052) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214162190496) (lf 140754333843470) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244303) (lf 1153049057485979662) (lf 3244303) (lf 3244303))) (node (node (lf 11745435815) (lf 1144037459110920199) (lf 8560226106682844512324) (lf 11745435815)) (node (lf 4899528773) (lf 102262098214970) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 936839988602601510) (lf 893003) (lf 893003)) (node (lf 3227975) (lf 1044939574134423572) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 972886377069330452) (lf 548869)) (node (lf 15503515811) (lf 1117018059967332357) (lf 936857580318883910) (lf 15503515811)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1022418282294476848) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3408255) (lf 8560181045397803286550) (lf 1646761)) (node (lf 34637904994343) (lf 1008918477321011276) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192721) (lf 1144031961552699470) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 76971988123660) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1144009971924451374) (lf 8560172043696106668064) (lf 1812111379)) (node (lf 12416606359) (lf 8264979110216524578862) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930391) (lf 9298185957018279116896) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854496202495295672) (lf 5903633721598635327502) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12684845197) (lf 119852807864327) (lf 1153024870511509552) (lf 12684845197)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 124805710135316) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 828744798566531092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3244381) (lf 6051252714582900473878) (lf 1335431)) (node (lf 12416524455) (lf 139646903238768) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 9371954898024021098554) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 124807186972732) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 98966650126343) (lf 1153018271965249562) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 981902377114878038) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 1144040757645852750) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 7674566187574735667212) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256777027746147745798) (lf 1035926879402246196) (lf 7674638258362913259556) (lf 10256777027746147745798)) (node (lf 1107989974287171734) (lf 1026916379263615022) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 137453652033738) (lf 1135032458745348196) (lf 137453652033738) (lf 137453652033738)) (node (lf 1153060609606975724) (lf 7305631307199385174030) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 105014031999119) (lf 139646433083397) (lf 1153035865627951152) (lf 105014031999119)) (node (lf 4228325425) (lf 8043744285419708792884) (lf 4228325425) (lf 4228325425)) (node (lf 9003074083391570215076) (lf 1022413882503069718) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 882793492458504212) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3359083) (lf 7674584207470803320854) (lf 1105927)) (node (lf 1532075) (lf 1026916383156109358) (lf 1532075) (lf 1532075)) (node (lf 100344827939109294114947084) (lf 1135019264605536332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 1044959922079203408) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105863866925062) (lf 126454441500774) (lf 6789149504627947126816) (lf 9961593105863866925062)) (node (lf 97318457376912) (lf 1117015863494377568) (lf 97318457376912) (lf 97318457376912)) (node (lf 16376332484) (lf 9298167937122211463254) (lf 16376332484) (lf 16376332484)) (node (lf 8523800663) (lf 7231952416195958210572) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1026922976333217797) (lf 8560226089090658467876) (lf 3825410069)) (node (lf 33539064422427) (lf 981880383795314734) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523620431) (lf 124803965157388) (lf 8523620431) (lf 8523620431)) (node (lf 141304358969569) (lf 792711605917188110) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1008894837821472912) (lf 1144031961552699397) (lf 936849883737489464) (lf 1008894837821472912)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 124804905271322) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 936839987327189012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3252619) (lf 1153018271696814102) (lf 598041)) (node (lf 15906349233) (lf 1135006072748081204) (lf 15906349233) (lf 15906349233)) (node (lf 44535523106831) (lf 9298167931624653324364) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 7305550241306580729868) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288604689) (lf 95666437734446) (lf 7231952427191074488352) (lf 3288604689)) (node (lf 33538661720085) (lf 1144050655398183032) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 9298167939321234718810) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 1153035863212032012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1270064576834265098) (lf 1008918473160097797) (lf 7674728331454972461094) (lf 1270064576834265098)) (node (lf 1548349) (lf 1135002771931398190) (lf 1548349) (lf 1548349)) (node (lf 53332555800609) (lf 1022405085873045518) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260681) (lf 7674737325460087685134) (lf 3260681) (lf 3260681))) (node (node (lf 12148056227) (lf 1144034160575987717) (lf 1153040264479834172) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 7896125300132025040954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 1022420480512458788) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375425) (lf 101161244229652) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3490127) (lf 1044949469739221012) (lf 548871)) (node (lf 2751782949) (lf 1144039658134208517) (lf 140750776664134) (lf 2751782949)) (node (lf 7047159881) (lf 9298122885732774887482) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 124806381666352) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 9060335621) (lf 8560226081394077073430) (lf 1812045835)) (node (lf 34637770711055) (lf 1117004868378099788) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556881) (lf 1117012562409111630) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 6051207673089068548108) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 918833285130780679) (lf 1153030366995988512) (lf 12013723795)) (node (lf 12416508055) (lf 9297996778346138517550) (lf 12416508055) (lf 12416508055)) (node (lf 16711950553) (lf 9298194964217533874272) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 6789077437138304417806) (lf 1007675) (lf 1007675))) (node (node (lf 103364831690892) (lf 123151745400839) (lf 8560145030894435418160) (lf 103364831690892)) (node (lf 17114325179) (lf 918833287546896436) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483045) (lf 124807320944660) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326229) (lf 1044917583901540372) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3277151) (lf 6936696430122569564182) (lf 1597579)) (node (lf 15637749925) (lf 1135043454465704056) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 1116994970223247418) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 936853182742134846) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155211) (lf 10603839493) (lf 8560262112390119358490) (lf 1155211)) (node (lf 8781505959783715651750) (lf 1117010365936238678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1135043453861691470) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 7674584201973245181964) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 1116991672560844852) (lf 8560118002699601379364) (lf 10671562903)) (node (lf 8120639541) (lf 1135002771931119662) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 9372081021903331885156) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1139548161054703804) (lf 1153009475066789902) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 855771900802187406) (lf 981902375437156438) (lf 7010609525898806263864) (lf 855771900802187406)) (node (lf 4094107681) (lf 9371909858729212428340) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798886) (lf 1130517865746268182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 1044923081459761172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3285391) (lf 6789149499130388987926) (lf 581639)) (node (lf 11745452171) (lf 1135002774213197870) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 8412679180088710447180) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 140751448006736) (lf 8523735119) (lf 8523735119))) (node (node (lf 711647915559436422) (lf 136350046027781) (lf 1153012774809681952) (lf 711647915559436422)) (node (lf 12550840499) (lf 125354929684580) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1035945569556414550) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 8560117989505461846028) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155865) (lf 1116994971229945914) (lf 1153049058962374692) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 8412724199592309817390) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523538511) (lf 1022407284762116108) (lf 8523538511) (lf 8523538511)) (node (lf 141304291885280) (lf 7231952417295469838350) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 11476967587) (lf 1008926172224684122) (lf 1044936275599786040) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 9298185932829023305780) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243913) (lf 1022413883174158368) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375413) (lf 882802288551657492) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253511) (lf 3449251) (lf 7969822184643240591382) (lf 1253511)) (node (lf 15906152589) (lf 963872585442574394) (lf 15906152589) (lf 15906152589)) (node (lf 1712209) (lf 9371981929517390020684) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 675616911396077580) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 981880385338818606) (lf 8560118000500578123808) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 810743595673223214) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526963769431) (lf 9371972930014716657754) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 1153049057351761932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698143899) (lf 1026932874152804428) (lf 1044926379995136038) (lf 14698143899)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 123709622460577) (lf 1022421578547707918) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195149) (lf 1153030365788028942) (lf 3195149) (lf 3195149))) (node (node (lf 15369412773) (lf 1026943869269082208) (lf 936853182272372798) (lf 15369412773)) (node (lf 127008023044291) (lf 9298077849736501100602) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 936838890701586468) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3547567) (lf 936852081955274772) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 17180622868) (lf 286739)) (node (lf 3288670245) (lf 126451354222597) (lf 1044949469739319376) (lf 3288670245)) (node (lf 15638012103) (lf 981886980865081402) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 140754334122032) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 126452897726469) (lf 140747555438614) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 119857371365454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123159329734800) (lf 123152819290190) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859795) (lf 7969669056758351577100) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618670227) (lf 963869285229969460) (lf 1153035864554209312) (lf 945853788618670227)) (node (lf 12013854871) (lf 8043699246124900122670) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930377) (lf 1144037459111051360) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056379) (lf 7674521152677973508110) (lf 2056379) (lf 2056379))) (node (node (lf 88521357615247) (lf 126450682937351) (lf 882802290162434096) (lf 88521357615247)) (node (lf 12819226783) (lf 981883680853704756) (lf 12819226783) (lf 12819226783)) (node (lf 107598382910851810972958756) (lf 15234465812) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277079) (lf 936833390257324052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1144052852877934716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981896882577490058) (lf 9372080998813587701818) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 124807723843652) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758505101) (lf 117658348462166) (lf 6789140497428692369440) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 1026940572411920474) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 8486484176279750525014) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 6789194529629104635916) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 1144013269854748677) (lf 1153024869706203172) (lf 14429708439)) (node (lf 12416622745) (lf 8486466139891008454702) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057741) (lf 9298276032309361573990) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304358887615) (lf 8560027918612425900046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509830169) (lf 1026938369496236037) (lf 1153024871048380472) (lf 6509830169)) (node (lf 1441185969646010400) (lf 9150566944242804670516) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 131407143297191) (lf 140754333909014) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 846766893925957652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3457393) (lf 6789194535126662774806) (lf 1630343)) (node (lf 12685025451) (lf 98966650339380) (lf 12685025451) (lf 12685025451)) (node (lf 1062963875027697860) (lf 9298122895628379537484) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 17181728860) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 138549069406332) (lf 7231916398394055458848) (lf 1187857)) (node (lf 1466531) (lf 126454441312358) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 1117010363386036310) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 7969849200743446724620) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 1153018272770555942) (lf 12416458905)) (node (lf 105016045559963) (lf 9298167915131978907694) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 1022421578413490188) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1153022669206519822) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1035947767908483077) (lf 1153025970828460092) (lf 1351717)) (node (lf 15369543875) (lf 9298194940028278063156) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227529) (lf 1022425977802244128) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 96763197653012) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253509) (lf 3375485) (lf 7674692293861860409366) (lf 1253509)) (node (lf 1062946280492531852) (lf 1035930179480633402) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 44535523155985) (lf 9372062994310682837068) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 792710503452540940) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1035923580867362862) (lf 7674692299359418548256) (lf 11879456909)) (node (lf 134702591025317) (lf 8486313017503677579310) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900403601495359512) (lf 1135026961187209306) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 792711602964168718) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111115) (lf 1117004865827602437) (lf 7231952435987167510576) (lf 14698111115)) (node (lf 16980091067) (lf 8043618184630142189620) (lf 16980091067) (lf 16980091067)) (node (lf 123709555343520) (lf 124804099964942) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326221) (lf 1153035863346249742) (lf 3326221) (lf 3326221))) (node (node (lf 88859811084653856798556166) (lf 1117015861950873696) (lf 140750239793214) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 1008908577555464250) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 1022413883576811558) (lf 909421) (lf 909421)) (node (lf 3293509) (lf 882809985133166612) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 6493947550754970746902) (lf 1335429)) (node (lf 7046832169) (lf 1144040758250029158) (lf 1153049062452035672) (lf 7046832169)) (node (lf 14564335817) (lf 8486511182484352008250) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 124806918537272) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 95668115906606) (lf 8560027925209495666714) (lf 11476787339)) (node (lf 131403519221927) (lf 10604118094) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 1135032458745249870) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 6493974566855176880140) (lf 2007157) (lf 2007157))) (node (node (lf 1243022085866012676) (lf 1008905281637974068) (lf 140748226527264) (lf 1243022085866012676)) (node (lf 855785096216887446) (lf 9371864819434403758126) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6241869851) (lf 9150621013826612281444) (lf 6241869851) (lf 6241869851)) (node (lf 14020088513050675216444) (lf 6125039686479826386958) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014166282383) (lf 136348368306254) (lf 8560181059691454447664) (lf 105014166282383)) (node (lf 1144019321196232862) (lf 98963563331636) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307497435301) (lf 17181925396) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244315) (lf 792721498568917012) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3359079) (lf 6493992586751244533782) (lf 565253)) (node (lf 3959775243) (lf 95668115456046) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 1026932871938031692) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 1044959921408114758) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 119857371734106) (lf 7674584212968361459744) (lf 9961448974183116652550)) (node (lf 7583703057) (lf 1144034162723766362) (lf 7583703057) (lf 7583703057)) (node (lf 14497235140) (lf 9371927891819419615318) (lf 14497235140) (lf 14497235140)) (node (lf 8523817079) (lf 7969786150348663422988) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 963872583899070522) (lf 7674737337554715590692) (lf 2214797335)) (node (lf 1116994424494424216) (lf 9371909855430677545006) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510305359) (lf 1144050653250650224) (lf 6510305359) (lf 6510305359)) (node (lf 1153061709118554302) (lf 1153012773601722382) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805829777) (lf 117656804786262) (lf 7674728341350577111096) (lf 10805829777)) (node (lf 4765294659) (lf 8486511179185817124916) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1022413882771505178) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309863) (lf 1044925280483049492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598021) (lf 3359091) (lf 7674638250666331865110) (lf 598021)) (node (lf 12685025445) (lf 1026919681690992692) (lf 12685025445) (lf 12685025445)) (node (lf 1062962225558880396) (lf 9371927886321861476428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 639588114242846732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957263) (lf 139648581034110) (lf 8560081971703559094304) (lf 5435957263)) (node (lf 1482805) (lf 136350046027888) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9372062999808240975958) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7969885229540465754124) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707979) (lf 963882476215304197) (lf 1153022670817132582) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 9150620984139798331438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288977) (lf 140752723214348) (lf 6510288977) (lf 6510288977)) (node (lf 3383707) (lf 1153025967741452302) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 119854284357639) (lf 1153030368875036732) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 9298276004821570879540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 1044959918857977888) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440955) (lf 855785088431357972) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384593) (lf 3473789) (lf 7674728322658879438870) (lf 1384593)) (node (lf 1433647) (lf 1144016570537721914) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1035945568885194830) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 882782497342128140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 1116988374025961518) (lf 8560145022098342395936) (lf 14027202705)) (node (lf 1098979476296319140) (lf 7527109347266800336942) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564384969) (lf 9372081016405773746266) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360888) (lf 972855590743343118) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073901723) (lf 117656670355534) (lf 1153022671488221232) (lf 120409073901723)) (node (lf 2072765) (lf 9150422829054728552500) (lf 2072765) (lf 2072765)) (node (lf 1153045214162190496) (lf 124804636262420) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3260687) (lf 720658405899026452) (lf 3260687) (lf 3260687))) (node (node (lf 127005338443943) (lf 1144037459715145824) (lf 1153035866970128452) (lf 127005338443943)) (node (lf 5436416071) (lf 1116994970222968890) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1022431475763118118) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 936856480001851412) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p35139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c37e53858da21bf29c1c041008a117a9c0c50109c120f642c883c8ef30124439877901814dfe32485ac8ecb219c3b2806a8f5b20540dd87e50f594d4e035935303b54df635386310b020bfc17e81d706ce165438e937b907621bc43e537982a602229bbc29b04154dd69ac93570e01205e40b879190e61e429abc15726ad218643d88610cfd1d9e3b3806aa6bb06ec9ae8794a6e720643c3c8750f0d4dc629a8c68a6df01ac054936da68e1d8a9b5c105024d4da69b4853d0a7e15046435369a6d2326c2a48cc8a6d3152c2a68c7c996b32242a78cb4a6cf32fc2a18c92a52b15142a38c7a8edf4a543b7535b870a4d6a9b2c05300aa0ca2431c86f10c619fa3e8c87b0fa1206e433881aa6c71e949b0c8730ef14d7e40d935d90ce1ea29adc38316dd4d1e43a876e997b32f42a59346997b32f42a78c90a6b305649abc0fb01114d5607e808893e30dbc1b58b7a93df27bc4f88088a6a71ec43b153518d2a1a0c26047678ece046c427878aa53b01ac94e881ca69f206c43388108f67219c3d9534d94222854044534b81e602229a4c15b01114d1e2a68c84a45b1c449165345895e0f1c1f844c7842e076a25fc4bf0d0e131a996c7150a5614a430d932ca6870f1c1e084bca68303f40e38085093148de1ba923685bb0b7416d92d8a67f1c4c36986550e754aae38a92aaa67b08f40ed533b8e224aaa963c0fb038d211e3058661258e211a407c835101d4ce607f80888fc71fbc3f1533788e64862999c41f09c5211642c8844a62318443069310a6574cac5f0933325662eda441c8830fb61cce38587330cee0d2a99ac70b0d8e0e1439953338c2618449875331892e21da997c66305720aba996c68f0e814ca6308860d26514cae308860d14ca4ca61cd85eca64f184430685ec8b63160c2d8532581e2033a991c61f0d2e14b2990c3e50b594c7e1e98036a63b1714331531784620cfa96dc41d011148a62179228a4571c5c98b836324560b6c16e92daa6371e943cdc8730f354c6694e806aa62f1c5c313825104a6489a98ac22f0be51f6641887d8a5ef13f497b53138e2e4c4636b87389097212c305530f8952149a926c17924994c3636a873890f31c5c43c8528a6171c5c0bc852b0a52189c43cc69b06c91d6e3ad8878a61311d4332524d8e2e4932983c2d5257d48d638b92348ebf1d7c43b871ca60b4b64314530387ba115a980c7190e954bfe0b692f0a5fb1c5c12683930cb20d743488740a5f318f497c52fb848e0dd497cc0bb04f1208e4428822a5ef129c27252f584a605f496a52f382da4b561c6871725a94bc638b82d5071a0d7a977c4ab095a00da953c247254d4bb694f87c6a5971b7409b8328a54f299438b92cb254d13a6428866489c713a434784e2a5d74aec974c70b0d8a192439952e789fa15da972c3990e754b8e11482230b454b862c3858b04154b7e3af88470c154b763058877110a211a96dc435086600da96cc431085a00da96bc5c50b5d4b5616a8364a5a716242c580368a5f12bc29752d190fe202642c8808a59f198c966c87910f6214a965c38d14c94b26917885089cf129c27352c7910a2142962c64325871c2c39952a385aa1c5c1c6824d25454b061c6824705aa1c5c95152bf8dba04dc19152bd817609da95dd29f11054ae619192b78d3613aa421c86f10854ad611d82909093212430545b187ca16c2959c54d17414ac607b82c6a55f02ec13d52ad895e1b7409b84eaa5571ad439352a982b60cfa953c2d525454a9611d82bb05214a8e0b68364a543208c94fc88510ed1f2e42c87caa53b213c3b3529b85b21a740888322a5330f041f943038086088c0e681f085f30be43448302a52f1e1c94ac8750f4d059e257852882cb059c0088164a5270b3c1ae52918dba04e2947c2cd0645489636d9224a51b104c24a528b8d221a6c2705289a512434411090dea513087410f90eea50f4a1c88c840d22214a1e207840b22294a162c385b70c514a0e35e82fca4ff015c93f527da4fa441c2029114a207440c1ff83fd2209440e884840522054a06940910d07fa441a940c4030812440a93fc3c507e149f620684092209488e91183f724f710442098456a4f31c5c1238628a4ef084410f90cca4eb01541138088a4e7061c7d15271848618f42178628a4df015c20b8088a4db448432f9116a4d7161c38986d30d391ec643a87b0a4d3055c0e3526781ee03e486d526581ea03ec75b5263891a0222930c1c10af1497e210808890bf497439188770ebe1f6c42f834b0c0e19fa92ec5f90bfe19fc1a5886310de1f7a92dc4af0e2a14bc21983f2892f22143ed44918922020424b5259826e06ca92bc13709c91fb63f68d34a4ab0b3c18052538d6a18ec397c71106fe1cba2d0c5850b4149463ca88670ef9493e36e869ca49b12a4294524b8e2a10bc29647ed8a8e32823aec75d0fd949260f792478b0a0f742d352458e2e091c1b152438e2e0b541ae523b869a19c491d5241910e1f7643d87dca47f0b2c1a5523d8c761ad4394523b869e17fc38e5239883a17ca91bc24706c148d6123837505aa0d8a424c87b109148ce35086330e3913be27786c324631a9419786e6a45f2214441522d8d6a1cba915c52d0d360d8a914c4a90a59489e29684b5096e00da912c5870cae08242e05223878a0fe22f6c6d70e8117ae2f580870bd9) (ReplayFast.packedGroup 6 0x2ec0c9541f859e0bf2922c375248950763c38760a83707bca0cc6390b4d48ae0bc922aa82f10bca075293848e4a4aa0ac25104a64bbaa09c42f261d4aae98786132555504636986550e71503e31e80bb08b9503627686e2a81712a425e52bba5761c72a04c6570b75501e07982b2a80b0b2c1b69400a8070f041f853378a6e4cda98fc2d1263e1312a00c71d26620d329ffc6550da6105421185baa7fb195436985c10b7608a42fa53fb894e12f2948c10d25214fe61e687f900d54fde3518592a7eb21d49f9c6e310d3204c43442fb86560bea9f8c09d01994fbe35885130e014fb63ad886aa7d708d42f753e98d46171c37253e7846a17ca9f2c50f0d621bf29f1c24d06b94f86165834ca55f18dc95753df87ba12f29eec6b305f94f3e09387910ead497635c85a08a171b3c041850b0e0a497438053bd87ba129c27e86b909794c0e31b9302a75f027406753918cb24dfe3658738a6fb10bc29353778cb24c329b5c6590e7d4d5e29b933d8c661c6a972c63725c918d631a933aa64308cc2f752e58d724abe1ee85a0a4e712bc293525d8d5e17ba92dc2330be5495e07880d2a47f0f041fa523b80724e42913c70926f9217e384885ea44716149de48858e2a489a2fdc5fb24b921ee384923a90eb1b24990487380ae488a437c05724b521b62c193ce90cf1b7492b48658e2a4eba42cc71325c9215e387923e909f012c9b5484d8b064dfa425c05526ed20fe1189356907700f499e44c7807a131a41cc63d255d20d60c19272869f1c3c1a745938b02164a2d6c5830b59078601e81e083bb00f40ee41df807a077a0edc03d03b50f3601f83cc815300e405440ab807202aa056c0390159049e02581268257012c0954129809604a2092c04b0249047601d811c817f012405f40c38092030a060c0490181031e02480c6818b012406241f7809a07da0fcc04d03f107d602681f4824300ec09043cf807e0f3a0f1c03d03c5047e01d811e823700ec08d43e9809e0fa21f3c04f07cd16be2c185ae900b21ec402483390f620e2409c885107d090642782408037213c00d47f5909e1fd23dec84f0f791ed642787b48ee7213c3b9477f909e1dfa3ffc84f10251ff642787fe8eab219c3aa47f390ce1fca3ddc8670f751e5643387948f13219c3c447ef90ce1ff23eac7ef0fa9202e41a880a90632164425482b90b2215a414c86f10d91f4e43787d2904321bc41d47e58fca20ca40ac7e510511fe63f287f890031f9441047f18fca20523e6c7e510011da641887688f8b20c43e647bf90621efa3dbc8310f6d1f0e43a87f08f3b21d43ce47b990e620aa3b5c8730f7119fe432867e8c17213430542418f8609023b4c7c5048101ae3b5806a8ec71da403547618ec601aa3abc76100d5006e3ab801a8eb31d6400d47558eaa006a96bc6410b064b5a1a5c70f06950d4e3878352869b1c3c1a643518e1e0d4238dc7090e351c8e38487228e431c2439052338e1248ca292c70d0a4916562c085948b2f16042cb45998b0216629e6c05727994c960289324a5f718f497d534580ae4d1291bc717246d4c36389930ca523014c948523d8e2248f2971c58525c54a6602b92988a5f1c5429741678e2a059a949c7172525499e07a92668417015410543f580ae0fd21fcc05707f10fce02b83f287e3015c1f843f780ae0fda39ec7130e791cee389873a8e7f1c4c39f47398e261ce23a0c7130e8117b638985ec8a571c5429545298e2a14a21b2c71706c9149e38a85268a5b1c54296530f8e2a4c3a395c7110e5507562c581d4879316241e440d180a2034206ac05101a917062c385c08273014c09c40d380a2034a066c0510199033e02880ce8b4716142d145a58b0a16922dfc5870b7d16f62c385bc8b77161c2dd41f1808607c21efc04507bd0d7638b835c86bf1c5c1af43618e2e0d821b1c71706c5169e2c285a68e5b1c4439647298e221ca2393c7110e4d4f2638493c8a7831c249e052298e2a48a29d5c04327554c8e38a9322a5c3015497053db8d96220a9ecc0e701d643aa050c0a10c51046603581190f0e1d8a8b9d1730cbe45b29ebc3f50b120f1c34e53d58d3a045c9e853d3896212cc01b53d18c42187c05392d2a79f19242d753cd878a0fca9e5c6850d1a1bf29e4c70d0e1e306a9e3caa30a9e2ac29e2c2d5071a4b2a9e1cac90a822af29e0c70d0e1633fa9dfc05709c54ef62c5862103e209da9ddc5810b0634829dcc6c50d8e334a19dc33d06754ece9d985470a8a32129d9cc990a9e331a383d3b30e0d4ede36786b10a021c029dac24706ea060c13c53b38a8e150464847079932153467347058e0a1a0438353b182aa054c38053af8d6212a434e433b867602229d6cfab1de6119c7d453ab80e2009c0f84efb9df63fec2338ff88ebf1c243af53a984760e24328880d8e1220329d3c04527414e9635386310e3b1c2438e53a3a26e3fd417291b6a743143c25f529f8082010c13d471f8e121c7a91fc23b247d220e35886fe901b1c7494f88828fb72164406475f8ebe1f6a9cfc8810eba0ed2975c70925d61c72269c4d30d394e7616582e8a73709dc9ccc62708bd4e563599394a72f1f2c3f0539580860b349ca47c7910a1f1a9cac33905fd4e4e1078e02a6db4db4035539180d64db4056538f892e1f9a9c6c04509894e2e25484c4a7131b3c28386fca70f)) (q (ReplayFast.packedGroup 6 0x54662ac85570e7e5464755856329ea3b9aa8cc0f10e7e0b1c112822b046608342ac80ad0ee2546489090c3219e540e3d987bb0396540aa8cc0f10e7e0b1c1188233010e02e4a088557036e158c2b093db2a311cfe32c82a10e7d546692d849907ee485490d920b0a36013c201815b2396088491d55158ab2155c76290e10ac615848d391a9083e52a4a80cf4b239b03cc24c4559817250448e695150d964e4439e8559010203ec07783f72a0211eca8c855b2a3628faa8cd5150d961cf40cc80b9239a4e442ac80fb01de504404083f72a02156ca8c951b857646aaa8cc48108f6142c9148b12aa033ddc8d3920b057611ac59084d1147e06748484559aa2a1b2c39c861b0e7a4e448e680b90aae15640ac81c7033214ac28582bb2a020b1c11882331105545e3bd934701511c16163823104661c122acd1cd0ab154568e68559239a02e42ab815929ee020404381c72a1a0b1ca8082bb0a16544e254951182de14a22acc5590abe156c90e550f8d021a3c260550d8cb20e7439f550b8dae1ce22acd2150ab24862a84c60d0c361172a23c63d288d529e28f94a6a9f71fe43c754f782b2146a9bbc149297947368e693338dae1cf28e6c55707364d02285c50b0a7a150c591450b966614fc59040b98aae1b5439e80b90a164d0407e819d0932104c999450b817253dc15f82bb05724c3430d861d0c1a4ddc28591cd0a7e53ec13c8ee7030a42b48088107294d53ee0c480bb03064864396852b169614dc58b51cda39a09e405d8b1324321cb429b8b2ea39b0dfc5979219281e14dc589450ba9ee0aec986861b26ee11ec240940f1625116e24b87e7076d02e6a7b930d0c3a18349bb91cd017253ec15d82b9222e49b423d8481045e4af458940b9a39a53dc15d9377282202e422d911724da11ec2af88e711d2446c21195050112142c2f9445ba39a53ea05cd1cd29ee0aec986861b0c3a18349bb941129f6020415c911724da11ec24085ef162602e422d859d04ed4736a7b82bf05761b5439e93770aae124421c91cd2a12126407980f91e5e3aac04680ab0eda4d8405f55098842104c20f912109c2446c2718687095e1bf418590f10dc22d2429f8b2caa0f021c03f8498a39b53dc1d9855709220afc15d86d50e7a541c24c8413083e138c18585612399541e07c950b2a120234a83550b81e615747bd550981f210e405f877b268e02b4a83c55d1dd9541637d85f2a9ef1b5439e93770992155ca82849129ea10e4a7b91a9083e126406b80fd01e603e48708f4b1d8a06dc04680ab0ee21db43ca9361018211ac8d084d90252419aa82d50129f6541488b855b223d54169bb86d50e7a155c07d82c701060e6c0e3550383ba17140fc5501a34e156c8d554ff8ac6469aa7ec4030ec953ee2b194f98aba4862a7bc55709da1584870934101fa067424c841309c553d607f849929e7021c16354f18c5a1aa41b7871ca9df1b5c3a2873ca56f1b7409b92b7259553b636d8657041216f2a75c82b0fd553a6309862704e9539e22684550c510c9e10c803d0096050498c431f864e1a4418f54e5846a108c37d85f4a9c7052408284cf024d53863708332a9bf072c03080630f7e1f643db81f90666171c0ef54dd897212ec34e54db8c7a117aa6cc1130d39535e01983f0a9ab041408d54d3849200daa68c08b0151533e0e881f0a99b16742fa477580ce019403481db0f6e1e343ba94cb823a004405454c380ce0194009801729855326a5881daa98f0c44183869ca98b1dc405454c381525306a34811aa97f072c0ee54bd820e046a417c77f105d52ee427879329731e1c08d54b7802202aaa5ac06700d2077ca588120a96707e43d7c76b0f5d52c63db878ca9530234a5454afa68e1deaa37c11d28de049aa56c2d3006d521ea43877ca9530304a54877aa957042c0b181270f2a1e7aa54d3470155529e04780a9294b058c3cd876ca947025407680cea9431a6434683248e671c3ca4f88310fc2222c399549f8ce619eca4ed2c3248349041a5549b845607c2a4cc0fb24d1525e09f948b02161df43ca8126a5b7011496d5495a63201ac3cb87cd024e00641f3549390521b92a48d37b0b25523e0858124a91b037406d90daa9170244060548981d2037c79054878f2a0492a42c03b007e00f47dc54838db61702a40c1cb03f151fe9e984e4a8fb1a6c272547b822e00daa3cc23b052948fe208923ea8ef072c0ed54758e2e0b54927546385aa518aa39c0ef01a551c608e946f8f0e1e4aa36c2e51d4151ae10d9318a8d31dcc3c5546785960da41a6546580fa0b1aa31c38b049a0d92a26c6d1289951861048328a8bf18cc390545d821a04e2a2dc2d528b11ca619c8728a8b3091c1ba835c97db2ff42398beca8af18741b2545585aa1a72a26c6b32899514e35e869ca8a3108c2fa53dd86da215a394c2cd27b91ade35b872890b31b5c32c8858a89f0b5c105544d86721c02a25c24304f1512612182b2a88f090c314544581c202b29c3c6cb270d510e32c83930e8151060f78300a87f2e3c2398b9e86bf0dcc1af543d84560b1a632c63318c950ee365873ca87307bc17c543783de168a1afc2cf06bd50d62e185bca4931ae492454338d521c7aa18c7650ef950be3509356a85b189c13c542b8102071aa14c6bd0981509e26084bf0d720f7aa12c4a70981508e1e984bca843) (q (ReplayFast.packedGroup 6 0x3360768095019956f604780a8ab7716142c5949aab7303ac06e8d74ab4f569c5ea4de79bce36341708d849bcf0b8c1728de69bc7086c10a8de29bd300fc01e8de8ab6f00f410d840d009a4d4e0e59352ab6b56d43b054cb8eca1d843b88787299556d63c38120ab6702540684e039bee38441088e029bef087c10a8df6ab631e5c09355af8b0e36646ca8d891b0e197c6c884650b563282ad6c07f00fa0cfaad5c085010e0cfa782c0751e0956a6093881709e5569e2e28bdaab4b1dbc0dd4f798b0a162c7bc4d039a0634042ea8d0a9a07171c2e68d028f9f125c3e74dbb9b8236ec1728d80ab4704fc09355a18b0a162c11781f0ab3f08bc13b522380ea01fc07c80ff244556762c2858727d64c8479f559b88320f7aacac5c51cb5564e88d8498a9c3106407c8453093550de71083b31c21383e6ee8e1f0766383a9f7c15b011208c41168276a67f03e4249529d8a9e2a627bcc22d03e13d96355859105d132d6398936919693d7e6e88dcb05ca360a79fcde11c460ecc70a4f398b0a161c78dc085010617ba782c07f01f603d49114d7d88423baa518c17702e600da504c6430d7e4b0a377c6bb286d16e62a58541180d16de602854518250c76025831d1e35137e94e84f2863b013c0268f6f1e7e0c742da85b70b723c1426f86fd0dde1bfa26fcd7b1afa013479f804f1ede0c742dc8f050b6a282426f8f79062e5374acb44df809a3cfc1878f57063a0c647af933f09bd2826518804d1e7e0c3c7ab804f1ede0c742da8f7d06063ce450494e11ef128260268f3f14620c0c79c8d7b1afa013c7b7831d0b7216d47be831714113c160278f6f009a3cfc18e85b51efa16e45188d7d1af61a2435c830f06063d5c79c95931ef22826a6e8f051ec90c76518804d1e7e013c7b780531afa35ec18e8317061e3d5c50484d909ba4edc7bc86b906064fbc79c95931ef928267ab804d1e7e013c7b7923f1eca282435886b906063ce49f78f7d1e0b16447828922a7df08a4aca4a09809e3dbc91f8f57009a3cfc6be93d7082a105c9f78f791412566618195978c721682504cf7d1eca3ce42d28a08ab2b105c2f855938d62538637089311e0b0b947824a31809a3cfc0278f6f1afa35ec35e8a31062e1372518ca310d7a013479f804f1ede35f46bd831d062e1a7425583f09463013c7b784171efa10547bc82df009a3cfc005805900b63c1408e878d0fb20c3ca708f5694131b842c88a0892031fd440e44df809a3cfc0278f6f0b6a08247be86e114620e1c48044dd89ba137c34e55918d521a9c57a558f83e20c0c11785bc86bb0b6c128835cab1b169c11785a0ab17120423d8b1287ab18dc1ea85a6ab1318f413d55558d465552ac3c0f508b9561602980510365560e1c785ecab031dfc3d05453894e514a43ac58310e955fe0a88138a5434a84292557da1b643f41d390eaa7eb19142c185cd27e955ee43f882b0cc151563689454aaf3175437154558e2e5152a56c245049252b2923c6b9248d55de37188690b5955d69618603069555ce3729571905221529cec32f273955be36c85baaadb1754331556b865e0b2c430886b0dc955a620e83deaacf177c3815565a71e0ed2ab1c7130dae5586166869caabf170c15c8662a49318f4924555d885e10cc1ef555b87a60f2217dc88b111220f441485950dca075c17d5547aa8e222aaacc1ef0c7209d2419c83310a5524ea498888a55f0f7495784bf098a108caabc4a70a3555562ea8592aaa70564aa8c0fd038d553e91792c2aa9b0b4c17e54d384fa09e40f394d2aa9712a4a1455498b8a164aaa3c82b0cc555163478702aa871b4419c928eaa831aa41b6871caa7f05e4914553d87ba1312a1bc639286d1fb63f68d0aaa770e6c09c5539851e07d2a9bc2e503b51bbe37d86ef061e16f2a9ac111021e1a72a99c7cd0f0554c632b82aeaa3354643ab552f82aa136409c4461820a047222cc4610c2611623d6c0e90f5a1222a96c2db04a20d8aa7dc3fd077e046ca7d83cc8fef1edc3fb41f78b5607daa95c03507be1ae40f495298c72168aa93c0e92a4b1ea40dd5523801202aa3e0c7cd0f8154663c88124aa07038401c804b020a1d9aa7cc6150c4e11723e2c6550e810b063b187c505814f6e42c82c69dd703fc24c47f9879a1cfe3fc8776837317cc041851a817302e40dc82bb10b21b5c39e839b147e150c52045598dae0e6c39e41b98ab23bac23d81b910b254620dcceeb017250442ab83f70372126407f80f3234211ac7a541b99dd611ec2ac80b90aae445c8d3920b037215842ae846b1eee03c439f80d1058e4f6c045820d046608ac1128ee70152486c8a4916d2a061dc2775c5591dd610e4240952329f2445aa91c557092154660408087058e43848d38561083e46a288dc07d0a353bae2ac80b90aae3bac88d85630ac2157442c93dbaa324f6c0408087083e0b1c8d353dba7b6020c03e82c7235554668d494f524294f6e28d86b10d964f6c8d3951581f212629edc0f7058e08cc11886fea237155c87080f72a2a445c2af911b10b20b1c0438083046608c49ed851aaa2b2164a7a4eeb8ab2155c77581b9090e4384755911701b23cbc39f94f49dd71564a8a95191dd63aaca548f2ea8cb020ca325521824a005c0fa4eebaa32155c2b185611dd652a47bb951f1ef13bae7738eeb2a3f03fca8ec41f0931) (ReplayFast.packedGroup 6 0x551a997c65729da08242e1932ead4f21dc30196a6ad83141cb5fc4af10cd5af691294ed2d77105c1f8531d85764c72b5cc64d0b8a59cab5bc4af26f9526e31e9589293609e2ab9d5730cc54aee95d92c2ad6b550499893dca7bf1ae49ef40a58c460292a4ac40129292406203890083b708640ed44f7829213da0eec3fd03b91d8e10a87629bcf01c46f355d9828a57629fac6c927e94abe35c92aea7af015c9eb56ad86d25ab21eac37907a95a8e20296a2ac670384b1956738c5a59caa4bc10b292d4d76085935c8aab02442aa565181be59423e1c0e10f85540e2ae96268b7304fc0dd45b78b7216daa4fc13f2a0506e621181b88c031804a4f5697881e5a5ab49c1472d254d560299354a99b051ca66560181be5802b03c0df2c0d570610795c0ad67051408d54a981b252a20fbc21503ed54de10c9536aa0b08d4a8253e98d824fa29c3c747270d5a661179698acff1064b3f561b82b2586a683c22d1a0d4d7e117935eac131074b045477841e51da782c60f1e09488e3079222aaab18acaaa55cf8c1e573a43ac64b10e9523606f948ca91303aca44486d8d8a21b2427c13d109d2136362884c90970894425431d80920c72ad9c0ed2b651f1636987c4a8371aeca0d529988224a62052c115014a0602b58c36905765ab2b57c36f05764e7ca785683871e490a169c2d32d050b7696c82dd02e20d8a9cec6a527395ab61c195652bdd5aae3f188810e3d5aa60df81bd01115a9e24b834a87ab1aec0f7883907aa092412280370d6f0b4c180437b86f61adab52c5f70bfe52729a4c231269113d611985f489e313c403384f48b4b1ae42d256a381ca10f41e7873f8e7e02b2aeec6d90b7d525602784cf292a577400195b0ad43012c0a18764ad3f08542c894be81431abc2d1409f81e2034404f80a0ad3b0054061569b8a0e138ab4cc59d03e15a5e0a786e109f55a5601f87f30eca003c1e654c3a9861dd2b49c2e502415a462ae968f837657643d280110ef15a369fe85eaad17183430e827480d3019c0328068ad1300a41ef568781e6034292fc23324bd5a1605280a30c515a0e1688036ad031e9c0dd567f88a2167c1ef567d81e6124ab3dc633085214d4221535582a24d52480c90107991cee32c839d0e7559e61b7832f274a4fb49f45279a48a49e40ba817125a559de2138442aceb4b3433256738576198ab38c6870d1e1c0288dcab3154a152455f42b58102446a156c2b50c3a0ab2b37c647052959b632c8655165159ae2c1864125bd59a62ef94ec96db2db49128d38a7c70b549f155498c565522b33c0ef275d59963169540acc718343a056358f361e12b0cc1052c69535620283bf08ca586240ec13d29a913e698c881d09f159869a3963ea9b31ac4a9a47fb8ff60f9aa64c56f038d52e6a64811c8ff752e43fd4115822a5362b2fc43f2cb70234b2d565d8bd6491e31b9246acb7036405556598ab6147c2a85657839607d2b2ac03f080a4c62a4bc09101b604fca4b94ab0a7e4d72ad2d5a50155594e20a8088ac030244b005651887e52a2b27d3192c9b1eac0dd564b88121d92afdc0f3019d1fe637886eb2a6909f621e87f92bf509ce139861504f957d60ac95f489ef13dca5c881892032404279564988260fc2b23c15b2c39591620b83f4ac8703bc0675641ab2e07c2a5dc68106220bf2417c105027a1324a5d455581be11a42ad851f018220bc2aa55fb81ca57eab1fc08f0155589e0a29626ac7b147c55a535d827e4d74093563b846a0222b1cc1592c6f03bc0e35635827a571ab19c469295158c60ca945cac5f023406c80c0ac5b54d409c562b82b649d218dc31506361a72ae3c11b0f0a1e44ae35629882a0fc2b13c1052bb1589621d83ccac470684afc561989a20f9a186c30d060a1a723e1d3470f865862b10c4a90a51236e46f88db0111587e26895e0ac3b08d419f561b883e15bc28d561988820f3400a80aaac2f013ca7e42f7803a008c04442f385ee0bcc34e561587fe11942445613888202aab08c0fd0925583e1e183de8f671b3c36683f483bb013c1df93f880d301a4a6181dd0f661ed43b8878b0152004408d4d0785e607c2671cc6119c614d4683560d828a52f204cc099013618a2b05c7650016046ab04c59d07bd581e23480c0ac0b03a406f8f22ac070a3c05f560188ce03023b3c03b0ecd57fe01d814908161d9aafec1a527e157ee21e80aaabf30554a2e55f7894e13aaafac04101ea0222af9c41f0ada126aaf8c3fd077e0f9c1e687c30ff557be1b4838310ad57b6350871c85330a641528628abd7041ca7d54cd820e0b9408e535f883a53323dbc1bb26be13ca0edc1cb0f6e076a3b1c04d080616ac3b187bf03f157a608395e78292046c9b984f2a8570564a1594f6abcb083c0e581deabc7129c28086b10985578609e95df820a52eaaeec7fd2632001c1f355db81e6107c26c80d129da0fda04fc09f05320342aecc1bb252e046aaebc4112805497e07f925eabab024405f55d3813a4b4aae7c6212b9d528619c8f789c33014c02a94a09bcf014403682b7058d37966f38de51c320b9c6c555d181b635d2ae7c27b2b7609e2397c63b0d0a1cbaae6c5ab1739572e17181470239572609e95c7820a0492ae2c13327a1570e2c2858717922f342e68bcaa7270ebc6c54de39bc64e4c6f955c185ce51daadfc78b0235)))) (q (q (ReplayFast.packedGroup 6 0x5db422258158982131428683deaecb18ccbb2581387be1312c08c61b08bd55e63519578987f11ec2408c3eb01f12045c2580d883613121bdc63b06f5602e1bc8afcb0134b0c974864f1949601e25384fd2851601625384fd09c6139434086d92532130ac01c4fd0af160062e68874afef129c27e97f6afff1b6432b85bcaffb09541318628aff705ac06581aeaff302c4218845cafef1b6427257f5ad4a4aeabf9c23b2fe555be32b956eafc35f8439357f386964cc439157f1845a5a2ab91c5d52e455fbe1229698afdb5bec2e057e98c1a5fa2bf5c62d0e355fa6a84845f2fcf106424c57e588ae1084b7657e38c86193c64b57e18d0e149aaafc24b2abd5f7e2108492afbb08ecbea436186ee0d82297c16f0a5d5f6e2e685acafb3161c2f58e5aaf6b0b2c17647cf8f9e0bb2a4ec3890ca208eca4e5273af6a186c93957d7849e0adabeac653084e4b7abb1c42b2ec55f4e30e8278aa9f1944aa756d1896a5b442935575a45e125caba57d182ee10d429657cf84064c92b9cc5832e715f3616597cb84760d42680c5d51a015aae1b696aaaf931b5cbdc57c78c5620c2be2c18d0326025c0c057c398ce326423a8d14af7b5ef45c5573385ae5ccabe0c16f02cd5efe939861b26195ef65e0847517315eee36a869caf731d4c39e57b780860c02bdac6d50e815ece1c3929ca4b30e5c92c57adaf5a2de41b78c24af6318ccb5a46018e161802430c70f0fba218294ec65125854a3e94e8aa890c7190c31692ba8c0f0e5c94746018c0219fc43187e3111255d2300c6070c015e9ebd38c27070e2c1abd7c1b1035a027406856abad56215abd6c36b06d22f12bd5cacb156a153454c44b189ca138c25883f2af53447c8e883b323555e9e1c2838316b15e962c1842b2e715e8e05b845caf431b5439e54f3810253ca938c7130cb249c2bcfc32f2d5d2186bb98860af3b090c97c579b86f20b3c12392791072079c16e5799873617b2a38c105027a51c2438c87107755e5eb89845eaf2b05640e35793859a0cdc17e57918caa16eab83c2bb2e0d116e1c18369065e116caf7578f8daa5e22bc6c2bb2f195ac619796b0af1b191c332578b8daa1382bc4c659073a1d02bc3c39b2f0b04dc0d85783816a064abc0c38314a14b561219449264a528c0e68276896704d4259811682fb1f54440417b8d1a0b541c692d502fa4d940bd92d2aeff0534ad2577d843e593abbdc4972ee55de620784f8aeef0e5c99752d78d924b5abbac3792db15dce303867b0695557e102955e8d671b4435983390e055dc6206964eaa8b1a1caa2576f881a1d92bb6c5c307961682bb5c6cd0b750a5e0268049052d5da634486910e055d9eb868b46aecb109c41857638ca620c2ba5d48b02965d2abb0c5c329d95d7e02a80570b815d7631382768f7b07d43de87969a671904699575b86ea48aabacc6410b9a1b042d7575782f2059abaac0c12ea74d8c0dd55a5811e0384ad25471a8e2049294bd29703755d462e686c10dc9515e16a838f28ae560ab75c38f2dd55d3e1c087c4ae9b11d45b9574b881a50c2ba4d6f70cc55d1e3228662ae3b160cb8e47598f7e1d62b6bc2d72dad5d1623a9676ae870e5c8e252bf872e4afa1a7c38304760d3aba0c37901765cfea7c92f8ae7b061c13b573b895e1a72b9cc64b25bd5cde1bc86baae6b04dc0d6573385b200dab98d5d70b7d5cbe3229724ae5b05740b3539d86d24e72b95c20906415ca636d820906495b7ea7696df24490ace18482b2ae4f0eb41d990f8ae4b11d43305723aaaa5c864198660ae3f05bc914518187064602b8ec6c910c550d63e5882b0522198c0f99434ae371f8424b87cb0fce0a441da81f306560c82b8ac3a321fd4cb60b7932cab1302ecb8a9588aacb08ec15d956506955b3616896ccae33195436985bcae2f1d94a93571586f2070ca1055898c7a1874a849589253e07ac93156cd848a5b32b89c6130c4e09eab88c24b040a0752b87c043008209cab86c659073217b2635c62f0c5631aaab6c62b2ad95c2e53e8383149d5c260198180a88304540c046bb8d76510221bc42708910f0e1e18436a6132b8415d8a4ea5270dc494951af8c8a4c22699c5cd0cc5349e69e8d270b8e34ca8bac5d51a6d43968d7917507624392438c75d10e15c1e3238662ae0b177cb81c6cd0b794f8e1c593e2ae0301ac3f88488adff2b9c1978a68adfb175443c56fb80ae0fbc01b56f98c3614b2b7bc81310a15bd60aa8138a8c30824a9851c58db65182837d06f09a2471243cc5cd1a4505fe0bf88790c4e14aab79ccfd1962152466f56f18a92336ab77ccf319aa15246535325855e4c9415b56edab1a17cc2d0436182da0d82b75d2430c3a17b2b74c6c10c8217342d788690dc95b9e22c845d008a4b62b72d2e30b4648e42d356e3ab0618749794391849a0e441b256e1a5be2142b6fc235082e17d2b6ec1530271557e32b82af2abe16f2aa3c2bb2a8d5b6e2ea9672adb302ec0e0818eadaf092c10181d4adab4e9443b8497245e1a9c3189401069e19dc30192c2ada718c43538594ace7191cb3944b7896a28c4294852b096e5b4621a8036ad9f081c0ea44b5896a10cc293442f885e02eca6d56cd83ce0752b65c16d2d930b3c9225263891e498ab63c69b0a4d5b16aa386bf075a1754a49d49314115b0e11a85f4aa8f190c3158a090baa) (ReplayFast.packedGroup 6 0x5d7a372c6a10c5a190c35f86e51a7e0e841d195729a7f1b94350862d0c861afc504949330c6222a372c62d0d421b94af6475585761d54bc6417d82fa0bb2692cd250a8a152c6724d259986150465c4d059a4a5d5c6824d3d80a6015c2754d31933a266c01b4d059a6234145718aad0a9e2a7a698cd2526160e34692cd0518662ff42a78a792f82302a68dc6dd05ae1a72682cd05073629e41c78d049a33335c39c4d05a6163412689c6b128e934169968a7899eb302c2a18bfc99af186c9874ca98da22192638c08d2ea930be21f846929512d961d883ab23ad2b7e02b96528c2b189c30a93828c032b7c3008b652f8233d2300c6011a7e335c2a78ca88c032d9467a860102de2b7a300cb6519ea1804654854315be335c25796f897b748949a196bc96cb180429f8ca88f9b091c1ba968287d301ac3b287cd0efa5a741f4460195be13743008d3f07362d92300c60109b919f6328880c8c03494c69e92c1185e0dac1c2867d18e22f6c35482cb0c021b1c60f8cd698e31cc4929874b1a7a4b04617836b06f247a41bc81c11a0a33d429a942118e1343629a933c9a0b544c56f4cc58642068c1924b658e621b5c6628c2f0e1e34fc654873d0f8a1d043a28d310c1a186c31f86591a7a160c5b2836b04760e0c686887f10ee5d9424b8c71303e504c682867119ea3494318885e9a1b08ec69885830e1e4e946928d0518e218ccbb2871d0fc219c4c0f4d058d720f74bf292e4998b48dc0b68ade9847151c55045b18d9216c2103c20729052f0e2c097c689bb137468c4ac7895a4bbc96c80b108bd137656384dd0e322fea42fc70f0e3a21fc43b977b30e51d7e2c0863125ba4e9233dc75f06a119e633c866d0ce619ec42f4b558b32208443e93a493ef57bcc1b970693eb161c2c285f089bb1374689480d901a27d4338924093eb4b0c335880c89bb346c3169293184613745e1966506da1aa443f8877275220ac9178b550486190c316929318460e149748d0d265e0e5c56344dd859a5cdc3168d1b0e321d244fa8877245e0b3435e864306f23414353929318460dac1c2987d1c5a38ac9d492e90d8e2d546868cc52dbe489426e972893eb4a4c61189f530ee34124fac9f713ea52b2c48c62d0e39623e2e085bd078a5aea16dd2530ea5094616d825106c9507e30a922c8c970f5c26245b18c9616c2949c37525fe2b1a0b8d6c902ea05c4969837125260b3c35e8717283e0c040f392ef06195fd604b80369a33494c68c573b8e2a5cea33ec67d0cea19bc1b596a7870a5a96b5297f52d4e1c729b3d36926cd62362e098670b79622e35e97990c2e558a3aad4eb077101663c4875500b20472c44c753282152ce0e594b328ed4d4e0269352af2f18f4bcb52bd8c7a4af2abbc6c307ca192cabb57258c8a5c92c43c41707e5621632685acafbb1c3cbee5883857e1d82976c64730d601249765881a3361644895587f832e599a437d6bf255a1054437587d86d60e1495d55778b8e55dac3dc54717e961e6599854f16451b9632186bf10fe21f443b882b105248bc33186e5074e2822b92c5d52e49618e4159862b0ef0dac9d258758a9a2a82c39c23b2ec561c62e28ad8adab0e14b6a52ed84760dac15d93a525da0a52c37c5c510e96146c28933cb0db03fc24a58258b8a6092c35c2bb0c8e1c24315858106d60e0c11d93a510fe21dc44087cb105620c424b875d256a51e4bc69707069e0ed41dc821501be118c2eb948b029650c2b7cd6f92f3161a61b5834f266257b2c33c41730cb08bc2fa572b8d121a04b955863875a198ac30c6450c8e2cc2c2fc87f105659cac2ec5cd0b8a34aac2dc50f0d621c02c2cc41507e929de15d91ae8a5f14bc53b585787a610bac2ac3cb09795106b429440b0a751a440e5851a59a5e32c27c09d0301612e2bf97c988a612faac6c6b907ba1164ac69262ac770de40c64c2d884258ea60ac32f0d4a1b92604c6d10e052fee1cd97c88a5f612c616852f18125e645fd861b0a924c3c60a584d8da21c02c25cbfb0a5e153c604452fb09614bc616584b97f61534be08c14b093494c3a6584785760ee2297c52f183f13f425388668a5f0e6c60f86d517f61d0430d853f0a5e3052c22c4a70a021392c21c6cb0e814d4e1079352aa431e543dd9520b083023405f583f8d5a1c9ac1ec41b008a01440789348b077072c3b151bb875646ea08cc149020e046216ec63d048e0dd441c80bb07ba07a416e845eb0731af4180541f86e61af4a0f583790561f82a56c379283660bc35d83d7295960d60828766b06710a441857d98b0a5f62bd2c70d2f49551e1c3954682f718840bd4c6b8c5a31aab67c2d72d9d54162119504a70f1ac49c357e18e8a5f82683c1d11a0d5466026951885f71a8c17d531f8d124c7ac18c1c1300560be31c8379283607bc13d86bb07ae02bc16957e1b05e1c9cbf086810c361ce2c17c60d0c261ce43478526b05b107c249582b8c764ceabc8c6d32f2101f6042807cb05317342e38bcaacef11ccb3b55718c561754abc9571304d01f603e8494b04f191423d8660b04b1904330582395b61734570582182de06aaa37c10528dd607e11d834aa35f18bc8d7581d87820f7aacbc6b92b2d606e23d8664b03312043178664b02f190c330576d87ba10baa06c6b925ca0f742e1940d09794e669cc92f8ab53050cad444458cc2)) (q (ReplayFast.packedGroup 6 0x161c11a841d0be136d62e58d1c9abf36fc6e083b31b71348e36096789a271884307827696db1a5c31086990c1e162c2c48277015e061ca3d4a2b844a4b82512c45307bd287e34b86850989287671e85691c750fd62c3858909b20fd250ac0fb1c6d284e2b183b8942318cc29b872093fb4e7c9d2472f8a6233fa2e5c5cb0a664dc22e5cce90a6e317a296c58b0b12289227cc6410c8a329a0ecc4f90a5a07622e4c0ed011114b62878d3489f314b42e48a2a84a70b2c1b682e883b30764397874e83b3094c2c285870b9617ac9f586fb084207647298e4d0aca395a0ecc2530b0e16142e585eb29424fac20e8de9082e0fec19c86df0df6170c29686210c1e34244fe8d11178e18ac3208e531bea39040ec872f1a3a0dbca788e2b10fe20ac33182b9057e09dc27c81891bc113e60a683ab09f238d4267830b1b69172e29685850b0e172c68495951a21172e129852d1cb6172c9e5852d0b0e161450e8d230b9e172c19c8a15142252846fa821b1426144c19d4a138b0a284c06b8f052446378472681b7090248ec05a8d5e943b172ca508df50672187c2c2860f0b0e16242e28591143e287471c841b07be0cec91197a284a71a3434c85850b0e1a1412985eb1e722db470c8df30e02344c2118321064a38a4ace8e37833a071a711cdf51c460b946ce4e298b0e16142f5868d0d0a1c04283861f0d2e3cfc0ce85272235389e11492e09c3316142c38e15810201fc2f74df38b0e161412985eb1a731bd469ac6970d0a13025ecc5870b12621a5b6c5870b0a094c34b8685278a4c82515d7d90b97161c2e54a2594624c8a2e5c5cb0baa21e62e28d388b9716142c388791a590e7e32f8e1484a71a34342872f04a6172c37f42538e5e1d2c1cf86990d0a0bfc2c285871cb637d47118d9d05ca094a1cfc68d0d321a4c2c285870b161a1451581f10606021c19083250e5e2f64086813502664f5c512874b248a0e7c72d8e231c0a390413f8b6c944b1a343428a250dfd2f660218e1925a602bc0218e1925a6162c2c28a2b0e5e1a3434c8303064a0c840f88083010e56ec2c385892b9e2f649e881a7027234d43a58df304fe0fcc72d8e231c0a39045b6c253065e16ac5b64df38c2e187c34c860f24f20e7a69ac68d0d0a331637f87030a0e1d3a5ecc6990d1a0c841ab809d198a2f641cf4a2b8d321a141bc82fc944b1a3434285cb9be61c0a2e4c72f0e9514b6513852d186628ac30b861f0d32183c93c452d8b0a161c34686990d0a14b42e48a250bd63ce4689870106420c9421185ef2b3a01fc0ce985b038d17262c28d290b921aac29693070d1a1a5c342872f1a821d2c2e586310e3a1c0c43f85c3107a61542c945cb9be61d2a2e4c52d0d1a1a145ee85c90b96289469a870306fa37ce287874e9a6b0df43a54a258b0a34a42c38d350d1a1a1492745cb97ba14b42c285c31a521a64342872f244e35022e4c6850a5a1a6417e452da60e161469485871a6a14b42e48e2917b91726983872f1a820b7c29695cf1ef228ac51386210b16162441c80af18e600dc713853519f205cc991452da6164d2c19c94a1067a1cbc2c28d290b0e34d46f985c90b962f741328231260e28ac513861f0d2e35045128185107e14b467c93831bba37c42c88e369bbb1a5c3428a2988361302512c5851a5218c416586ab144a28ac5148a270c3e162c2c4818b02ba28c467c93831ab61c8c6cb8ddd01c221dc0a284970eca0d443b8823f01514e0e5158a270a6614d468b8c7324c6503a6f9cbdd04ca08c41958a2b144e1a5c342938301120fec6f993c5883a108c25e4df38b0a34a43978d41144a28a46ae8df303b24fcc6ef93c51b314fce30f8697030a39542968cf90a662b8c0e08d16a78b0514070876526321dc43c580a927530044b59538385720b14b568b68a697161469485871a6a18042e3872f26954c2e2c28d290b0e34d498593a90bd618042e39382a7534c2ca508a2b144e1a5c31086990c1e162c2c48277030e02bc01b811702662b8a9c1c61f0d2e188430793831ef21cbc13b8d410176061c72a852d18e614d467c538386720df49a5c74b2fb14c2e98385851a52161c69a930b1c530ce430085c70bd638a2983c36b260d4c2e310860f1ef209d2983c72f1a814a4e08695d2a49f1bfc30085c71cb516be36086a30b8e4fcc2d74d138d1a16142c386850bd608a438084230bdd2f6630b862103fa0ac24abc58512ad253621089f484a72f845e885c717b106a64a682530351255e25386b928e9254e20f934a929f447c2b19218929b094c0bd8391894e344a129c077008a4f141c69307044e5b2caf1833e83534f141c69307044e1b7416a9365026e5b2c0b695ab2b5a0e441b296a904a603440d449458a021bf24a1c36b0e4124feb99924e927b18cc35085cd2af64cf249dc93d12764c2c49f89452556250a4a2d293128a24ec985893f0e8a153c4ab49438a92250a49dc93b127a22ac985893f0a925c7c4a1493b92764ea44ab493b92a6253449d9293128a01b403984ed1a7e14bc49e849508ea55cc3a3894f0d424fd49c1557380ae0144a49cf7708d6482a9d4d293128a24f42a7938389fa24fa985c05700a6129c36e84eaa5274a4c4a1930b12ae151c49e530b927a4b742a1893ea5bb1b542578d3ca52714fc49e52418daa129c69e52378b8a14ba69fc6550da6) (q (ReplayFast.packedGroup 6 0xd8e2c489f5252a0d8a2c4c6970d0a5ca21b1cd6106c6014cb0c8d6286c716240e380450d1a1a5c34c86930d0a28ac1b181892b8a4f521b1cd651ae235dc51480450d2e188434c8d6d06c6064451280b11aea4b4c08b819d1ade0d1428f846517e927d630f86970a4d16262c28589010238c22f8c10b2b510476425806b143e1a5c3428d671a26076c08e8e370981076e37b85f0823b287c425806b1ace344c20e811d1a7227d208ecdd11b06051c2c48585083a0f7c02880450c3e183c2c58229045e37346e58f5f08ba025401b8103023a076c3c64d139a26106407986970d0a49142604d139bbe37642068d831b9e35340728d131b46051c0a48dd1307a376a6d1cde11b964b846e6804d1bbe086c01e80450ec21e1c6d194bd1b71368e9708dcd00a2162c2c4809d252600dc6d181032a31344e6e78de11a25373e6c185850b12373c0a48e291bb5373e02885890b16011404a80370206360c6ec8ddf1bc2372c10d8dd701d6373c9708dcd039652e46c18dcb05ce09946e94dd79bbe37846e5821b1bb210346eb80510b12162c0228095006e040c3b38d829baf1a5c342804f0096375c6d1841107ea13026f0cddf1bc2574a2e4c051008a187c2c2860f0b12106c0ad83df0b9211726f0c051008a1a5c20c80f31bc208b47bc808902b650a26f0cdd10442161c94c8dd70806013c2c2858908320f7c21c8a251a9a360c17e81471c56373a425c06b1096378271bca250832594c6a68dcf01c616142c483df087225346c18dd1028e02b43b8878902420b7cad08f5e9c6338c41ef439f873e396a718c61f0c1e03f4ac3484b9096287a713d29909d53756718841b2ca6289431085850c1e161cacf85ee9af7161cad395c290971a5c34284c11baa011430f86970d32183c2c58589145211746bd8051294602540cd819728f501ae50f806b1c4e212a71ac62b2e45389e50f8e270b0e4a64ab94e318b0a1624714c41b2d39389e50f86970d0a37542604ddd827a51ba515ca2b038d375620c80fd0ade12626abc5472f55212e2c3929908d6375a035c06b143e16142c4884b083228941ef8439252a52a46ac4a2b82d23ce2425d5d3143d1b8605d8a2881871dcc054406b943e58c46ea8e270186391c20183e10c2e02f431085871b2a01ac71886e1109638d46ff82b7051e2ca2425c30f2c3236b2370ce311c3a1b841d38e0c8dc338746ca8e47008a1a3434c85850b0e1a1417e8ded05fe0b945ce8b9b122a38a42e3822517421c0c20d935880d7365434c85870b161a14035884b1c6a1b8470e82fd1bda0bfc1728b9c8dc3161c4cc80451bba20fa035ce47009202f470695b9043e01ac6a5830b1b5901ae723821f0076187c2c2860f0b1238740a3806b1002393451586e1083605641ef845d1a9603d471b8dac8dc33874723868d0b0a161c3428e430e061b846518f05193928ae2ab85712d2e390a061c5850b1210641ef8439295228940248d5d080628ac6a980dd043e030c6ab8151032a03f434b8685299213026abca251a92351c6a5c13d3069030e06e8419144a01146a580c31a92522c3be87892e6d030e6a58091043e037420180fd009202f4029935502a24f440818d470ece051c6aa9275045a35446a782890396030c0fb87818f7e1e02515ca251aba106402296791a960244515806101821df43c497371a92014c41f8d55028e351a515ca251ab6161cbaa827f145635442d5828f1aae5dec0ce8a9caef7352c0488d492eaf147c26894aaacf31a3430b861f0d2e59e4293819503321d040e081d8aeab289405e80451a960244063877d0f125cdc6a4805327a2040c08d8d46adf3054471b56798d2e1a14b3c856f098159e607e97549c4f107471380d901ba5be451296531aa5389e2c28589083a0f7c21c96790ee21df4b2d96f9144a594c6a98e2701895d5634b8685038e5ca60ac84c09c4f09fc1448e271aa159e62c28589083a0f7c21c94a92e5259e2b9bc81d1a8d5ca651287890b0a10742c385ef27d608bc6aa8d4f2d26351ab7cc5850b121074b4ec3df2cf3187ca0756538b0a161c9904dd58b0a161c2c48dd9083228941ef8d4d087200e404680d901561dc43b69361018609fc6ea8e271b9a0a249908dce9bab1e240248ddf0806360c40e8da31baa37440a382210ec937561878dcd051e0c2c6ea55d38c3e574ab18c61f08de287cae9d40f1451573e10d876694531a5c2c285890d0a28a41ef559d8c621a9c97552958b0e4a62512c5850b12106451241d983b21a3434b8587253213ac9b48cb5a52a32d2acac1512c614e7e029810d273d560637a85eaaae711a42358e3aa94356040b1547581c24d72681cd0309b94fd62d5852ea7e7012498c4d038b0a161c68153d78aba16e29e5d3472b794f162648126a73f162c2c480412fe94b86112829d25c14e0e3c3881ca6e7087cb0b5371854257f29a5c0e32b794c8e3c3960ca61710fc0565223820e488a4a6c2350df62532983c19b038d4b361509256a4f3013410a8760a49f004c05452458ada126217ec6990d0a097c17e95baa447051408e4f3982d64b4a782c5c70b8a1802729c663259a6242720c1211c73013c201941c9c6b38a471d4e2b81c648ea714ce470b5637fa702ce5b1c0a16ac7204e19888248ea6fad37309f537ce19796ac9bd30da461b4dc186de0dac5c145f18b0a) (ReplayFast.packedGroup 6 0x11405b92751b4635b46a5848b1b7e1a169cf8da686030e7c1808d3502b6183c02382fd03b6287c514861f08ba01ac0ec81450872106c02285870b1202dc93a8d031bee122c27e923f1c1116260ec8a1f1a6a106c0358e551c7e0fd46b1448b8076103432f848b10221e24b05439f860234d40ad860f008e0bf450f8a290c3e117420d80450b0e3834723821f016e49d46ff804d06c6100c71d923f09fa340a1b1c06b143e076c3078a290c3e11740ec81451ada352c6e2939f1b590c0669a86f91c9a161c50f8d350a0248fc30786f90a1e056c02382fd1452187c22e841b008a0e7c68580b724ea381217eca1f1baa34d208ec06b008e04720edc04700d603a40738e0c83b3287c2c39299143e34d4514806b1b2207640238d890c1e187c22e841b008a0ecc6c58d9d02b6076c05b92752b5d076603580471a6a36240ec8d99129a0ecc6c541d9943e34d45128d4700d6011c6c480e7145210e420d804505fa362c0ad8d4d03b2361c0798d612cb60a243b6936130810bf60238d89076601aa0ecc403008e287c6c4821f144a351c035804f01ce28a421c81b5008a07646b080512476062c09f92931afd076650f8d350836056c02292751b0e16ac6a380471b1228a421c86170c42161c05e965b05120ac43b888f70f7602240fb822d03963612023ca1f1a6a28a420d80450c3e183c0ec845d01fe594c17e8d990fe236440238221042a362cb158d86808f01ac17e8a1f1a6a011c6c5814b03b2351c07080390836183c514861f08ba594c6cc80ff0872585c3b883a92cb658fc6c78d6126e23602023c06b03b2287c69a82fd1a8e038401c841b0c1e28a430f845d2ca6366407f8439008a60f49a48d6100a6011c02b965b1afe36443b8813f29f90bf61808a1f1a6a106c0ec965300d61a642c386850b12038406d8d5d1a8a4a64970983d1ab2354417e82ff1aaa16ac6a782e5177e143c1b145898b121dc43c4806b028a048416f95bb0c1e287c69a8a290c3e076422e80ff083612642b685110a1e4c5c7114589943e07642c38d651a92162494c8d588b1335946a48a1d00d605144258a1f1a6a106c5149653087201143c180ab0116002400887672a06162402983f525a604346e145898b0e4a642c44d659096287c69a841b14520764b29843900d601146ae87832cb637246bc80512526358ea818db29a93013c03581450076183c50f8d351452187c0ec845d01fe10e420d8045080628746a587610ece1e1c008812101560b7c6a495bb00a6353c9a496931aa928763078a1f1a6a28a430f81d908ba03fc20d80450442085450e8d552c56354250eca1f145210e4a22806a9097287c51481d9087201ac6ad9445143e34d420d81d92ca639543f88e3d080601ac6ad80e11b2e051401d8771268e1e24b0b9279103a08846d88d831c3d1fc694a8a1e8f5b1574035478381c25834349d4692c7d0c062ab860f143e34d4514861f03b2117407f841b093107660ec806b0ac601ac50f8a2503b2157472241d98602061c07b8261143e289469a841b00d6011434b869903b203a44258d951bda3714028809525c260f4b0692d31bfe38743c6811705ca0554044823329be391a0ecc301030e287c5128a29087201ac3498d951b0207646b087ad0f064d843f887a50376019c244929508ce36423d6ca1f0b0e580494c8d9083b3098450f8d350d2636145128d950602061c0ec841b00d6011434b869900a20254970983d25a6361c6c58117009a083c0a583f51b220ffcb8b4693943e01ac022869300a2025496981032bb11a4e180818701ee098450f8a251a6a106c03580450d264d246dc87ad124e36841308a1f1a6a03dc022841b26920c040c38dbb144a371434c868505fe161c0aa83f5011208cc1128dbd1b86372423395cc924f041caec47ad80d6051450f8d35083635ac6b28d751ad2358c10c83f51ae2013c1ff8d6c8d2701ac0a2805300ae2874b138a1f145210e40358dab1ac60ffc349430181ee098450f8a251a6a106c03580450d321a1418087ad1b1a60f49a4884b00a6015c4938a1d1b7236ac6b18da51b52119c17389149b73589c0354a1d80d6212cb138dac924f015c02a804700a601ac42581450d0a1a641808587143a36e46f68e251b5a0b9ca37892707ca24526dcc06b0ad20ffc6f88db11c02083c6a54d8d80d636342b18db89b9b0ffc98c4db980d6287c5128db89b97100c98c4d8d943e1eb4035814504c237940908789144a36346dcce1d075e38926c6d52700d51eb650f8d3501ee106c03580451b1a1eb4029934927251eb60358d8d1afe4e4c035813f143e34d45128d951b2e15a407b8a290872106c022983d2692015c6c883ff0f59368e70182611bc5360e1878de304be37e41d2830b1bf535ee07893709aef59843b04d6fa75202aa6b6c1070ecd359e00981f49a9b185c31085870b16089c1059275061203fca034d39899e13ca689c40b09124d3c2794bd381ce03846a94a2b899e137a4fac1b50aed1f5e3eb8332909703a4ae847ad9ac236446ca869388ce1eb20ecc03b007a361208ece0d07663872035ca1f109604740358d3501de05642b881d9038d16266d984031b5514b604a809d0321076602880450ae214b43468617033e066c3a081d886c7161cae18d7b1e0a17545e9406b823a212c0358a1f0d2e1a141b185710981))))) (q (q (q (ReplayFast.packedGroup 6 0x7403a8bd301a224ac47082bb00f20b1c2618939004201ec3f88f4b282211ac1f991a08fe3212c49a84c3127201040228747125e24343f88458921b244c4958bd311c20aec03a8079058e212c49a862d0082011403d890d092a11d48ca8ebd088261424b0c3832d69212e5e9807500f20b1c42549518dae0e6cbcc83210c365b1a1b1c363236a0b9c7f442fd85fa3d8c2328f6089872f4c03a8079058e212c26148b185c63efa261c95117a601d4021807909860b1c4d7912a8987130c51182bb116125462618a2311620aec4d784c3144622c45e980750086011403c8951058e0e1c7ed9395126a0b9c17283b512fe1fac506882b0c5662046a34951935e27042618a2f00ee01e4b87896112a20dc449a833f065e45fa4e0cbd300ea01e416349bd887e46524d7c7310e9e4e9c3a5496f859652724b0c6bf06ce22c4261949d05960de449a48b197a6130c929890290970dfcb87436385c20d8a33ec36b09bf0e2433e44c3898626f438c873100ee01d403c807b09be10e424d88b10e92287c35c85f51a8a258442584dc92c314dc24092189163011426186b12bc6131425489ae89bf130c02284df12d222c4af1854512c122c626184df12d2011425f84ed137a287c4bc86b90d7e25bcab8895a909717544f748118eb6624226fc045098601d4020807b1a05130e26f84c3143a20423d6c5a512dd137e35c86b1137a011425f87ad09da137c34f989106ce2f4c03a8079058e5c3a26fc4df1162270226fc87d105226f4398807700ea01e403d86bf2af2212a0a7c14f09bd26f66a7892b0d522f4c47d8a051aa227cc9ab8877092e35344a58d530a8a26f26a9c1a9119535466a887ad137935462a7899a9a9f1af46a884c31a9d35464f985471335353e4de854b143a2772502c6e1008601144ba892b248e18f450286311aa2353c35f86c70c02578c4de4d5197a60e1c47d4d4f8d522f4c47d86512d6a4aec4a58367048e4a7a33ec23b0cf924be35086a9125d1b861bc86e09a9b0e249ee4d4b86ea5c3a6a4c46f302d351e3218662939f466c21e8ec492ff010c022897e9373012c6a549b38d4e4d5a4d7c9b9136615044d749b98a8a152c4e744c3808a129c27e84c29163153c4cf484b916226e2408c7311022212a6a2c041008a3bbc901843d243534d6240957a9a07126422c4bd380ee01d403c807b0d09287e03b804500f6287c9c64a298d6a131250fc4a7143d289625384c4943f146c25f4a1d808a4e2a4ffc62d0e4127ee85b82e721c527a634d84c493931a0434784c49353086c4c2c409293d25fe357941891ef18f413b48c1865e474245bc08d01b2545cc2047f18ada12fa342c7f10d0a02244c289a9026e22dcc0288c0916f1a1404480210fe20e5c4d4813712fe22dc95683f30b0e53b447b87bd2c3926a64c287f10d0a0224b8688112a26212a4c2c7f10d0a0224b8689851022544c4f449858d0a0224b8689a90fe2307c4fd853f2f8227a2460c8c1139e151c4c246e9a7da1ba24bfc6dd06460c7c34d8209129b0fcc27548f7a9da082437d831e918315042a6898c916f1b7409b84e509621a6cba148b1a69a153c4c9484b935e153c4c248119022152c2a489a8902327242a6897e8fe31a14044970d11b622c42a3854f11821eb445b47bd8dba1af4166973a8f5b011427e84be8f070e1497446e18d7a0b34bdb4685ae1a1a144d680572e1a1a1402a805100a6236c1cb81b1256e272c2a181c113fd1a6602a80530d361a3c194469780aa0144313861b056d1a1602880530d0a1a341cb81b12b0a1a5c4c0854b02de262234bc68d0a8e153c0e089b48d1b22e42a788b48d0b015c02a80530dba13ac34d84af06520e5c310c8b50a9a22fa307c0f32519172607984948b1308a420b85b50bdd122e208981c87eb54dca5894cc873f037cb2a436385ca3fca180c5d50dc90bf6235846923f1076e26685f083b31a5c262411d877e0f9a035c7bd0249011e50f806b008e04745e98a2503b5047608e855700d607640a2803b008e287c69a8a29083606d4022861f0c1e0e7c22e83010f260d8c17e8e551c1e395c0ad8d4d0df2146c70084c924f2213c2018db107ea38f21cfc6e1143d0d8e3d6811c8603287c0ec806b0f0e583408e8a2908720acc40e8301144a0d8c9cf8dad0ad236c21b1c11d00d637142b48dc686030474035855d1ab5047603581d9028a00ec0238a1f145210e408e8a2517a60c043f883630f4e1ea41598d5326e635621b1c06b03b2051450f811d144a011c5e981ba860301ac69a8047036a16142c3830106c6560479f4363860201ac0239436860301ac50f8d35023a28940238bd308361a3434b815b129a38442c483e10756396c719856d0df20c2c275851a85674d1c3c38d6e823b011c50f8a290c3e183c22e81db05fa0acc08e8e471c22172410e8e20823b0acc023811d0602088410f8e06823b0acc206811c8603076c0ec806b0602002caec430183b2287c0ed806b0566183c514861f08ba05140238439036a0d8c6b68d4b09161a146af42b38c1e0bf40ed8a1f1452187c22e839f05660c042e4c589009e0ffc34c42b3808e34d450f86170c42161c2c5820d1c061724159820a8d3301ac0ec81451ada352c6e4939f1b650c061cf830107fe013c69a815b0c1e011c17e81db143e28a430f845d00d607640a284390836) (ReplayFast.packedGroup 6 0x465a4dec441137935be7608ebd08763aea6b5c7132f7505c600e81708417196432a820a9ad3007420f9338824b05040924d138286133c2338d1280b300ec02c4d6587064bb26b1c63330a127ce02789f293bb102c4ee496982ae25a2159c0e10565007e165801e9ac303849eb475f8e121d7a6afc03d26a5357631597249ab7155c9b34d598d4655da5e9c62b17a5245e0278916873f01241cf42538d52094a6abc7311aad346e30d988e8b17162c68d420f841e52ca230c13d08c1355608395ca823b0ff408e4d53841e595a6a8c0db2ba9353e32198609a9b0364c2044b385b212ca6a5c6bd2f25351635e954c9a071af4ab142fb8d7a0bea678c02d25a930b630d97e897a7190498e4b6f8d7a489a563c7092ec928d635496aa945f1c34bb14a2786f25622511c6a32d89187e0a19494814b187c05241dd807e077250fc0551bcd28763179744941b0074211823326b12816b0385632ea5011621e96950ee202ac0048015008927ce0748dcc93df04f408284d1120a56c24eec55f018d273e3ad87dd059655042ff834a93830e6432c944882eb0074b6483710d7a05d492a81e725dd26be31c86b907ba491c0f484c5134b00741ee8ac6933f1b1cb53499b8dae04dcc224251803a1ac40bd92f502da515412892ee93271a9c2c9498d894e140444f48df80ae014c367850109cd230e46188de92ff04f4a7d48c3916a151c46146e7829a052c373497b803a02dc04481c3309525e618a869c87eb072c1fa42ff8d7a0bfa4bac09101b61e143c393610f361e9ca4581630a7e06ea4b4d5ad038d256e0a685670375255607792689297252c77184011db9252e1ff840b1dbd251600e929b260924e622f845d0832473248dc2cd123524d66ab97ab0a7e2afa497c01d185924ae268935c92371b74a29491788060c22489c0391aed243606d8926920b1dfc3fe80c1002a0f9a481c3bf2c4923fe2b7950691f7129c367938091eb1b7427048f1810201fc2f948e7863e513c19148e38d7e1b1467848d58a9e2a9a465cff91f863bec7fe85ab1539227e35884c090970384b1f4817880a10348fd47f182aa135428d47ad807600e4738471ba4a61d3a370d25316dd1ade36786b1128918562619101074e43c2261c3b3237502ce31e8249016609da184c03d28d50a3635e86b6850b0654b3342838286049a140c48108ea2fda0e7c27304f2073c0f8427b803a02249a482330dfd05fe00e80ff24be4d2437f40c7829213342798817109d01e61e2964480ef0a3ca9c8013018d01d600e805326f1011601f843d080a4fe2021c60d0c3a09ea020c87f0e410086a7583b4803b1b84425801d008201dc2e1801d0086011401087ad003a00844ad897517a6238c31687f129e221fc415978d08f625a415d807700ea01e416384c3008601142ea98810e8e25e203bc01d00ee00844ba407780ee00743f8884b00f601064bd802197a601d403c82c70082010c010407bb0be53c203bcbd300ea01e4163801d0082010c47180218c7a185413b401f8d520db4bf9401d803e2f4c00e88e71336191c42589a50c66130c3f88043008a53c415d887f1056199433184810b8626343a3899f2db616944c9401f97a601d4020804500f2007c01082c7139d008600e899b17a60aec473401f803a266c5e988e7057601d45e98079058e01d403d8439092a469a00ec4c3003a1f145e980770736227a00ecbd300ee23ec23a86450fe201d403d8439092a0074068801f0042011403c820b07e623d417e817f08d62f4c03b88fb08ea191442589030c661fc4354807500f610e424a801d01a2010c79a8efd050a3cf417387230b5655ea0bfc84b17a6240c31986a90082010c76e9005227e11041738723127a21fc47f882b12fe19842c888f080ef05fc03b838108d201d403d8439092a130c00e8bd301a2010401080450f8a0fcc17e843d08ca399a03bc0771096288c31987f12d6a252c03a8bd300f20b1c6a5417f909601dc51186330fe21aa4384865300ea01ec21c8495098600745e980d100f205fc6b98285267a21fc43b97652fba0b1c4a58f45071e0a0c7ae417f80ee212c51186330fe21aa4384807500f610e424a88cb05020e04145828d06125f5443b95411a1a252c0bf89dc86132f4c03a8079058e382a140c84b144618cc26187f12d6a5b8c4a5407780ea01ec21c8495098600745e980d11096010c23a828100ee37ac6f78f3511aa0c241cd9138861318bc145828d235e5f54428407780ee2f4c03a8079058e0aec7e940778fe22f4c03a807905ca01dc16382bb22f101de184884b17a601dc03a8079058e0cfc15d897f234e283437b859123490c265e98075008a01e416382bb23290a0623a862f00ea01ec21c84950fe2010c02287090d520a0438e871b0612110489d82e71ffd0c2602080431d060b9c7574285808201147b184411cd10a0623a862f0ca6109c03a807b08721254261801d17a603443f8801f00f221fc43b87db1056199433085c3050a11b46b983e12faa5e44140820b1e790a1623a862f00860a2c14282892faa37f47178d931bd60c241728e1a91c31aa4bf544c38986289c5e987f100ea01e416384c317a624144258a3529e221dc24b95ef1a9625523f8c92b17a6238415d807500f20b1c425804500f6244c3f8891b093211ec8d387532bc6150c48b47f19226)) (q (ReplayFast.packedGroup 6 0x1b74c2244498892150429f855726d22a9492981a918060e0c4d589a7196614cc1b58291195919e6094866fa4a258ba258c3b9271e215a231d25319c1112629f8541194e14fc2a0855726d22a944d68b31072e04dc91282090cae47141f78da101965f5a21bd66d0bd90f9e02687591aa50b3e1b882cf0d750f566a8878103e90a4633c823b0e1218b432382bb0e4221fc43b88810f9620ac41884970eba59bc148978d2e0e0d3c1dc83b501be118c10a974a84831c34c19417d81765c4ca07417582ea442c2b2910882eb159c2b5920680bf1aa41ea400589621124002817c808318cc21b400583de00140208a03113236941b5836f129205c44944041808225cc003c50f07ba12fa002c1ef008218b428786b1000a20dc43b8dbb29e2001c02f888d12160f7431b924703d2269425e405f86f250a434d86ba800f22544b689212852001c1b58175128d001e01c803b06f202ec73d400583de00fc01d8007000a1d1c9c3805d27d610748014005902600142a58a0f30de269a002c005141e36941b787a2800b48bc02392e9000a0e142e28947072226da003c041000e4e1c972897d0a961f3c60f895e800f204c02085c3000a001c02e87470bce17a42e186b10a1e00fc01c805f10ea223c4ac83dd067602dc76d405f8e26011c02f895f094e0c34bd0405f807200fc1ee93bd1db622444bd405d8d62143c3a386cb0e01001e4be93bd138e21d44d34005902648bc003800500be0174362854d0a965ecc436884d07ce1f040fa40418e1218cc214843710060104320966b0c6610dc401922f0a6a202443f89432fd619ac21488230cde149412094f11016216c3b488070f450906002800300025ecc0b082410f41201e3a393872722170cb83866108ea23923d1c9c7300e24da3b4c4290a6a18cc21b88031046202443f97eb0cde14944a194f1100e20846dd880b10b6001400180010a9605843d187692e0e170c9c3889d141e369c49b40418c6610dc40388211b7601041b788991406369c494464981f21252177c419092905f622484b105de12a4a8888c90a1e552c0be836706d60dbc44d417d8a1e1ac4a05954b008e00f401d8da519520b2432486a902fa53c2324c2d7124222341eb8a311b4210d429542ef8d62143c0f78047112650a448c86a905de1d1c4f389db0d8a1924316987d28aa2502177c91906de1aa4358850f007a00ec4ed94f110fa1f4c177832b3099224e28781ef112624644ed836f0d5200f401d86410c5a53c443f887d10ee20ac3e9922f05de0cacaa296710b861d1c33189e7074e4ba2449c8930a1e234c4ea86311b76208443e93a506d605c44a048d3897e1a6c19c86b30b3a0bfa44dc88d1b1a2422391d2d10e45225e1c19564889311244f19513119d1126258844912ee18f405d889b03de00e401d8897140e17ac7828e88912f1ae41ee8da9010a5bb2224c89b007200fc3198535085211244038809104221fc6dd8a071b4e24b4354836f0e4501063198535008210da258d253145a143c51689a303de225c46989c509621b4447986af0dfa1d1c2a78a3291e7282c2e28a2091a7288425881ef1346171450586af27121d1c4694897934607bc01e803f144223cc505862b0b2e20dc4098875138a225c469c8d3146523ce4d184b10d5e4e143a38a330a9e2714469c54d13ca5b0446944b191a623cc50585c3134607bc4928837102621d44e286cf026e12c420b969a924b170c01e803f0b2e18ac51048f39346179c36888971466234c258854f138912c609b84b0912f1d1c2ac88d28f9f4b944564437807200fc214853508910f5601e803b06da5ed20f7c1ef24a6286a0f7c89707aa14bc0f7836f02e224920f7c1ef12e2369450083d50a5e225c16e41ef912e285c1ea852f1b4a28040f789250d522654319871d10fe202421b853513ad07be1238039007a0dc437781ef2ab23ab411992b087ab265450b88f30ca60dac11d83831b4a28043e7892507aa19b4338834b0fc24924563897087ab0dac6d28a01142e23cc3e78925070608ec4ca8653112e36f4bb98d9910fe2b1c1ea4d999b4a280444b8d989b7b0dac6d28a010f9e249444b87e31102366638e863307ab0f544b847cf86d600f401d86a92bde0b2c3e74a17807a00ec6de852f06d6366449286a9059605f450b4d999b7a14bc1b58da51402090c6cc4da58c624e949bd8dba9b33225c6d249d79b32275a6dec37527c5285e1b786a93122285a21bc039007e10da020c809008136ee01e803f0d4e16626dcc0110006037ca1880c09b670dbc1b58b708213042408d4db181c608446d6d36d2695254eae082e70f6a1e2c230401d803a254a5b6c01d16d936ae00e96a895bf007456f493f803a24fa6d4c01d2b190b7600e82dc9b4f0074a564da5803a60ba6d1c01d2fd9368600e97329b3b0074b684d99803a5d6a6cbc01d2f3505ee00e817a9b2b0074b7d4d93803a498a25bc01d096d364600e935487ab00741ea42d3803a0b4a6c7c01d2691363600e922a946300745184d8b803a497a6c4c01d27dd361e00e94d29b0b0074a0a4d83803a51fa6c0c01d27a535fe00e931e8677007419d4d79803a4dd26bbc01d26b120fe00e883e9aeb007496c4d73803a4bba442c01d110935c600e92749adf00749374037803a00da044c01d011128ae0a18a2a937b35bc4de91a3087a) (q (ReplayFast.packedGroup 6 0x50a26d2d5bd020e1dc43c4811e9b333ebc4dc903a9aff18e435785a092db2f543b8496192da2582417c82f0a3535be20a84d902aa146a6abc557123135462ab8d511aae156c72c4d578aae39446a8c7110e261d3a69bcc1d0a7e300a686c4672c0254cc08e4d0b809a012478f4ce1809e01348644cc7998e338410f821122b933866639151042a45f2663c213044208748aa4cc1a2be08448bf4cb5842a08848634ca3a19a084c8774ca1833a55fa13ec405011a09f25f6c15515bd2f56110976e96bf0b941308f3496a71804240847b18891ba6350836f065e1ba4af6406b851201aa5a8c6ff064a38540e685a692f313544bc49ef88d627ba560c13f027a3e7a558c3ff08ca27ba555d853015128c68c59153145b0a3c45b4a21828e1d9a50dd08320da3e3483f8e95204642340a384412bd520962358824887b286c21e8eed08763b6a21ec43d087e480250dd1ff1dce110490c472788d211947b7463b8e861ab431d8726942f08cc6b74a0f8e1e08ec32396e12f190e2e11d838a94170f4c01b4a078832126a501c0db1eb1161e35e85870db65582413c5790aea055c07e892e803b014400e482581b227ba0f0c4610f161dcc3da81e303c2018c92747f38a72209c41287f30f360f3400a81628be3102c2f84a018d121a6c25e49e5844200ec0a3961693c700eca6547b7829a1eda4ebc0f300a2056c49749d581fe108424a49cf821a5b724e3c0e9087e35843d287a70f224d1ca5b95a2938b133c08284f6933f0b2c1b486a9133d12c61c18369096126de79490cb0512436a4d5c14702963dfa4d3cc110a7a30724d1c0f10111265e4cb8e8301c63f4a4cbc0e501d639da4cac9951d0603a4738499581ca03847d5497dab0a06cc0d680ef011125ee2e28c6292ef01541148088924b155c49249738c8e19143208b2892e3578c24588fa92db25b42a08545174d25b65d8854b175125865e38bbb0a7a2eba4a4cb5308ea2c924a3d7490b5925061408bed18410a061408beb08f62f9249bd0a7215a197c8594929a51e151c2a28a948c43188488d4919a6d22462492cd570a822a5a48cccb51ab633a2484c6bf182923ce1728fec91cb112444348d3886610d401b48c99afe60e244ec6592b05226e1c79332913305bc295434b85960da41a548958d965e2217fc2cd06720bfa449c62f090219a21c5c64725bd093632b824d07160824a319325013a0ada448c22f046a0bfa128c38d04a1223e1bc928290eb21d44468d7302d602bc0c8488db01a130243acdab2f060222436c1c10325216e28084fd09b9016636e86db247d003e118822d04e50036007800d0016002402c94c49027050c2008d3890170394b1f444986da273a21bc639014101ae10895210efa02fc008801300d50f56209967c86f72d7c297885717a907be22483d503de10dc40588130a920dec56d8c1f19a50deeb8694ef0e8a0e6c1c78a4915ae14bcb58837b14c1204e40581ef08920f5465294ef07362a72405c44907aa325422483d51a1610dcb868b510a92330456181a9094e14bcc4596b1177d10de0f7844907aa10dc68784dd0e861564561443783de11241ea86d7086e1d1c2ac87390c1a60fc56d443783de11241ea8d3729de0e6c56c41ef902611241ea885b03de152436f97990c3a1c64b868bfb101610dc60f8cce9017307c59b44378c5a1a843b4886c83df216cbcc861d073611241ea81ef194210dc4cb880b10db4bcc297480b8c5a0e0c405485b8ab211241ea970d10b6152464a87471945216e1cd885b19822d4468584dd035204dc31695430a5e25845df485b8e8e307c668481388920f54b868ac314922b5c316881315b21d1ca1d8a9d07020e3c2a4852f15565ad4283944d14c1204e22483d5153a15245558ad70d4218b4b868a49102618743b4852f2d060d9cc48887f12ae20acb6d8acc8ed30e0c3b448138dae1d04ac183810ed214ba405c36b30d2147c1484807865e294a3e7c4291a1a14d495047c1981e337459e96b117591d7e9298cc687ab1954ac197992822161cb86871307aa1d7c3a28747149e2a8c53e8ae515c21524b588ab11236299a3afd4110caa5e641ea95830b0e5c343898a73148a2a6456485490e862aa456284dd2d62246c52e43d58f8a0e04a0886552b065e64b8686d707aa1d7c2a48a3f14da2a7c11d836b0c8e0aec31694350fc221fcc0f87a38ce262423afcaa914822a54537874706d62abc55686a10c5a217a1ead70d0caa5e64ac187c50702161c36b87131236129c3d187c10d3a1a7c35c87cf09fa4bdcbc5831906160fb4b8c85f50b8601fc10680d307aa29e451d807b14a50f561b58807148e292c5268a3f147218ac322842b0596273c19794010ebe1fa41db851f047a456c1ea8f52900f0dac4038aa114ae5ac454f4807847610ac329885f0ebe18b456747cf94e6291454c8ac104760dac21586530ebd1f063d187190f8a504436b831525ee1d4a3d1c4a70f8a1b5c3589845062a49aa3b4c36b10bd112629e853f08921c4cb8687690b0e1954a0887c52f32560c1c08a95147e29b43e08aa30a6628d43d147c1ae1a28fc3898743153e2a84b5887a39236295a3c0d25315611da6224853f0a7a07bcb86871318fe2ca454e89972f3206a42ac86170a5e32843ac8ca50e86328cb58891b17391d661c1853306d60a42386c1370e03) (ReplayFast.packedGroup 6 0x38c1d8909113722aac1fd84030bae023490580691eee015c8a480ef045a02221e8c04705be3bbc80c80e32436488472e843f015a1dc43c4846107624262009c175111e131c38880130cbe05d41e8818310da50a425f84a7057e087c16f80091372103c20195d72409002684580091d291c46009821f0cbe05d444783d110da0ae426381831d0600e47c68997285212fc80584a7081e5a843b880a9011a3bf4aeb81971bfe155c4aa401382ea223c00984c78ae238a2009c88f10da05d400980eb0eee0f440c1818505be50a470d84ab095a1e2c3b984c7009604143888ee913c70af4aff471181d62aac056808b087e11fc71189b9042245ba263c0eb1c610f46aca89e3094e26343888da880271ddc0c1818502ae1af416f8e491dca485c4f180e3211e2074555878b0116004c04687730f6a131c7ba80ad228e01440778441045a02248fe83fb111a0f444dc84ad1be208448b5477783060ae44cb8e891b364054807843f015a1dc43bb881b102a278c7c78de70ae237ec38c855b0a75379e80a9429097e404c25381430816159427984cf1aa3575c80449e3808e0ec648d959482eb21b40ba82b913c624dc93680e7111e0b7c6a8865f043e4044911878b0f6a0ec417a91491bce42446ec89b89bcf0eac18591f2876321b40ba926d0762354693680e705be40646a88e0493c721b40ba926d01ce223c16f8df913c6197c10f90111dce0514090878b0f6a064c17a914903c6003470849e3a4da0b7c6f382f513c537e64368175030e379a6a8d21b0ad248824e7c9cf1aa2246a4f1c0e71dde40640a282bd001a278ca61914e9bcf379c936417582ea58ea6d7c7132a761cd4a9a417582ea21b444782b91b5e381c71982df03260bd46fc865f043e3a9c7d59037217e038c70489b89c670ae4447886d02ea36bc7038e3301ce0b7c0c9837d05ea37ec2ab8e05043e197c0738e83201a3e347dd8039009604fc6b087a70f521ec46ec87649c0f064c1be8dfb300e14347034e3381ce36bc0ba886d111e0ae416f819306fa37ec2ab98070a1a381c7128e051c5538c674c930b212938ae07390151f1e3a2421f876f815a1dbc6b04e25a01e485ca81908e9c0f588c08083349b5f223c4368daf1c0e197c0c38e2b206e38947d54e2b90da197c87b888f06160e8c87e4e07830e381c81d8faf1c4b0b7ca384e1f845a60e2703d0f906165c526d7c18702ea223c37c815b10da0b7c0738e250cbe087c70f8e2b028a38cc09087850f22381c6d7810513720fec9e2851a9b5f011c6d790831b7e105428d84d728a538ae0c38e2a85e71af402381870e6a045417984a92dd60e6cbe24e2f922e401270fc65f01ce061c436888f05be0c2c7178e331c3e35bc1d591ec9c5f197c7154e25830e05d444786f905be389416d8e0781ce381a714d2531bf5387e16f8e078aae38126fcce1f1c0e3eba0bac17506f2064a6f3cde70763197c1d891e482eb05d4b1d4dc986721d4a0bac86d05be061c04b9429097e12ac25684a71c46575c6e4865f02ea49b48088e33241505d66e4821f0cbe50a4253950f097e575c714886d111e0b7c7188e2f1bf205d42018e33206e38de15f89b89c6700ec10f80e7028a39020bac175240937266f3886d1c3e50a4253950f097e575c714888f05be3724718c30b1b870ce46e14e2990da15da6ffcded132e3a0c8058f8d1bfe40126fcce29043e039c1d891e11bf241da717cfab1c570ec47f74e29a06e44249439111020a133caf34dc99b92389401d8e1b028a1e2c15e83b123c627cc8ee4e2587623fca711c0551be138861bc98389c3f039c07591149c3b3a6c7018ee09c3704842308149212538462eb89e29c1f012478a4e0d9d52038c7034e0b81ba038c731486d86f221b2704c5d700d1381e860903b1d52085ca6189b89c0b051494b81209c07100c4dc4e01abae0fc41e3c3c7098937fe01c8a2a9bfb5e240684a2b809628aa6fdc6f90ea537e620789b89bef02345554df185a600dc0e698389bdb103c20190069b9349dc88c910d08023662464d6cd015e35ca436c88f1b92055c07e8de5032221b46f5841f1ae2126c934819902d605a46f684a71be201c411688c89be32b7c95b4defa03220bc84c4ded8e52586a6f5c0fd2fce12fa436c88f1b9237940c880fd02ae0ae4436856f2a9650a425f869b095612b420c9839045a59fc17b93b50301379607e8de5083e15bc6f14de5a85212fc255841908a61bbc1ef4de38176126a6e4c88f1b92378c0ad819301f2107c6b883351bca379c10f82bf1bd643ec867903d12a626e48618403045a2b7c8874deb876241e4a8191e89bcf44841d891ea9bcb223c6e48fb107623fd219ac33500e937266f1815b083e15b437c95571b91378e0c99429097e1a6c255841908a61aec1ef4dcb809e372a061d0e71bb640b2004c149081e04844f1878b0012030a6f0c0e701c63a826efc65f05723b9c9a589369bb710244dc4dd98bae078a6ebc3ad21ed3756941869b0d7a22346e9c0fd0931374602387530e9e1b2c3818515131a1c4cb164dcf8ff204e26e6c7372d09372635e819329c213126e3d503239d37161d891b49b871d4c3a89663245936fe02b8193031a1a6c35e8097098a0f041694da581c636926d4cda90ea536ee35e888d1b7536f674c934b204936eeafa9428911f0b344474da98ae2)))) (q (q (ReplayFast.packedGroup 6 0x597c206804b028208849b64e1fa2fa0ea48c74e11a0ae0ea482d4e0987523f324e3cfd71fa639dc7cf8f85138e13447008fd09c0f3f5c7e98e771f3e3bdc21f96329bff041420695ce9bf30884201876688c300ec7918f291e0e3cb40a3804b08c20884206941c9bef3a3461790389be3052c09f8f869bdb15a4b134de78aba158c8d14ddf9fae3f4c7c28fcf1fa21fd421d84d12be1372602880ed0111370e7c98fd71fa6155477b4dbd8e2604e46d786d72535344ea4694891e8934062e68d0093c72d4c2ea8c3e932f3f5c7e985691f3d1bb67eb8fd31cee10fc3764917835636bc0d7490d9c3e4a0a448c39b03611fd677b846b1fa11bde09089170f151bb67ea8fd3132e3e1477b8d131fa11aee07080db1cc913de84d8f932146407ca449626883b437c7ec8f49121a429208cc009023226341bc86bb03260644aca841d0df6108c37a85150dda50e417c9283045e1a6c2f784f7141a022406b80ef0cd33f6c8338ec5155602347a544f786f201b43fa84f7058d10761bc86bb03261af4a1484bf2a1e19a434d841d07ba224494193eb13c61bdc6bc80fb09ee1c1235dc3790d7a02ec05a86690df6108c28a943905f24a0c117869b0112131401495688cd350a425f869b09565824c1c44c783860714044411986f2046426394e5059a1aea333c4230a3517de33485f70ccd026669f8655013200da6cdd0e12356366c6ddc569234d36b675c8fcd21aa416c8c580e52a0536a631686a11ca536968bf90e1075246426cdcf4b21c23f6c06d8e049b0f46847ed961f20cd34e687091ab234e15a47a590e11fb6243485344c78d7a4a0c17c869b098d002644783390011278e1bc9429097e1a6c25584ad083a60e435d96090bde02ec97c863d0c3a5d7c6c349499d563ec4555903c920710741e0848b0bbe0fca004c009111e240c4a494e50972506a4a4c00906f20462481c2cd00121af4262935f1c41026604c9685031521b6308862308b9202e9d286a729211fd635e80292ebe187497c98128eef3f947658f511bee41b2388cfeb20ea3b446fb8f5689ef195cbaf44c7a6be13121e8d1cb0766445a1bec57103250d7eac58949163105d606e8f28823350a425f869b26be60e2034c5f31a7e0222009c6f50ea5002615c82df10da004c004893700d2046432f9011020e047c3c587731bbd046616f8eef1b4a4062034c86d00260ae40048937111e05d40ab82df031203d4034865f043e404401d8107023e1e2c3da835f212204f408c837d045a2b7c6de920a86fb479480886bd3072131c8a4411980d2197c004886d20220d7c848804b0076087c00982b9126e0b7c90a840f057e04621afc2df00d2197c004886d2022004c15c8937020e047c3c587b502ea06248f280f5111e014c1be83d1045a0c2c5f68dbb06be47cc905868f061e0d148b985bf27e90f468f2901107a245221bed54b285212b4253957f0aea0bd62ac891880d305d407a818910da004c15c8009126e223c0ab82df2032041c08f878b0f6a1fd403482f5243603ac910909909ee08b456f921107fe240c4dc92030422106c1be44f7a3d6406435e9839229e131e34d95c1111a0df66b8917285eb01a416f886d0012406400982b9126e041c08f878b0fea1ed40ba80f50312223c02982f524420df4263822d2bea2fb420d92111206480a263d1eb2032453c1e8d5c1061e45ca1bec3fb06690bd64368009243501a616f886d0012406400982b9126e041c08f878f100205d407a8189111e055ca1484bf0d3660e41168ca100d2486c910921f242242642b28149081634e2034c88f2852014c18788c880130f443888175111e004c43682df03220df417a8d9b13c636a410f865f0012131c71b840f0bae3b8c0349142898f012c10f82b9132e3e5c741900b0072103c0a18dac8013087c7c68e9501c600221e8c175111e131c0ba888f07a203d40c48711043e197c009815710da50a425f869b307208b4650877724a6202c01d813d103a1e2c27b92051b7b0afc6e544f7903a1e3c4008105027a103c6de87530dbe133427b4dbd8aae1334279480b831203d4a14869b307208b49298157097e32847cb900b1bda37242ab81da8eef223c0ba815701ea12fc0c494290d3660e41168ca1043e197c009886d1f1a408c8459083007605242079377009e1e1cc4147118eee1c440ba888f00260b7c0c8837d05ea366c4f1880b1b5315c46fd480b81d636a470d878b0ee636f440589b9042e427c9a58eb29017102c23f8ee9101642ba6d4c0eb1d1240547c78fbf202610fc02582170286102c91d4d9ba8521be46d449e3895a129cabf81c11b911dde0ba888f098e223c0ba80130e221ddc1e880f50312055c16f9429097e386c34d878530721e4411695c9194203ac8129093020e421c02789e29943015c20880888eef0f4480a8f8f0eee131c80947779f32102c2b281da87a30f4407a81890df215c43a8875324d24ca49164711802621b416f90ab201e041c08f878b0ee61c449a58ee48e230afc436888f02ea1c448478189098e1dda4aac57105b51dde8079429097e484c25584ad094e1ddc4dc821122d602bc71147778802575c90447118312478c07a83d10ae25be41d191f087a306240ab94292a1e12b42538ca1027207046e14013911e05d40ab886d0306011c00983d10cbe087c8088ee71ca2) (ReplayFast.packedGroup 6 0x60230fc9e30bbb340426e427d9f5639c47d3827d1de517460a38145027a40b22b2ccb5194514b67868f491e823cc47a18409064d055e75b8e771d863aec0ab8e9089f73f4c8d2919522f2055c82f44f18bba17642e88d1e89131644b5143b19e5e3aac0468948866b3f2417bc3af1f950bce0a581210f161dcc17980a9011a3dd47b18f1704422612179cee51db2055c74a429f80a2268a146c0d71c8a014404441199fa63f6473b8fc902323f3a131c055011109568d28409232907ae72490db21ae49f48688f9f25123a7c0a3804483cf1204a5441578442376a08fcea904423a8208cc14b04421024022400f9f5649f47d08f7f1ce23ebc7d381411cd9002673c83a91cf9001608c86ef06f2011c0f5800501fa37946ea8191001e055c6fa9429097e1a5434d84ab08320ec4c1c959b01121a6422580510c3e0b1c15197fc800b07ac08c86ef06f2002416f82f3285212fc146869b0956129c0c8890d30724a0caca81e702ae09540e28ca1023e00142b286ed2e823ab474c83df0f1601cc3b994d11ae500161bc82f328521a6cc1c81e7023e243425f81eb2506055c08c86ef051a12ac12a80050ae9047e028852d1ae500160f581190dde0bcc25f828d285212ac1bc869b121a60e4941815704aa543c0e28ca1058e502413f82630382155c0f384a70322565425686952a96494c35e804705be0bdc03983fb02e235cca20808b053e0a8c32c874b0dbe001408f8335091202a43b8881b116e3bfc77884cd09e112260728e56866b3a147378e831cea3a247408e5f01be0854515411f89120cd427d8aab01521dc43c487bb023e386a27dc48301b23c5c7b389c51ee10cd643a88c902421e143c79361100213ec76b83352c063ad217bc3df05ee0224a0781810d2e0e4c31044898e52122405687710f121eec70d881d023f048408f8149002e42140fb90528913252c43a81210f1e200446484fb09123b8a464ce611cd627147334875829204f474b448982421e2c3ff846909111ca6032806102421e2c3c78773100213ec19a965b01ca3dc219acee301be39aa12ac1e706f21af412a974107be01cc0408875038d09560f3837903221af49638255033221d450f80732a120f7a179c1eb0012056417981c50a1a15c43948335098e2b7c0298d868e5307ac179850d038a05641bc8e5d0d0a0b1a179c1eb02b204643778379008e002417987291fb623240c88ec512ca071c077888f1cb257e408683b12a5e273c18795dd1c26340442d496580120bcc39488c91d8a0de40c88fdb03d6065c0ca8e589193002408c82f30e523f6c19a81eb02b21bbc1bc86bd05be060c07a8937038e232408381e7023e21d43c2805126c2394a394c33505e607ac0ac81190dde0de435e80fb058e4b1c1218729032206640b7950d1192079c43a80730052287ca8483df098a10f4253936912c923261bc817d1dbd1ca61bc80bb04c23b7a19ac3791cc90bce1bc92530e521d4a0f5c1190dde0de40c980bb016a0a340f582d1883e1252146c0af01760de4a1484bf095612b471183df00e623220f5c3790326494c179805102e20cd4288850d0a1e37240f5890d1cba0a34b45869105a215ec560c051031a1d2c25b8741034a5f1219ac2f300a20de40c980af016a02ec08c86ef0d7a3afc19a8edf03ce09846b9888d1b92056c770433586f2046400482df03d6243472e8dbf21c2469c89591a11fb646b40a280e90ded0bce6cd857b1b36143c28685110aae0de40c980b50176063408c86ef24a6002435e874b0e260cd476f80890052605434d928305e61a6219ac2df041a07ac72e82f91a26089c19a8e471f0a3f4c7ec8fc11f662b04adb4d9b86f2064c05a80bb02321bbc00482df1d7e3b6c76f82611b353b861bc800921c2461c1d7917e9dbf1af4c1c82f90d36056c75cc4c5111a3ae276dc2df1cba366a75fc0b501760de492986bd0ea637ec289851525060be434d81eb098a3ae6b4480889bd7133483347f58fea486c201920a8feb10341ff92108c3f03f408c800905be37d425f84191d7237ac0e18573098e328402a8ebf1faa3e147ec8ef71fa23f043fa80d9042a187a75fce990f0a1e448d4906729c6468275cc0091bd615cc7624df581fa15bca8e45659cee3b0c7608ebd1d7e38cc74c840d0aca05242ee8df49d5b03640728f449cb339643b88789103a419a74dc40d044226e2376cfd51fa63f5c2b286ec9d332074090814920c139ee6fd8dd09cdb08840224e6982b2071c7618ec51bf6374493282211c653996166890c9cbb08ac11882f89cb71e143c593610ee658bc23a965a9c6738cc73b4e599e96469cb2f91aa9c3b3b9c7368eef01be3872719ce651d863af474880df1c65395e06c8efc9cab121c241847d187937566ea92830ade1a6ca144e5382b22b7c8d38f4b2c024682724ce4901c203a475e4e499d3e039486d4e479c0a437c81590c5216a26e40e585d729691aee35d8f2101b23a7a722ce451c92391a726c48108f62a02724c0e501be398a723cea701b23ca2722c0e101d2036c7344e099c123f22721d0dd2136390628f85389c7f381407480db28e23c5a71dce3b1f5538f68028f972eae403271dcef31f5a15547c84dcba34a372c8ce4e37a1b6437c8158e33881a26e24b6c04900763a3481d9039205a597c0a3896c9c633d441d48f5c9c43)) (q (ReplayFast.packedGroup 6 0x52c00787430a2a1be428985010a1e1bd4a6e82c906b210dc12b82671dd6500c105809f208e3eec7579147227e012c08280e11bf1082e389960f07be287c3148035044a082a04fd79103260014133818b02ba0d9c21c9509282e503cbfc8181013e01b406b8774813f10e4bc887130d2e0b1c04f80711c8a1dd66ba81c90eea420c7c6908f05ca1bda3bac2191456403c77282e50eea26e2515c04b043228ac0f0923b08064012515ce831c063b7234bc2c3073a1a5c0444a1f8e26583c3148737063d1e3628a86eb0a261bd435880f7066609940c68097014a01c43c684c50d3627ee6b9824503a91e3637a80f704ca10dc28986eb0a2a063405280470e260cccb8c858f001e140428794e12bae02ecb07825904d20b0c31487370f1a5ebc8a29147227e448c2ae85ab15851e363c683af20ed1e361d78fef05ca51c22c7c005001e1e340c9818b04be143c28989fb0dea1d8c2c749fb8df23bac875458f8d62011c3a185150dd61be428986f50b1e131434d832500aa08941998d6901ae3eac41dd27d137240da2c7c15d06ce144c280850f0e26537416483591dd63eac88a90bf1d4e500c81b979103c30b9440e81e10f1618ac2c785c50f6a2f5c297883b0cf51e3613085130a2a03dc19986f50df2159437585010a1e1ac43c684c50d360c923c6d5d729c2442481b8fab21d6445485f90cb080620744dc82e529be1e324d1c04f009a41424bdc04d00923c2a4b6c97b18c1251e0a5891f81d2158c0dd48c981d2268a3fbce9d217603940224461890e120c5c540ad88de49f481c903b08c202b23b1c21904424302364c04b11910f3e78e82e11e490cce02a8225011102b681390292066072c2c8843b03be1fdc1e7400f8e86145437c85130a02143c37a86df015a0a7c106822b044a0ccc00787630d9209940c58d7b063d1f5e1d48f8a8d9306346bd86c88ec7101420683ff1aa24002364c7630d92251c17083a91fd91d8e6f880e90fae1b267ee83a51fbd003e2378f7f1f423ebc7cd8f9d028200f40e586c9132a003c3b195d71f511b267d08265031a3e8c6bd83a11f490cce14f82250456083400285d1066603a4364891f04ca062c6bd896d090a101420683ff13f644f4aeb914093f70b94b13907292db03a44dc896d05ca0ea4822496d81d200ec8398e93209e41c493c843f0565247e07485d1122220744dc8787090a5a02488c91f20820b9c83446c981d200ec14f8225041a03c4090878b0d9212142b489b90e52013482a433393c625b419987d901ca26e481682e5204d1f66a368e9c8667174401d81210f1a1e1c3ec833301ca2442199c3331d4125b62e88265139e25b24f1c46f24fa10341ff95d72219273e4fd89c585c60b9485c496d807604843c38985122326e46cc9279205102b628a86eb0df2144c37a80ad072624440c9825f0f5a37c44e789e3138a00f44b68f011de2397c21f89f9809648ea4b6c0490eca1ea43b8896c93c7278c7f4821b1f69278e10c82211f7d273e23f840d08f23c0ca548e88938b3ef477a8e73009200e49b6965e92db06ec24085692cb63a1a3d6c3931f5a1eb47798f7f1ce23e847108fae92231b7c1308265031a02941068225122220d44b6840d06c63efa4b6cdf1072625b44e28f8105c23e224e2c94705c20c9c7f887ab134715a40dd4835906a3e841708f9a922324444d1840d1fe60ebc7f449a3922237c41c987d712db3f9c77c8fe91f6a15a40dd804906121eaa3ebc9470fae0ebc7c447d7864e1f5a4a3c3af1f6d24461c98f7f1f423ebc7cd8d0b0282103418487d68727037c0748ef2815b11bc28a86eb0df2144c28786f50ba202b41c981931c8a176412f805b80b61214206847912220b947678c711ea924467598c711e6d016e488805b128e25b4839821b208125b640e878b12da3d541848f3292db1e1c3d381bb1cb615a4766494784320884b0c904a922300ec4dc891105ca41c47878e932cbe01249b64911937200ec7478f09209210fc02482b30ec117662378e450bb220743c5877312223a6c8768ea12cbe3c8a488d11d1e5a597c75445d988de39144b68f06872717443a180f704c209940c6811f0bb202941068911081a0d8c89782e32269029613080f70d62011c38992b10112096413480bb086e196450f86291d720e741c984a9014924464dc891f20e215a44dc803b1222593a48fc2e305ca410a488c04913f20dbc78845d98aca11844dc840d06c64302230d027205a0b84817411f81be581407482e31e4902b637c85d108de1d0c28a85130a02143c37a81210f161dcc48881931c8a047c7028481090a15a448f825f015a3ac410c8ecc823f11bc72285d102421e2c3b98461128e24342ec84812cb6047a2ecc0052f7a10e4972965b177a1764754494788fe1034b2d8ea892231744090878b0076001407b898513461b2424084850ad2247c10680890176244248fc03b263226e40248f188d930ae448f891d178a2ea4044862d041a089498c89f32e3210345df86410d92251a4d1c5d1000a1594486896588fe12144b24565841a098c2b24985800a121c241896581762e2a4a5c0ef02a24c1a4a4c0631d5a38ca13ec27d1f4e0efc7d4490d93721ca4464c0491e0d21d61af8941090211ec61f986b188d1ca601d95b48ddb472c1d491f28d333e7c86290df042a38da310c09d034a) (q (ReplayFast.packedGroup 6 0x3a9a0f5d27f29b5055e1798254813f0264007800d0df2144c280850f0dea1ac40028157087207ac04f8fc920ae45f4184821b12c9027e358878d0936052c4bf8fd91f0a3f5c73b8fcf009600e4204809e92ff00ec1848e9120ca417415984092d2a1d843bac7712a450c2635889b91c021dd20f5c45901ae12620abc099001e003437c85130a1e1bd4358800503d6055c7e4917720ae45f42e8881d0812012c3c589b906122596230912482af00340078099000a055a3bac77523320ff48cf47758812100c8c9411988de0bcc08c89b90eea3a4224dcf9f21ae40ac6ed90de82af1ac437a86f90f1a143c28981eb02ae124427d41eb81ae126c724415788de0bcc72481eb02ae04640a587748f1b118410c47759372011482e4099801e003437586f90a26140428786f50d621c4c00280470316537408a878d0eea25946f0869712fe26541eb84370c7207a404c923f13092656245898589223b2c83691c91fca470c01c813f103a087c71c497f9f423a84875902d1556281c04680f31e451a5e17b865f0d2e371c83949658d6208744b28491076625fc81b8fab222a26e42018e01221125fe06b80e3140e3a9a4b2c21d008e1c4c075865f12fe0f5c21b863903d2026491f896492ff197c075821d091625961d9891d9b320ffc8864775800a1bd428785130df20034007818b0dd61c4c02394dd0d6204543ba878d808e1c4c97283d30c7a1e340e8830327560c7c6e680368f1b18f40598277048a53e401b806d09311dd63c686f50a1e144c37c800d001e1dd448e84911fa6468ca81905e83c308647e991a520be3af40f09126923b035c5038e488f1b1ac437a850f0a261be4375800d001e062c389804729ba00143ba811508de1f0c3c692e529f218f4a07827703a24eac6ba47c38f861a5a3c6c6eb0d62011c38994dd0df2144c280850f0dea1e3466382210626387a3c6c14b01d21e34748906520c6103421f856912d648ea3c6d5d701d21e347ec919f07fe26e23c6c0e908de10344dc89c68eeb3a7c9448f9f2056163c86d849901ae03cc555808d1e41163e23780e51c6d1216a8a918288c3566466342f3880a10348cc421984320884894400f801a1be4289850f0dea0bcc0078461090a163ca8a8fe48b1f0ecca8a8fd2890b12142c780e72a2a16468df906d2392102410f89b88b1f54548bc448587665454b0c905e88c3003c179800d0df2144c28786f508c254547d5446188c24a2415f95151075118686d92671bc5003e179800d0a2a1be428985010a1e1bd43588005001e0bdc34b80e90ba21f0c32f90732382012c08284050ece085c146ccc72b3244ba007c00f051a0ecc7ec8fcf01d23e140258221029659543d5846f132e06ea146c46f090a061c135828c801f003c0efcf9f0cbe3eba007c46f08c2003a0e4c46f1b32197c71b400f8ba21314944846f051a003c0c3809700aa27146b9812103921e2c3da858f216a437c86b859103bd0bce00686f90a1e1bd4a7082f30eea45e4875906d1fca471c9ec95028eeb0bdc34b87750f1a1f0e07490572a0645ea3bac26b090f1a5c2e882f701d2121c0c387750f1b197c6e24775a0ae44948be804b1bfd1a5e7e4865f1fd1121e17b80e90ba2121c32f90731bda473a243c0e920ae44948be90a10096086c2068d6c85ef434432f90ee85e7538417982f7090e09ac34b4487a1b609ac6eb42f7a9c2118413584850eea197c17b44858eea03a432f840d0442121220ecde708391186002928904d602ec2c78f9f21a638dc171846085e7538400282f3064e121c1d99126890f121c0c38697875e0ecc8c14487890e0ecc7e9448785ca0ecc8d190a32c42379c28f8bb0864f436c94490371f56445485f82e52d261e2c15f87b51bb20c9a179d4e1051a061c17980e90d2e121c3ba46978d2e1dd6b9383af23091a5e074865f081a0bdc10c848593720ebc82c42f3a9c20bcc94484850b1f197cb9344859f3e0b944c28e36851b001414680e9090a121c7df914b1bda412a243c65f081a08847d989b9207d1216243848507664192242c48507663f62242c21901d25a4c4dc8787090a1e9c2dc44878432052c074865f081a121c8318f85203e15a4172891d1ad9121e10c814b13720c9c4cb964c851b4a2414682f3a16a197c860428d800a0a34075865f1f5e36641728964851b3e7cb498e370f1e121c24188151c85003e944823713c63724a4486990cbe3662006c00f0b1e0894006828d0dea144c11286f90a1e0bcc7758359a0da3f948e491bf225a26a476542f38a260894280850f28063bac8e1906d1fca47248968ecb0806086ca4f428d8dea144c3758515044a1be428780f706660a3413280a581ee0ccc35884c5031a1a6c04b80a500e227ea146d4e104ca41b47f291b322b2254c896422584c2097c0c9409f8f861d82006c58f0296003c28a85130a02143c37a86b10f1a027c262948509563bac00690471f763abc89d914700960414070840904421d9a006c21902960894846907f1f1a423c74a840908820b94070800d2475089610c814b00960d64112829f051a0bcc741900d1ffe110491d8409201d0bce17282f286b30fc41ac9217201e3b948fe9209020a11044bf435986b226547e3983b20090d6610c82e52d261e2c3da81e328ee16448b3409f8dd61ac402387130f1a062c08a81930b1e) (ReplayFast.packedGroup 6 0x17345c640c3813e030a29dc8c71172234445a8d59118913de132818c87eb38bc7dd43cd81ce344a1dec0e914050d5607480db1dfa2d7c7a841df83be3eaa030c0bb00c105d60ba8d12866b273c41a41d383a60afc68941d3851a1a62030c355001e074c00684b9083612ec030856d016a14442ab8005066a0ef41e6853a877b1f14130931704d2496c2d18eb9058656cc1de87d71f0d0ef64888e3e866b0d5400784fd03a6003425c841b097601842b680b50a22155c00283bd066a0f3619f97f10bd90cd609f833501ce13da1dec7c5247e098498b833304d2496c2d18eb905865ebca51961911960ea41d28fdc86ab003c0e987c5001a12ec03084fd0ada02d43a285110aae00140c381ad04e209ac132923f08361c4c39883cd06aa168c32c94a3077a0aec9848a39149a29246918a46879b25dc03496470bd608341adc58d07e9074e00684b9083612ec030800f09fa15b405780b50a22155c0238713000a1cdc39a869d0e7e063408a835b0ede074c1e6839907361dd649d88d111525ac445141d3806a0744a9581d3302a166c13a43cd86b612dc1e64335866a122c91f8adf0c7207b42f092e3046d0cd62b283348edf011c1309317066609641348a1f03d6168a39fc0b5008e106c3898265030e09ac138825d06aa18a44bb80692c8e583c10685e10b1a48fc1fac2f30e7e0fd407381bb0f4e1e1c3d8876f1f0652fc7c0476fac1a381481082e520390fd680f90571f0a40fc1fa904c8e7f1cfc07381bb0f4e1e1c40e83b31f2a24ac7f1473f8aca3e4c7e88fd301d224aa2b2c81d020a1e14aec879101d2213c268919c8a7738441d983ab21c913de0dd87a70f0e207419a83cf87660eac7ef43bd9a2601e20f1c9110241033636a87c51c4d01e66f38dc3124e13da030c41b001a001403082b9001e13f4288856d016a02bc066935f2c8e01a44bb821b00f21f142f5923f0b1a166c1e783bd030e005413a80eb048603440f18fa11f520ffc04f43bd84aa03ac1de43cfa05a0e9c8184079816a106c2888977015e13f415c8047097612e438987370e6a1a7403c818d29d20d6c08a930f079b0e6c0c040798ada011c20d8713030e09c412e8a1f0c5216342f0807904aa03ac1de902d1efe409c81a902913560b941ff8d5e877b33840f18fa11f523e6c7c8814107fe134401e810b279d078e4dc881d07fe1e2c87490bd0f6a0b940f14255a06e3eacb0f9108819b003425c841b0976018400784fd0a2215b415c80470e26001412a833f061a17b4106822d2bae0334b454255801a106c25d8061001e13f4288856d016a086c12a87c5247e033414680eb1bae4f62066c713030e0d540d68659019a05d414642558836003425c84bb00c2003c27e856d2a561d1415c80470e261cdc39a869d06aa06341ad8115158205d44e083132f32575cbe28255096e26dc4514355808e09ac138825d0b46583c31443098e261cd41aa869c851b095488490371f56380c88a42558cbe24720bac0eb02e9018620d800d000a018410682db0a220cfc05a821b841a01a42b241dd816a0222030c4bb083612e4006800500c2003c27e85110ada07747cf902b21b638dc40e89b926be58743c583ff216a43443da90d905ca122c91f858d0b6a579486241dd81ee09841328333262e00540ee81eb846601a20eec0f704d2063404b83332e32168c91f8eb9123a0b0c20680d1013e40b4061c9b91f41027e04f8f7f122226ac486409f828226e47cd88351abe3e72030c41b001a035c030809f05b6144403482331f3e40ac08295c6813f035caf984bb083612e40068005001e155c288809f1f3e43748158d1321b62074241878f102a390c29d818721a636ccb7192fd0199027e06b800504c2099498b8333031a025c13485a31d720b0c068801501be120c23e8b85079e581200ac015206d026606f8483079e2e4200acfab21ee42fc4a990ca801f0b6c006c0050d621bd428785010a261be4006800f0132027c10d828d04aa10e400a83b303d6030c2048ecf20e61dbc8e740c38872077406190710eea0bce0a28df083bb00fc749804b027e4fe40ee83bd07e23b220f5c43923823b1c83580c3080607ac8de40c3827e27e200ac21b002a43bc0618fa0802b10e410d82f306120054746873f079a0ef41df83f120691dd6b4a87751c31005601f804b028207749fc9695077a00543b880ab07e23a92179c43920660bcc184c1eb25010bce0a0804b24763a8a12ac0050d621bd437c800d0132027c146850f0a26003c10d825505e50a3610f8217043a0a3212ac6f90a1e1bd412a878d080a10244b295f301e60ecc76783091ea925961d991c88f1b1e34af980f307663b1c7a78309857622da12ac255061212441d990730cbe41b2184c491027e012c1848e19008a0ecc8e3430987663b2c32f8ece84ab0c244b2906b2102052c32f907f2be603cc789804904a92596025813f0f1a57cc079825507663d3a3c6c3b3237e197c8e0449b9ffe197c800430987663b1a179c50f01321bd4179849124f90bce37a850f0df2003c04c809f0a26086c006928905e60c2424d902d2076197c81b95f301e61b2478389ab04a9126e944849b02820bdc24890ea8937012c0228e19222657cc07982551e550c26754865f09223a9a179d1070cbe12448824255811a00e49b7421b81ae039c07580e30932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9a2c4c5310b1a48241fe91fc8b0b0ea41d791d487eb013c70743359c9a2a1a105c1c905020d7c16586470476198cc1b835083935ef423d980e80b7016c0e48005001a00540ad95ab2b5a0cfc2f6807104150726002800d00b6591c0ad95ab2b5a35c4b8c833f041a00541fa85a507365c3498b84ed1c5213f42b6874508b2062cafe81c91c8a0fdc19a41c9864e49f40e481de87eb056c38984b9083612ec02395ad067e1b5c18680710e82082e306861d1b11016e02d83f504161614006805b0f8a17ac007850d0ada13f42ab8015097648fc2b2420b80b6082c1fac49b13920c8a1acc9c928850aa6078829f0586034a10dc0f1053e0b0c068420b8b0a003c286801506fa016c2b6826704ae074c0f0d5090bd9074e023820a81ab439c87790b709123a8202dc735001e1d14286856d0b0a0054006837d03a6086c02d968d0b12164427e95d680b70a340c5850d0a2213f42ab805b03c204641068cc700aa022408081a5013a0aa406a41e189f60ecc1ac411985e604641d9869680b7062c0ae835706ce011c3898005097212ec2e894dd022a0b242eb923f0c42016c14682f31c4a1ddc0f083f50375016e179805b1c0e197c715405b851a016c702428d81ce392210dc18b0a1a086c0d2828d0bea01fc9d743279c9203ac0718ea6851b163c364865f064e43aa10dc50d0a2213f4080821b051a5a342c495d70b23126c192428d9c8a163c2c8828d097212ec2eb923e83a7003c3a28005002a0df40c580470e6e14342b684fd0b0a003438984ed1af6099c12b862909ea074c3b1876f24fe4ff23b7c4f51af639143b78e2508b20e6c08f476f873614b23b1c3570e6a1cdc38984b9097617441cd94408bb313c4298876483a7074c2c8ce450ec6176488a90eb044220ea0e9ce4528065a34bc881d30b221d8c4dc85d90a6244523b1c7ad1f551cfe01d803d007239ca364d0c121de437c7d782e51c191a6601797088baf5c64189926a8ba3557429345a7a64e169a2c2c585001a1a622b2c5d10aca0afc15e83ab051915962c789c70aca38422e8c5d70ba11a663e286b90c725b9418f43f58f56087c32f83f50f4e1e1c3d4803b103a585c84145d78bae039c34c865f1ff647bca81907a8d333ff48fa950320f9175e87f865f21f9163e94481df21b6163c74f45d19b5a46322c2c7350e6e1ae42c28015001a1c4c0c594190c720f5ca6e85a32d0a36840388d3f2471164681b8df71e0d14b62968ad10b9a2b322c6c3ff102d14c62eb85db0b9e347a1e2ca87078a2ad2296c5d530e1126e34489e8890f00c40c043c58a6a2b221cfc5310a6e2af21aac355150e29745398a45159218bcb5a4355890215a451e8a6b14aa28d454841e38ab617720e9c5eb0ec613c487740618dae239a00ac061001a13b400280152b56056cad68d71262e591c19f9719041a08b42d281e30ea613f42b6821907ee074c1e6889101760cd63a98557023e16340a2813f1f19086636b807883c7056c35a8745144a146a04fc1870669005605d80148133296c1978aba802b018400a89c900f303b404a8dfd2945005600680150a1a0b6a00ac061001a026400784fd0a2215b403c80150aae027a061d5970605027e17983cd0376061c04f80c3016a25da061c7a70f0e1e943b587ab03c601a4106822f090e030c35c85eb0b52095410c96551f8e52047dd42199f8a52047dc41e380fe23c42fa86d30caa170435c8e00813f061c04f83cd016a078c02a808904460d520f1c2f303761e9c3c387a92e32331c1fb83bd03c6389410c849b200a00fcb0b42199c0a20742c882e320ed078e0dd87ab2caa14ec01d849a813f0bcc1e681bb0f4e1e1c3d58005013e02d4034820d045e030c7e78ef7073e3f4a061c81d03c5027e17981bb0f56055c27d87c3013e030c137925d0605030ea42852d04324fca04fc2f32e32331c1fb83bd1bbe00ec29d401580c20264007856d00f21444006817505fa061c05a821b12ee01a41178015078a027c0c390e7205a1014061409f830e027c1d6840521e9121e70094192d190f160c390d721a2101404f435b8caa5e6217ec2fd03bd01e603c818c84ab012c4bd4079801e15b404c82550a2213f42ab8061001a01e21aac3b306a901e612e827104d60f3405a87130e6201e41d982bd06aa25dc034807116da0d6c1fb86d30caa346c314435b86b65a321aac4870b223f9212ac00f0ada13f404c8061031a05d4389873104e2097471d85d105fa09545ec83f707e219541e28628823f02b423a811e84ab38ec0ba86c9220609541aa82bd0aab426c790855521b90d563b389b9020e406a17ed27d251207260e4883a8133003407b809924a61d4c2888333063d026607b95f300c20034276925304ca1d4c27e8511013203dc19981eb2e320fdc1de82f304c252142d287530aae001417e839d2562083429d858d01b60d5471f8efc8b1b52141de853b037638943d387a92c2e1ec48fc91692d3e44fa29dc0e903761ea43d5876513e6205a17ec3f705e61d4c2ab853b011202b410682fd023e11d41c981bb1c4a592c3d443bd8096268a1c9c0db077a0ebc7a8411f951e2a2c5448d59150502b65518a9d1542295c6918a9a813303dc006800500c2494c3a9851106660994af98261043613dc00a970d256208ccb8c927d015a030c06f84830726581408f80991e5a) (ReplayFast.packedGroup 6 0x18743068731000a5a2c13b8367030e01e40d780450a5a027c15d80b5949a2bd45778af71ab22bc2022c1af0a5a027c08f8621261100262d28c6b1392126c0aa800505725164005815d00120c840f98333016a064c1b381d90cc6215442988430fba1d6c149400b89ee062a004d45905720554276815d2c460c840f9833301ae02d40c983670016199400486628017215442988430fba1d6c2cf85d705960d4411d8b5d16d616bc5b040098b12521427880d5001600240228fe109123ed2022c3a9029601147fb400b828a5764005853a81ab035413e832d05ca1fda04bd253012d027e8d2841d0aa9025e006800f012e1f1420d809f24b60bf4b4585ec85fb003c355800d001e025c3e2809f0bd6106c92d859b0d92011c25d81550e260bf436b94dc862f0f3c70442fd8d221d0430e973d0ded027e36496e3001e1aac04f42e19e5211ac88441e186120b8c1708fba813f1b24002800d001e025c3e284bb083612e40aa851b247e15b40f0809f062e06340d093290b460c9c29882fd22290c9e8d9858521ed0c5e00281e12e1a4cb43e283cb008e0d9c2f693290dee187431f85a302ba061c13b8c6b0572121a0f0c04700a61c4c1e981e101621b5c6d0869c813f003c00681550836146c2b68557000a025c3e2923f0d920f2c02384bb0972014c389970d0e6a0df40c680b502ba068404486d70bda4ca410689730d3a5a2c2d182c9062e0ae4635805b013e0d8c298866310aa214c41088430fba0c9c3b1876f04760e0c1a947639b660dacba6453185020dee4f8836b246d0d8e1bd8363116244ba1bdc36f0501027e0ae8005013e076487c8ff301d238120ecc1d90501027e0ae8005013e0dec1b1913486f703a4298828129e221fc43b882b092e0dec7ee91b11e9a05143b384651b711cd63e2923f2e1a155c1e580470e260d9c36b85ed26521a7430e863f0b460b2418b8c6b0dee05740c381a104ee016c15c87630cc62154429882110861f743ad8775064e0d3c39a8b808eeb167c2b297cb0edf14bc6078c2b30de30023b1ce450e7e13c4298828103b2167c354887f10fa21dc41587d3092e1d8c1bd82eb028a1764a92437b87520cbc1a6837b18525ae458647638b3e22043ae8e450e7e0eec196832f0ec611d49d6923b0fb11d8e64e8b2d1aca2ffa0ecc1d90e6a21fc43b882b092e0d3c3acc52f2d722dea39ad3a52bda2f3237bc6d7031601e448b46c9801a003c02384bb02aa36f4355c4fd0ea51886316957b0b3d0a06c2e91751a41076657a85d515f5025e02384bb02aa1c4c39a89791b5d003e00681550d621bd428086eb0e86025c0ec98430c2e003c6de420b98d609b434b8721274a338c5bd8bb312461d62052c1c905020d7c258820b0706013c0269162801f143c28998430c1a186c05b815500a6003c05240b788be115c05b8498814b094428985010f8a0fdcc2186590c2e18fc30e860d0b4a143c05286208d2f2e8c5dc85491759188663580050936064c0c5886506420d9c0ae81f304ee0ae4332885510a6210c3ee875b0526167c1c997cd0baf14bc60792d718550e4e5978b3d0a922d2a149c26d069e14bc5bd92d716e909b657a93a515f902962488079035e061c0528392801f610c30d860d08de115c02982510a1e003a105c28106be3954635826d13ed003ec21865906be0a0411d800503920b2c72a94850c7e187430685a509360c840f9800f0326062c1b3815d06a209dc3f082b90f96082c0248292801f0a04c21865906be00140e48079035e061c00741d9812e1404358800d02aa07646d745d1809e05146b640978e861bac280850f0dea1ac4006815500a61c4c00283cb0972011c73d869d1b5e5e243e29843253225cc18b945512a24ca430e80a1012e1cfc0c9818b06ce05740d0816b04ee016c6d082b929ea0f4c7228c6b0416121e332885510a620843ee875b090d167e3549890890f121ca788565069e163e6078c010a92306a2b2cb5d16c21aacaa44487864e0d3c5bb8b730a922dd2193caf515fa5644aa48af6841731ac0e4835f0502082c258826d85020d7cb56887502962f54a9240978f8a4a64bc4800529c201e40d78187012e36841e9826d064e0e4e17e957c864f061c179c1c906be0a04007c2bb001d09b63e29299030e5384002826d05fa0bca184d12d1fca0b9c8d942fd872616148968fe5238647248d9814505ce1bda179c09f2196445485f91090b56083a136c2b9030e07241af800f0501016e027804d00923cea007d6ad06d20e0c4799130801b0014006805b001e09560ad822d067d04660168486801f016c00680050612003c3e2801501860c7a00ac4232629003e39b830900b600540068713001e155c27e856d0a1a0df4023818b04da5a141939865007200140c5826d008e1c4cb4283270606097c14682fd198e5c641798119034a06ec12a87a907ee16243b24039807600fc01c8e7e8233001412f828d05fa0c0c66381190a5a3892193c6b92dda07a42628d3f1ae50c2602d8015001a12e420d84bb26be064c12f83090f8a033491f8565064e0b6a2b2c41b0ada564a193c5570ac90c2600a818b0326011c25d841b0972016c38987370e6a0c241cd83270ba209b4a20432780b6003400280150326062c02384bb0e261cd408a84b9061253741cd970d03a21cdc1eb859f2d0a1dd401b428d851a)) (q (ReplayFast.packedGroup 6 0x1820efc00503a70294a0781dc814b184cbae403986b600e202dc94909f500e602d81df001200e43758045014906ce7f791db23c641dc7ac8ed308062092052c39b0e82183430e80a504f1016e00481850312077c289850107ee15c40df80390c761bac0228159000a5b8c1cd805a81530aec1af405b89325e243a0897d0366183430e950901a209dc017808b044607b41ef80a91436586471e81411fc900e60ef86eb2f12002431d85130a021bd40df80450ae2056415c8333058e5c64115843700b65b8cbc481bf036a001424c81d3070206640be9621007225cc635866510ba1d74429875b10aa210c1dc81e129e20da43b741e18d2e36cc1b589f113662de20e9c741008602960c180790365016e0ef86eb2f12002437a81bf058e08ac21b81590a260cccb8c863b0a0201140e98009008e0614b1081bf2f120b1c11581890e7e099c1b396e302b20ccc15c8571036a1c4c00283f7093202941c0873700b611641e594dd05920782052d78912e606140c481b30e82029430d893883a711bc00481df0dd65e240c496e3057215c40da800503a6116401cc1c9007225020e9c1df0dd65e2437a8009037e056428983332e325b8c31d804704ae099c0c48367058e08ac21b82b90a0201142b881b50e2600141e594dd03a60b246169843070207861dc87eb0fd220f4422882b0fba1d6c0f0826d29e215920f0d81f0ede53c43ac41df83be129c00485710ea6011435a84c5073603320efc0090ae20114a7b808727fe5c341cd8060823f60a42ea8bc8815f2d4c26e4045808a00242b8809f0d621bd431d8dd0808b00242b88159037e067402284230dea199c4bb8d6f256d0116004819d0f8a066c0ca81bf00a615c4389809f0d62140428986eb0c76610c6d597890c2e1fe412883f711fe185c31f861b0c3a18340ac852b008a047c0c880af016202dca6e83d31b4102be0c88005015e09d4111832109360f2c0eb800503be07b415d839318d607841d1837b23e1077e242918b074245e208fc61b0a56187430681b5000a0d9c0c48c2d014e09dc0eb822303da0794635811f079607740ef81e185760e4cac8989110fe20f42cc8b27169e14fc5a141df9e8a28c475e41dd839207664a0835f01ab0aec258404587ee001415c822b0666168c190940f093631ac1e580a505e60114332869710aa214c410875b01aa27c41bd899281ab44cc01e820a814b31ac0da836703121cfc052866510a61d6c105859f0b1e12c41c9409f92aa0022006d5ab0a35002604f8009001a001406a86f92b5637ec3f88a2881ab1c4c25c84bb01a7011ca6340b582aa56ac09b851a813f0014004800d0df20c3c0aa93170e261cc427e856d0a1a1d14ad69647067e0c1c36b830b2e1a17b4b8c822d0c1a187430d861707ee0754a6e85a508ae31ac0ec95f901a613b4296809f0576293406a86e9016907662f6861b00a604cc08f816b02af062c10c81ae823f00dc6b983c8815f07244a0835f05760da48c040a986be250415d8383014a00fc8c440978dea199a02dc973057231ac33288530eb64f241b3826704ae082c314859f084a4eec2c783930476212201cc4b106bd003eb2086b903e1002602d8009001a003c0aa953b021a0762007c0090f8a00e4007405b89fa140416d40398dea0052007c7c5001200340aa80530e260014054800f01860b6c35885010a261bac3a19843044a183430d861707ee118405b83210d360f246d080af1b9e00e4248828d0642610c30d869b07923684306925d000a5e24128816b00b6025c08f83b3075646e208fc1571fa646742e890a2812f00e40ef927d19c243ac84e90db21963a9c0a38db080b70d7c15d80a4801f02a400684bb001e494c6e8400f8012003400783d703b2011c08f400f8012076400681a102da00240028303008e02a436b970d026e0c84aeb811f299e494c1e98491041a08ac007805b079a0c5c04b8de7076615748e34097828a00ecaec81bb00221e943d487ab26c2372c04b8f751ea227947b34097817e0a24145916480b7016c0ef9115136e43ac8848f2905c205d4865803b028e100c2d583e8801f016c0078317007621d40a2803b2912025c0dd87a90f561d944f9840d1ed902a600480050152030c24d89c9064102a602384fd001200340aa84bb1b7a02a41eb811f03b3062c135818c823f014c389816b0dae3684a6e40a980120014181804709fa00340aa84bb1b7a1f1491f850f0ada155c37b82252c46331c02d80a92afa0f3418b8e3100760514aec81bb00221e943d487ab26c217646e580bf23e20a1c8b540a980b6331ca44800f01520c5c01d814503761ea43d585d913e63db2054c317012f0514aec80111409003ea44805b198e077c17b89e30076051c51087610e5200449a382e30152003c73181871e49003e2348db88013002404b800f001a076408f84230012003c006815509fa011ca9d8daf00661ae41f8968c823f003c08f82da83b305540ee84a703b213120eec0471b5e076635a8752823f0024006815509fa1434a9d810d031606341328053063208dc0ee4009812e003c3e280090bd61ae42d340d596d62cbc5ae8b3d1ab22d82022c1e106123fbc17291328013002400782da8013025c4e487410cb218fc30d860d0b4a1f14007800d09da155c27e856d0a1a1d141fb845700121f143a086590c7e) (q (ReplayFast.packedGroup 6 0x24a08845725ca0dec29884850012029c0d9800d801a025c1bd80090af614c424780a72822115c0c593af25ca12162ab84f6801b0dec29880a7056a00349d7818a801b0024053837b000a003416d437b8a62029c004809728561214a8542a983ca0ec210cc41f30d9047e966936b24ad025e08f8097014e00240d9857b0a1a61b208fc0970a620864053811f083e025c004849500fe035c079800506f5047e0048097014e15ec15a811f0a62062c42c93f0823f0024a0881d3012e14c4053857b0372047c10cd5f90315047e2bd82670971025e05385312856001415480092822143404b81912bf2586c0e9819130fe056498b81c50666504492d885909721c9c163820d0456047c10c8e1d1d150d5607180e5234d0aa6004941103a6025c053961b0a620644afc987f0552005413942a986fa0d4c10cc4b90e4e10fc540409786fe056429d8531258e14340049411014e496c00293170572011c1b3961b036a0dd412f82a9002631ac0e980972afe08640818859266612ec1c08354812f50441c984b90e4e025c7be96511ddd025ea088281012e53c4440875d07720e04999453b801214ec988933a8a77029c00494110a7600542f580090c7209dc30e950a8a77002442c853a8aab038c756453b8a6251cc004941103a6029cb0d835f030a24dc0838005008e13b428c821911364ccc18586b909760e0463583548a330d4c1be8d8709721c9c21f865f0cba311c5c286e918890d8e1b193a285b70f5c16d411f8a32120c23f91d1229a405c8b88147023d14665c288c1188912e63fa90911dce404490588251eed126e316967531210f5e1eb86ba890b15bca844357828a052c7f5435586aa10f48e59011241647fc0a394fa86ab10f43938c4716262f94b5a8b84866b11ac7b9427b8a32145c13d41eba72e51e205bc07f1859029e00494110d9650ec9bf850f0a26029c38981d90d62186c30680b7185a0f741828e150dfd076630b94dd0619029e00281d900124dfc30680a7287614c499d93910a1e186c0c9838106ae4c3c24882fd06a90766004937f014e14c40c2860d0a1e145430e92c704f1029e0028515001250ec35881eb098a12b4a9d84ab09364dfc306983f2c42143c248861b0c3a50440e993910d9607640c597952c7203ec03680a7006e2d4437d835301720cd424241d9801250ec9bf860d307e5884287838127220e540c58191036a0d9c0ec41ddab3e02220ecc1dd03b107ae00286cb00124dfc30b871329ba12e4306850f0d621874a1d853103165e5407d827705ae5a640f545318012156227dc8150f1d13e60ba82b306be589c1e644f78a5a3df489090992032036cb1344f1ac324242258c52d04ce486a01cc01303d200e2244c61508c1121e755911f087e445a242cb57168214d458c4461a0ce1176b0c8fda86ab48641aa911e88af108c2f9822f2cb9107674f94a91e410fd609e814720e90f161e291ac87530ea48bf43e98c82191c52443d781ce382a1e7c63d04f10f3684c83c9a0ce197c84843c5a2ae16ac8d043bd8176062a1d8c63d048a09da186c60d302105d61e6817480d7469c8b691cb21223ddc06e806a83d70c3437f40f781ee07aa1d5d4a91dd909ee13d8071058d0e7e356872a872714b4910437d9d8a3bbc32f8ee6836721640d9435f86be3f6a1bdd2a905b50d7e80c865f20210d6613383d086a748648d5865f24410cd624882bb137a30f46268c6307ca4682193d88123590c5e98d816286270aecb374309a432546c1af42fd878a0e7c548853315090bde7d883b31fd50b6e16d866885e726e484c42db87620ecc38842c98bca0222159d26d21c101ae0a0806a8527068cafc428d8ad25dc2143c431014d09f62ae85dc84db0accb40426b874e434a134c2d32505099e726833508ea2a6212cc04b07e9094632c87372f5d08de25a86988433055410c423384660a7a006c15b0019089625484b52826604a111c25904d218a210cc71302721b5ca9a420b8c2650b20efc60d2fa500e66b9803883a710541fb41b3a8ca53cc28d411f85ca357a061c7132e325e4493f9284813f18f422e4097823e2e8202dc2d71289003e32184f8801300140048571001e1be4ad58dfb12d202d4a7b839b0d6a129c06684c4801f003c280809e808b1ae432540398d72192c01b40138d7254a2007c00902b215c401c9637008e494c00481590ae2025c0098039008a1c4c002809f0d62144c3758e01038e4b1c9a0807f00da035c07a82730322082c08a81d30936030c007846110ca0ef4016818106b2077c02d8777075a06ca0efc5712682056404b835f039216340ac81c701ea035c96382bb1cd226f46ef923b13720cb482b41d384e65374a6781d10c720f5c01b80a304f101865c98b890a662e2a009c0090ae20184929801280c300240ac85710072071c03f8081030a0d9c02281b5000a494c1ba87530d621404700979100c20e04b1081d32e1a07660ec81de84174b94a078459014a533ca6e41df8d2e18b43aa8af315de152457841d983be07620f0cd75281d077e3aa80d50c5a163a0ecc50b164a2d042a48b3483a700240da8571008a00e40c48159258e071c03f80fd06ea494c3a9850101021ac4700979100c21bac0238713000a5c340e9831329ba11640ee41d3800a0c940ef94cf25ca072400281d3299e4b940ec4061ae1a) (ReplayFast.packedGroup 6 0x1141a982db030a0434159855d0912001427f84ed255605dc29384b70072186cb07820718d614b421e835e89130d4c2ae84dd000a136cbd5873928221cf43068ac306164cec2e684b124350b6e28d80a903ba0d4c15a84d5008a14a41bf82fc856b077405480bb09b61354029845910da12eca9a858b03c102a624880bb0a0207740aa80a9255e1222054c1dd008a0b6c08680a9000a0dd408c8181056a02ca16dd5530315077628d804505b607741338362896313b42b484dd096212ce19781c889633b448bf843f0cba0d7a1e6c4b1222d0d7e26e8c670dd22e2a0eec2db0a020d7c05d81dc86bf0b6c280851b079a13fc281882f06bd0b6e0229553092200141de81870a02107c28d84990a7656b416d4489aa0e5142242c9352f562494552444581b606ea1fac0e914090bde0a282f687af18c440543d18c5a609a1e4c54d11a90ea61b596d487271becb23437d82a228520d9c5e903650d5e317844482ff107c0bf430581c2244a17bc0e118e10bce320893c85e31b646d141e78c7a365a066cc9b08ea31a205aca2d2321011602280cd0a0213fc0f3815b0a76001405a961d06be20bc1e48dee819b011c28084a70a621d442628d6b05e20c1405a80cc83cf01140ad850103ce062428b8185000a5874179893706a60d7c1be81070aaa529a179c3d703cf140402281e705e6001428084ff02b602d4b0e82b306a60d7c41784f90ad24242179c005008a1404ad6951c83cf5e1c3a840a9ad6e1242022c0450312146cbd481e70a360bcc28084ff0a0602a41fa861505ee069c417903d076641d2054c1e70a360bcc02281af07ea0f4405d839701510bce02284ff2a290aa62ad855d222d039609b81aa80d71844311845e808b0ea428d84ff03ce059c154961105e601140cf819b2f420d8c230865f0726156c42d8db50dca1c1a022c13703ce140c27f851b07520aa40df82f30a020014b0884a7008a140c28084ff09da121403580e509ae122c4bb8590808b0114276848500d60fcc56f85e101cb0d7c072882f212101ae12c85191b0e170c4bb806b015e19740e4855b0dd23262179c51b30550aa61d4851b0a0213fc28182f30552066c1b1835708c10aa625382f303ce11641e984bb10da53e402382870552561449f42a985e653e40f382870a0613fc280851b0752129c16884390912116425d82a886af197c1ab448980fe035ca288353126e0df41af808f0156041c3b6879b090f147c0b142f387ae0ea2154c4a7033a1b742598d3d2bee0bcc1548088890b3dec776830904fe22da1ebc41f1ba50ea60c581e783ce06840cb851b034a12221abc1dd1bdd079e0c381850a360f5c2c481a309b20ea421c849104b2121c1ab84850986079a242c4c30909162628d82da8b0b3bb480b8f7b212e19bc42745658346107630a8da48753185420e83a9232114ee079951c8a631c9437887528a37140428bc0090ea1000e00195a289ef18f49cd44f189e2151c2a08b2289e32d3429f8b30883b3c8486c846b083912c68089503212112168bf90e102960f5c7628f4b21c215746384457a9523df2229cf2f29523aaa1fad1a7214e43847ed8dbb020e0eae07495d883cf3d1c76091a303ce31c21c9d1d123560e9c8fb40e586be24dc1be83f5297a10fc072869286f70eac7bd436389e2404219ac7b30782272217cd7210b290bce02b80371ae60f0426242d18d7254f215ad50709224b940f84293ade60a4c2a6854b19050a4e647854f197509ee96292c91a8d09a624585e1247d07b60f6801283bb18f422c94f926be09da080c10103b9086616282c301110766469852a83731b1c4b741b383da10da08fc0f327e103de20f85c8812f0cd4903407998020da45d1400d801a025c00480f726660a4c005961b023d003604b800d001206cc07b80792c36114c4e4873d05260ef20d9c00d00f205d620f864880f303dc04b8155001a0024a08811f0af606e428d835f0566106c4e4873d00f254ec0ba81030172576208fc09700a6003400485592dea216444d9333061600cc015818904d20024a0881d3294609645508a3f14da5ac452b40f7812e055400487130d9650ec9bf953b0c2e5362075c42324b5025e04b80bb0019025e0048531012e03dc00680eb282208642bd81b904c2037600984b0812f003405d8009001a03dc075809705a2003429894a3001250440e980f701d615ec0dc826701ba0d7a07bc0f7001a03e420f850f093103de0758009001a1b2c03c941103a614c42bd825901722a62075c00d0176003407a800901ee03ac11893da81d7002400680f502b214c4a0880f72a0a5e542b7835f03a6528c06e87f50a1e00146c3833f0cbe03ac10682f281ef0024298800d036650440e9811f02b203d40c4979503060764130856f282248f4b10850d01ee096400982f907260d8c5d18b850a6a2e5a12cc7272925076636593910a2e09ec1998689064906ce298800d031203d40c197950aae15bc0ec8009282206cc00a968b2a1506ce006853129460024a0881d306be037449b81071b0e06cc32f821d23a506ce01d82590fea0fd406e81b309061d9a0ecc531001a03d4287979481bb1fd47bb920b2122469c06e89ee83671c9cb8080a781be03ac7a54097856a03e42bd400d80121c4c04b800d0a625bd436b810f03b21ce2006c00d0a62002408f8097014e)))) (q (q (ReplayFast.packedGroup 6 0x178602394dc8bbb011ca7345d9808e21922ebc0470c511746023869c8723011c1c84599826a1662114c643045116be2d78ae2886700bc01a843311090d4636085cd06a2621227fc4ff0b931b0432097da8b6f53b42974359808e0d622d7ca9308ea2a9218dc0470635114e1b68452871319441c440dd858a0372199c4ab0665086e09b821a8787191c2d7409b81360f0a2d9c56f2aa507fe32b81fe85230dac14845af87064a9224ac06d00e612522d6c54f0a962622133cacb070a29ca054c0a904cd13066b984c08427084c660426784ce2b122d3c015001909e613997ef04f10fce93d83f28b47151c2a08c8e8b37469c8d08f4b23363434853444f99fa14fc65843c3889e0f0a0c0c18109e22d042a68b5889af135ca12427184ba09c4314459989c6015c6c144d78d021a1c27244d392820e1406642e189ae134a001c04b0f4a1ea43c880030ec9025e04b846508d23daa15ac2b505c11646b8182c98bc60b222c7c56b0be10dee2d9865a819b03341bd41c983925ef22c6c4a9098107262ab81c9287d073e31e81ce8b1754342c4c8950ea516162e28cee8503109c3178830825b170c1404117825a045a2aac5e50e050be631582f88a63179c1ed8d7e8a5b14b42a6854b190114b6646854f1971149ec3c854b0a9a2c8228dc6a10d522eaa140d2e50501146628785768a2f195cbb544ff90d25d4227cd8372f190e2611d83890e650f9ea328d8a85030a0469341ff83fe1794b81431384760e0c18941e9a48e50340f483e688fb1afc94e43e38fc202da108c6af0df9053e31686a10b9a1b04c488da910fe21f4422882b10525d642d686612ea21b8c10883e308fa053a252c87f1056211436285ad08ca605a251c657040a17021f3c63d1349037632b80dc86a35bdc69942e98b9a1b042c1870f0d4a0cbc1658c15071a5ba443584a3094a1f743e8835105d208fc11e83e6871b1a94ab5429187060a421b2c4ab284505ee1c682d502f60d94368936489ab17346d444c58d42624443f887d108a20a42e6884d09961b8a261c7150952161a25cc6cd0d5e559a259c549192d007e1c1801e878f616491f83c68427084c10e915686cb1ac4a2a82d51b0a0d920f6c48b03da32821b1c36309630dac1b78a52815339340544287849e0a1a244c4bf0832509a1d2d5fb005e59221a9c62d18c909ae1a990f304d6438a0f2cb65230e0e948c841d583ca075217dc5d505f511ce9b1948a88af18c43538b5488a71aa4165867a887b0b9ca3843cd8d1e12f216dc63d04164be422f8249048a282a066c0cd05b50c7e104831e87471af4ab0439385960da4430437f870a29e21bdc0cd1a2d0d8e53e836914cd0d7e122803686b3531c604435386a60e8c1d090d086a743941d690d486671ac4a1143098b6e269a119c23328cd0b6e639847319590ace01696d701a10a7e1cb831e84fb30841c28d1684671f7c3e9939c83fb07f418f421b8dba181a103c53f153d078e1c18a4a83c30e64aa140f1817a06d4bc340eb870a0e1c51d40dd8192512205bc383303d02be2ef8d7e81532a342398a9e802b011c1bf80148073596ca578d4c802b14043a98207002a00e4054930d2822099412f861b01d6027c06e40a9802a00e409385010a06001498b8753040e02bc154885b04ce02a48e540af802a00e409385010ea6129c103937d05525eaa054c32f14b900e62808bfb0a02140c00a8005262e1d4c27f8207015202bc0c2816b0552216c10d8185030e391405b8711096600e205bc18503465e12057c501002a00143a982b906ce13b405b81b501e2066c1b180cd039202bc25986bf10e248c2078c015016e062428087530a0613fc07884d709b61b6407584b91bde097c009861e81e313fc2818015016e03ec1998501000a4c5c2538d3d141a35dc09b84eb03da122c2c840b7802a09940c540a98a0613fc1038015016e061c0c2816b04fa12ec1e9821b0a0213fc00a8503255e13d421c8753040e03c426b84db0db2096405440f1840e03c205bd7c10a06129c28084ff040e00541b380b701f606241998c2d08b253e495783d309ea078c028829f033608ac1198691022e07540f042338b7a25320f1c50109fe005428192af09ea1d4c10384c90466135c26d86d909720acc0f18dee8467081ca7c828708b20f4c25d80f190da129c69e893e816f14043a9850309fe0ae4154885b01ca03c4119829f06664b9416d86d92ffe16f4ad980b685b7003c6809221216636a428f8ce6854b0a9492b412782b24b1a066c127019a11ec62442b588d2119479342b39ef6483c90c84670b090aa6154894e84fb061c22c42298c5a4b3c4ff4207aa3e00520eec62d2cea27fa054c1ab030e0dec229827d015106062788b24824f1204066410d86f20c0a080d82315c902a622b8eee81471e943d38791268e52dc09340458216568a00ac047002900e61e69218802b011400a851b01520ad40c48039030e00141c994a306b234e201cc015030e0b6a00ac50103ba05540548d6f09b6135402980390566061408680a30a4e12dc30d80a5040e0052051c4ff008a028c2fa85eb00fe08a42e0860d0c3a4ebc08040a38d72255c262984f0302166c0518100856714040ee80a900720ad46b784d50a360114294818b2f2a01fc47894510c6a489417e830880730ad428081dd015235bc26a80530a36) (ReplayFast.packedGroup 6 0x46a427e8045235215bc8d3801920ce46ac0299595214e147c7ed8107024255fc01884b703b700648338111234e46ac70b84bd1d8a06248c381db14b61af40698d4483b70dbcc158abc8243066c7a580a7012211a4a5080c0808b01147ed411f851e455c187841c808b13b42bc804509da006483380530aae15d441391ad081e048426495e909e6429c40f8819061606543df8787061e46448ab82150236005c0fa953904fe047c7a54121a35a103c8d5801920ce155caca90a726ee041c28f95e90f0a132c3cd91a1082604840cd816301223d2a090d4d72afd01168bf804526ee429c0ed812105c606148c341ed894e12220edc4ed0af10116276857922fe011476285570f1e2004b4b91ad0f161ed4276857501ea00648338151084236444bb822f22ae0c9489540458aae1e3c40096970f0e1e9c3c587b50032419c02281db00ca038406c84f321c23d2c264819b074a132c8d041dba35a0064833855703764384210815101fa36444bb822f22ae44ac1729476808b13b42ba4019808a3f6c8d580190aea04f40ed90a70216046c3c788150032469c2ab81590a3e578472084bd0992134421c843b1d8a46848cd80f5194209a40f641db9fb646ac00c91a730fe3d2c09e8105018e0276a60965e8033155c2b791a92356050c266809d2336101c0ed90a72b5200644808441018f060c762409d813a0f0409192992fee592204ec56f2352155c8d08401018e3f6a022d0e10aae15e42bd804502ea3d2c7ed809d020a57640708ec5030e07940d295fa835720747ed4175a356036ca818fda808b429c08590e12356147c0228ec51ac2023c18b4045a356429c28f90e10246385c02281752452022c55c800d0625022e0d681ab2b660a9c15585dc808b04fc2ab8e1709920114a4b94ab0f261e647a5808b0f3a1f940b28553070a5a1c8c882a70556177407b44bd86aa023c21f94a501550fd67ed80a307ea3d2c25e94a31d8912f605191ab2352159c1fa8f4b029a0384136843f0c2e469a1fac4bf235246ac0da85790ace053406d835d2bb21e94008936107ea03048d3846b083253848d08ec52bae0f0413684a70872509a051d1a91fb612f47a580db014512f60d082e7a0ce133431d40a3a35246ac0b680a31fb6061c8c38567036a381416f82e7225615e4137872d2f59028e8d591a90ace05340da8ec501c206ec3d39347097a15e40518f4b2cb610e424840a38f52206c0d09067102613348d080a308720f5225ed1a9029a46ac2b380e103761e9c9a391a70816597c3db8f4b034237aa03ac15b00ea038406d86ab1d8a3d2c1168187034244ac7ed9187087a419a03ac41f23561174833830b034246447a5855d0d5a1e949b0830f22ae580c147808d1d8a03e403a820d09791ab61be81ba8d5703a406d91a7003a3d2a281c0d7019d0df60a28fda86bb15742224325839654dc7ed42dd848e0dd4b41923502da05e4242413182621b7428184e4845713343db41cd899a41ba093c22b06ea0b74a96816d25f602ec09394990325049e11582dd048e0dd4a96816d25f60d7441c81cd03a202ec0c9837d024e543c192422b86ea091c41c92fb045602ec35581c3098e364c1ec84588d570dd4a1042dd848e0dd405d82dd29351a7600286008d3323a4483854d11dd1a5e21f95a48d274d142944691a7061e9a25ed3610ed6359c05f44b98a0e0032208c6e706620eda1efc053277d0d6625388fb0dbe216c35883df06b2240c25e43df8dbe216c47d84a70c321ac49a184bd08224a641ef84b9061e5c120f5c38303d602da1f1c36b04761da43368671145e0f8a33dc005173119be35398908cd3216c1ee93fa8ccf5d84688465f8c5e5cba329c1d704a50e566db8ddd1b3d0ca628381c106510d8635086bf10c5053e5418361029e3164a898c4b0a9a30e21b0c65f24a60e5462c87cd2e1a0d821e8c6592f310e565c3925318ae1aa41b78c4d072a2f9c1b082cb070a5a9422486c510a63144a7685c318a60f4461c4395a5822a0a1b0cbe7162a257c62b8361189e3594629436198ae2c545f3836118aa0e543298df3170d194e62a8be718ae0dac37785c318a6191c6d44395872a2c521b0cb1506c20e5615d8c5286c30e541b5836106560ce4b568b86872b0dac2e18c532ce6214c1bbc7dd0eb61e8c05b43618d5e30241b08c5909be18b46294361801a314a0a7c14f18aa1d1c629800d24c1053e2ac8361029e5b8c5f3436186c2194c5f34361872a0d841bb941e8ca7494c0a7c14f2e1a2c520a7cc5706d61b7c4b1895f1872194cbcc865518a2314c3a98557029d197e0028c528cbb1b3c358865b894e1742328c5810baa211a326c3812485016620583ff080a46a48d0919b00b21782262c6c10989192e914817330ae0d7e124835e8c93114422585d68c77050caef461dac52477a189d11b0c3a446c1e4854b15290126148804906250ca6433869b0dba04dc1cb97fb1b02080c194463586d60dbc5be4629870a2822305c5830c9a182a311ccab05762cba30fc4a72f1518761e48a968c2f03cc9d742e18a9a2a8a023c04705c109c602382708447011c11143a3808e0e8a30ac0472c59016e023805a8c23011c48d460d808e1ef2303c047195117d6023973a8be7011ca2045f1808e49c214cc0470531045602381148bd3011ca2345e7808e340a2f2c04728a9)) (q (ReplayFast.packedGroup 6 0x1348d54063807a46a401790670076018c26891a100ae10546d54063817a011401e91a900c6107c20d84150b35018e01d8dab008a00bc83390a70216015c8d0846b00c61e5c09540638efe1ff4b179601023a3b148d380f3233501167ed81971e9601148d38469014e00f48d4802f20ce00ec09e81051562468402b84152bea3b14a43962e808b06648c881971e9600f48d48159005e419c01d80fd083e2b7c13180892342455c15684d1051e4adc476403d808a429c0de803c808b00bc83384cd02160a0c0638792807b06648c881971e9600bc83384cd09da00ec7ed810513ba469c07e80450112098c1ef9157055a0a3c476403b88c200ec0b090a68077018c01e80cf00764384017807f20cd00ee01d8439007a052c0908ec5016a569203fc32b010601fc038808700323f6c41786b10a020cd41e382c91105048605d803a819f00f419591a9019e419c09080c70f4d048601790e1235604844ad40cfa352031c01e810b0f260492063c78726ee3f6a045d60d1fb500ee0458ec5007a00ec870814b00fe021c00c91ab0926469c6dd8696811700f401d90e10296057403180872356157428f8693003227344e88c5b041a021c99f8c89234e11dc238964e807700f4017805920ce04943c987870f3a00ec7628189230e35547ed403b80b2057401d91aa80eb3f6c171947080c7468406390a700c6438401e802f20ce042c04580cf1d8a46ac3c9879d0a3e01d40cf9191031205941a29186819f00f48d0806321c2031c853802f20ce05048d5808f2ead022e017812520cd018e063803d0296429c03191a100fe021c00c91ab01163d2c0a38493234d022e0678ec5018e429c047803d02964684045975720cd022e01e81b50656022a067c1b5007a0cac22e9067019e46ac01e814b018e429c8d080db028e469c079819d2335051e0a393632c01067601e814b041a157402740c7807a46840b090670282031c8338183032e3b147a5846b09a219e20b0c03d065600bc2b24063a34200f41958063005e05842b290a682c300bc870803d029646ac21c832b041a04842ae802f21c256940dd8ec50f561ffc027919b01e658548d3404f809e00fc1fe964e824300bc87080db019f3d2c045c1a70839018e8d58439234200f470b90670282018c87080c7214e1574ad2892b1d8a03a404591a6818f419c870803d02820cac0638f4b034a1072063d1ab06ba1a447ed4063807a419c0a091a100c63d2c06790a709a211ac09487970efe58bc06340cf80c646ac8d080759e96024401e906702825d5a031c03d20ce05048d584392342065c85384d1021604a43c987990f3a1f9402691a700763b14079919b2bd63f6a01dd0a7011e00ea026d65908ca468201ed17f00c6438403a8121234e03a411a80cf045a44ac01e807f010e020c6b89157009a08348d58dbb06fa593a0a3c8c92355048603a808700325452079c01929c1033e8d68019081a10248d394e1233501d68bf8063031601d40d18460816b15748d5407580c6438476280e1045a44ac01e807f010e020c6b891570396013411a91ad041a464403a8f4b08ba419c0d090a7016a46a4079837d019d03ce20484032336035e8d083c109b258a2067c0751e9603848ab804d00321d5c182964f0ed610e42b181f9234e0f541e240b5829a103c2b0964e80ef1334094407581c2455c04696030efa1eeca9c406380fe021c0418d7122ae018c0cb818303323d2c05a8ec480c701640179067214e018c0c48fdb1d8a46ac09e808f0a3e058c3cf8795291d018e0179067045a44ac8c3843d1fb501660179067020a3f6a022cfdb07f6107c20c84132352466c8d08149077e11ac26587fa8077121c853402f9fb600ec0a880191c2e252c18e8f4b005e0674b7c955101ae03d418591a71d8a45fc0a391ab06320c54b2f82130ee201643b2402f8032252c7a591911fb6006405e8045032a04dc8539333020e024403a9187068a0e84017816122fe018c3cf87a1061e1eec3bf9157055a01dc14792f12f4e150c5814075a14e02440838019037e062476291ab185e147c8d381630f3e1e843c4877326ee596c8d48439305901160a88019038e554407a91a71d8a30bc8d5402f868a0e840b0917f0f420c3c3bf960322ad00660178019235205247ed4019805e00641be90e0803307042b784fd008a46ac853851f005e04ec00c90670272040c088852903b5011603a804521c101d61be802e808b00bc8d5801920ce0a140c18fdb1e963b140a491a90ade30bc8d3402f8032419c02291a90242438401790a70af6033c0d180750839033e00c9067008a46a401790a702aa13f4a2e402f819e155c09090e101e606bc0178f4a819f01148d4801920ce07d42ab812121c203cc0d780cf1e9506be06d8473088903ce8d58045235207d428f812121c200648338557035e033c7a58091088a11ac3d291a10f3654bc0818162819f03cc067802b30065bd20d7c1af005f00648338045235204840ae81f52356147c0178155003a03cc0d380531c2e04cc0e98307061e0c44497822d0b7e0f1415981d90bc216941938cea83a7048420e402f834e1364b14802f2bb6275c20e41afa35601148d4851f02ba0484870801920ce155c7a581af0122111423587a523421e6c3b584d903a6058c2d483190616005c8ab821303f107d62bd8121808a) (q (ReplayFast.packedGroup 6 0x3c520adc06f00da01c4039874700d234fc02b8053133226744d085cd025600140048981122a0cfc19781cd20e5051e0a388b5028e26440ac9241130214f4a898988828f056402b805302b605940ce8543028e138ca8989b0828f05942a18009028d067645f92dd0a8622e20b2c9d32a2600f20adc15900ae014c29f8549136a1b54afb415982b605642a4819f24a605640ce815b02ca015c02889b50a66025a0b2d25302c9067e0ac815b033e04ac2a689ca833f05642a4815a833b056c2a68a3682b3494c0ac816587be13f446f874c82b305940ce815913a506760ad819d13da153c4d8419d82b601bc036807100e6058446d854f1171065e0b0868c82eb12a4a09802900e6509a0b2c55702b224620b0c05100a60704c10415b935a056c4c88161131204aca89868c82c326b4095854b1301056e4d6855702b215044c44159ac4205bc4614147937e4b744f0414180ae0144904846b1ee904f60da83b8825713f41ef402f80da01c413f82bb005d0496322981a8243543ca1284bf09c21ae4245411f83da15d208ecab91576175455b410ba9e6496a082c32f0d421b0c1b584490fd221ac20883b5076e13bc60a923101ce103cbbe40fd8b8e4fa41958b6e81e749245da40ef86d6225c1da867110221fa206bc6a50d4600145e740cf8d7a0b4c2e840c789f257ba05ec52b0a52186c34787388043335ca858747261e186c010979915c90086987861b2826028c05e8b81186230045f7832f0c5e11d4b869799161e5c2cbc682bb004102f6987861b2c420574051970d2f325c2c533832f0466519c0eb84970fce0ed415c94e9030e029205ac5c505f102c6122802d19ae5f3a055cdc11bd1029e6e08be28147544c1b1409d9b662e4a047c367073e5eb203fc07f011a2f7c995933a811b02340478bb6811b4acc5f092a716fe29940468bab2f1e2e843008afb0c5a0f8a046c549174101fe03f92a716fd022e320847b2f4a13a203fc07f24a62f7a03fc36b00fe022c26e407f811e2edc03f92b317c101fe53281c1011e2edc49689310c0200242bb846f00fe2e4429a945f052221fc57d88092f120234b3d407f811e01fc5db408faa262992046c3cb0075022e532855724a62fec3a640878a2212fa03fd25317be2e8403f854d17c101fe5d08933024e2dfc99587130c0218b400483e315f6196412185d714ca0704bc4803b089615da03bc21d0442198a03ac4a90bcd018e280800c807b494c01e40598dba4cbc10492250cae557c12783ef05e2368409a91c4807b2b2416e8a73158a001452e94f110ee125caf78a45007a5884b8697aa809b02c4143403d958a001452e82dd14e62b24a788877092e57bc522836d059600f4316815d28025c34133403d8d52001452e403b8d020f32017c2c7003100760b19635023500667ed8019235200ec870802f05cd00668d5803b21c2056400e80192aa200f42ad91a6808b03d4bca403d807643840ac801d003200f4aa891a6807b00ec870802f20ce00f48bf804500ea461a022c46f007643840179067030a06248538ec5011e0d5421f80ab0ee21e240d5403d807643840179067003a006401e81892c723b147ed80591e9604f404e403d88de007400c803b21c200f4543843f008a3b1201ec03b21c2007400c803d0322011607a9268807b00ec87081832e7d00ee01d94ff1fb600ec8d380451d8a03841be91ab087e09b201dd1ab0aba3f6c0228ec501c20df40dd87a7268e00f4853803b2352107c0da80190326013483380872a0101360228ec501c2589a022c01d294600ec8d480191e96011423491a7083e5452022cfdb23563d2c06d837d2d2100f601e8fdb020e02d4aec403d81c23b1400e80db1e960254281403b8ac20df401d84c90996468401e81bb0f4e1e1c7ed84ed07ea023201ec01d01d2036c8d383a51e9500ee276856100320074554801d003246ac1fa81672c7a429a00ec03d21c2007401d80a3214d00ee0228f4b00ee469c01e90e100c63b1401d9347003a46a402690670032212c21c83d52342133c2b0947480ef00748d4840b007a43842b580631d8a0384026822b20cd018e031801d235201346f5406380c61e64400801d235200f4870804d20ce04fc03b90a70b1e469c079919b2356101c2b384f280ef007403f4063809a419c4278fda80771e4c00e91a9007a43840269067027e01da00ec01d007a02d4870401d809a419c0228f4b0076018c8d3801d02b63f6cae4804d20ce3f6c082917f007a43843c987910f0e1e94ae59187011603847628187011b5834853408b809a419c01e85b921c1018e02690671fb6041401e83ab21c101367ed803d21c2013407480e1234e3b1407984bf007a438401d81550d55013602680451e9600f48708145034e00ec0dd841d0ac2158c0a991a9003a469a026c03d21c201147a581a1214e4c8c3d34045807a438402690a7008a068c0ba9066808b3f6c0318044810f036c0c391ab1d8a1574046961305ee466c23580d680c71e949b0804d214e1174833803d21c207940c38ec500c63532022c03d21c205140224083820a5aca03fc03d01464382026c03d21c23f6c0a2810712ea0132031c03d023e4642026c03d01164382022c35d235500f60179067007600f48d48159008a429c0318f4b00a203bc00e8adf0112469c8d0841b09a2466ca6a87ef105a) (ReplayFast.packedGroup 6 0x5afa050c75309ba0cbc1da950d04f9002e15c92a305a60a6c1a9800b187a1914066887f1056028433240cd8b3e00145c540a186a630f4ba385c31caa11e432292a317d6259c4b5829b04865ddc631896d0b9a1bbc31c84dd03921b4435780a12a82075c43e88810fa61d7412982e30656134c381978f0019002e15c92a305a60a6c1a9800b1316263c16d887f110220ac3ae82dd1caa11fc06682e307a2134a171c3b50772052c03b964e819b190c32080cd192a0e743e242dd8bee19942e1864129da325216dc59f0cf5002e16182b90c8a11d48d781dd10a614d43ad9891274a167c002808d177a2ec4298816f02f6002a169d2a324a6124415c8c671a2a3094be18c99235e18bc3878645084e214c16d8e4b05a621241b38343017e0e748f942db8b121d3a169d2532546309413f91e504ca0b2415091f3070a543468e40bfa546494c05f91e50536309468e8385072e47ca14dd2532f5a0dac0028c20817f09fc4a080cd09a65f0cbf1835306d620348eb823f05360a848b08f5b116e037c76a80bf04c21df489b87bb1aa50b2677388b71eed0b1e36d82b785b21742017c36b005d0ad69fd929909cd06de19681b7076d0ace32b8209244a088415b83ef019605d2155c6cf19890a9e2838576851b03a4146411f8c560bea055c4b5023d029e05580a68037006cadf428fa7961d82136d2531849000e25797d1000504d60028b72822b5f1408a818c811b1aa4350869d011901d611b8b07026a2c0c03a8545162101d60fd8237160e0a3c09a8b0324a62c3c03a8aeb09de0acc435407580ea07ee11b81fb160d08de11b81351606056413686bd2a9614341124237826a2c0c11b826d960a15245804237851e08dc58897e1161e028c575813516061b0c98794131602184c3138aff246621f44148c150b862c2c10a85d50a5e2c2406186b907b6168211bc1351606153c5804135854e04d458381fb055604d4583828f0dbe2c2c38c853709020bcc2978b010a8e62245884135851e2c2c09a86e50baa2c2458087190dbe1cc43a584fd277a153458296212f8208dc08f413596022c2c14786a11622129c15a84fd2f160f8436f84ff0a5e1f141f783ed0caa1b5497b87130c8a161c18d813506322bac35c81db2e3209b41b785c309ea5b3c31082f108ea02cc57f42b5851e0cbc2f38aea85671d6ca1782aba8262bfa147ca3b05562c0c14797c116090a3e586828f1622153458042ab961a0a3c58882ab0a8a2c1a155cb0d051e0aac5818b010a9e2c42155cc1f14750a9e9298b0e851f2c041478b07270e017458584b90e8e067a147c28f0a7e2c12147d513147507ee582853f160107560fd81d484bb0974a7c4287870a29ea141c1750bc109b632a8269ae32619ca4142678c8e08ec32842638a82153461e4259859a1af4a5d861484a31b741d142358aae349467c853d19b508ce0a89550845705bc4374221826e5d0a10ec62d06d60e0c14882bb04321fa442983b90ad25e3210cc36b06ed085631686a130020f94420884309fe1d6c42a9891075a34ca109c64106d613520fac0570bd107b615d8018819f08ec22940038006033a02cc00300b107a600181e8824f000c09341e780060ca20f2c0030c95076e001835e83b3000c21941d3800613020e6c0030b21071e00182c8837f000c1f341bd80060b6a0d7c003043106ae00181d8834f000cb73405b8006016a0d2c003098d067e001882682e3000c0b8419d800626ba0bfc00302fd065e001892e82f7000c6d54175800636820b2c0031b39058600181e682b7000c6c941598006369a0a3c003144d050600184b6827f000c6c6412b8006363a04bc0031b15022600192da80e7000c6c0407180060cea037c0031af101b6001883e80af000c6ba4053800635ca01bc003006d01460018088804f55ecaf640238c566092001c023004e000c028812b0a9a2602028c12b0006065c4d84027800613240cb85ad000701bc028806d00a2008c00189ad004e15b402b805309c615244e5406f892a000a036d41313d90146b86806d004e025c001802300a615cc3a387451a7e11bc02882512f31014646688ab07d2235c46888a306d61a84017c2bb0935009e01388590ab2228c01788cc804f009c011806f00da01c403998031396236c0b089ed0a9226b2013c02300de01b403880730382236a011c00300da01cc24c40038006008c013806f00da01c40398684804f009c01786992a26228a014c16d02f5009e028899c8047000c011402589fa0032011c0250046009c01480511a62216401788e8812f1b5c1c7809680a3015c0288258812f0b549b2406990a2606202ac5c32ce5000e0ac8d3f028e056c0018a19025600240ba89bb0a922762001c06f00da01c40ac814700e61d1c034805100ae056c0b28055033a11ac2349169028208540d2819f07be15c404b82b501b604fc1ae80030ba6173c30041a580ae13242a484cd034e48120cec06f00da01c40ac814700e61d1c034805100ae056c0b2819d08ca06942648549099a3da40d3c00d119a05844f041a580aa014402b8159028e056c037806d00e201cc3a38069033a119479d8f6d042a10340b28557033e0f7c2b882b501d204fc00181ba833f26fc2e689c2833b015c02a805102823cf42d58f6682cb0144029816508d6119478b416580ae0144029908308d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4894125824f05b23652095c3812f9d02c605881408243233c19788a482371b74a3e8322822b135c1894111af0229fa087c36f0e960042081cdb50b961cbc63c402b805600c436e859881f31b7495c40f58e920042077d2e507ba18dc981845f08425452076c6cb042103a62e096bb0b79000e38a800281c31c3c1c540db857603ba06cc6b90cd1034605d81bc819b0e5c15940c58e32028a060c42d2ab5026612281d48123129c098408382c2049a033c36905d10196387838c80a3193c252404f8a261454028404594fe0db457440338a8261ea00bc423025500467fa80112c3241e2008c0331fea005c87d801123ce053404c8083008a5a3c7ad4045802e43ec04c8ff50066249c8548011008a15f40d0803c808b004400b85790022005c25f94e1032500ce008801721f603a407080db23ca3b547ad97c9009d004600b90fb008a026404881bb1fea1e9c3c387a526c202640198083002e43ecaec960d002242a406096231eb50116074804523c900ce062801721f600cc8f38561026e00f2019c01721f6019c00b90fb006647942b180e900ca13648ef80c50992033401e801721f6068448f90a90f4e1e1cb068ff4819b020c00b90fb1eb624143d584448067005c87d8091008a00ca048c01721f6019e0a28ff48067005c87d803309b2477c06284c9007a055404891e880cb13648ef84db02aa132400b90fb1c5a019403383ff07fa47948ec85e1097647a42ae809105aa0b5c0a08114818b005cc0140918106005c87d81bb0f4a1eac9b087b90aa2147c85481a30342475c7ad8905018a100c14591eb012e461a041c0910106136406691df08d63d6c0d080d08107005c2bc8082819b033404884d923be11ac7ad94a30c2e0642066c0910106005c8f2857d08ca13648ef40918106005c2bc8017012257e40c640918106155c00b90fb1fea051404881a30342475c7ad80db08d211ac8f291df08260fdc22287a526c215e4aec80110326580c07c916104022fb2048c0830aae005c87d8ff52152041c04880cc81a3005c0c640cd9fea42a408380170106155c06890fa81073fd400b90fb0132020c8548107019a03461d591e4819b3fd4048c0452bb1020e041809102de0bd204cc017006643ea048c01721f600cc01e4083802e43ec09b808323ce158401e408389b2477c232846b23ca14ec7ad40459c5a039c07080db230e3b547ad804f2b66113422a8298806715748f44017808a479c7fa8149002e4794205855f006613242798819268e020c8548183050a3b547ad965f23d1020e8f38ff509924794205855f2bd1005e00b8233026e00ca00bc033008a054404190a9032a4a440c18ed523ce3fd40a484bf001e129c228844b07a610e40ad84e107e60834c3f85a904023d6c8b0965b0ee21e243dd811b002e07e2041c03323d2155c02291e71fea4ddc3c7800f102a0332019c04523ce565485480832afe00cc0888ff50122155c04c91e926ee1e3c40a8489019b10e47204099812201142ba4095857a0a3a048c083008a479c04891e50abe00f2048c23301075654854804503363d6c7fa810723ce0524048811b0f0a1e6c0414045808a070402291e9012a5654854851f0ade47942ab81511c5a55fc12c8103021e0444294850f019a47642f08311013246da066c51f080a10ec3f9409589fa01168f48045026e00f42ad85b323c901160a89595008a04e40cd8ff51eb642a408381910ab242a448c81d92c52477c07a80912e3e020cc1687a123ca1dfcb004045ab2a42a401580450266590c76a80331eb60254b17846b0c39025676a8f5b01b24f2c3bd404582660112041c1630a3e47a2027c09501da0344041860f23be033400c826f226e085c07694a305de03dc248804f23b1020e12180cd003203b413a94a305de476404191eb043e183c07b849123be013e8f38557038243ec073814d009d020e066801901da108411797df02f637242ab90fb0276039c1d981bb236e1e9c0a987871fea020c83c40cd81da098489b95b313aa09fc14e91eb05de183c8b091d923be072cb4f87af03ed003e25381208017124492992a300165c343a7800f019a07245fe93371861072692981c91a82151c65541c985720724440875d266e32b41b58385076a0ee41cb832b0ac61bb20e4c6330391033663985471885003e95192530572003c066887f110220ac3ae826517ca2fbc316812484cb09f4316812518920dac321838514261992066c00f2546494c15c80cd04ca09f663c8547188d09963169665000a36cc5c28b950e3a04941c282238cd619c4aba8850819b2fbca78800516e1003e9519253001e214c3ad80cd04463004a78813484474a8c29f85470a863074be08c10819b494c951800f10a61d6c11184811c96393c31780cd23e60994213884906860d248f290ad030a0aa2132c62f070a072465942238c5e190c32280bf1806072629b8942801f0ae4c0c88932ec2003a066c4811ca2494c13f82b905420a8c7bb82c9116e099411191e5084a0334429981906d602fa066c4811c9618bc3878805088e14dc05f8849068e42b40c182a8817f190c3228cb281430284646853d1901028629f85431971002e929858b001602845e0837924a612443a780be8143002c9518c21192e0ae4169829b06a6494caa088810eba02842c58d170a9a153c6728cc30a02) (ReplayFast.packedGroup 6 0x6ae9298c468347494c58e41a1a4a62a420cdd253172506569298ad2831b494c64f418ba4a62f3a071c0e326dd05de37986f90b190116929804514d105860bb816083070ce4447409985ae02620bdc021282213f430f9299097d05ae92985572d6e601427e8359020a02aa090c121191e14f46414073872e4b2c101807302d6032c92c416f99f200145dd41218a8614fc65d411182de0592075c0eb0221003e0908a6880072634be081830872003c6118002801f216c0074003931a060c92697c102f61a9c354807f00060564696417b931a4d5c43b849703162ffc0bd8cb083174d5c43b849710fe202429b8633131a59dc1e58a250d7a01fc5738a7b02ce49cc1b6815d07024f820c1d7c1131a504c547417ba4e6059c001838102ba01fc1b693e082e72234112402fa6a200ba0b2c60705b20b5c0d540698c8259ac034416182ea181a0a3c137019a0ad209dc6dd0cb504e61c2838703f5039e1e5846f2aaa20cc2fb409b82ce039c04d41338b8617340894121870a294a026c16b01960132089c5b7046d042e55e82e115d104163a580210ea503ce07984dd020a308c5734105800a03cc26e810508f62a82082d25315ca01fca78887f105603cc3a9862d2f1a042a079c10901e6041498040f381e6494c0898ae50c5a04145738121157629ec165836d0d520a1c4cf94012e5a2aba090c10530ea2b9a089cae506de0dd40084109a4a62b92082caa1004204140128578820b041455d802124a62b94316810928ae29ec1f1810b90b22932084c18500220dacb758a7a820b0084a088ad9017a5efc25a8173001a2abc55083f90af20f94906957f099a4222079c00500fd039e34d82d702260592021c659287a010a06cc2690bd5026e36e85f4804f5c3403a40038daa12d40014021804e1f343a287472e1a026c06c823714f2039c61a970b000a13f430f802117020f8407986a5065e13fc0f740e78f9a03643a38027013629e4316970d046e0aec002808d09fa187c1f080e706de031403f8b7706a207ba073c0050c8e0aecc48849b110211bc3ae92e7036a0eec4038a7a81b3009c3a280d915c25c3404d80d901ce18cc31881050e8e180401387130c2213f408486b928490426318836b179657bc9988132820b2c6c9de8b5a81cf009cb8680d91496009cb8680d903c6026c38996b50c22298a06cc09b004e1d143a380e707060aec08280d90c5a0864b5a87c910a601fc1e19707042607cc2e1971914c1036608287470e8a009c04d80e7021218ac317855701b25ac45e793bd1725036669580d918e904263a38745004e026c073810502125e342378a6701aa06d4973410990a61f74af78a66820b026c389861081cf1c4c308970d14725c341b480e729e221fc41e8a4d094e13f400784bf05a20f2caaa813881cf5c34527409bae1a009c3a287470136042c07381091472293ca7886a910fa1f4c414805f14822934450832f020a5d441c087c51491042607383830576191c084807f14ce0dac31686a10432036c24d8da90f921fa44298121114e01dc198813b00910426b5895ef0fc62204a788ae481cf155c30081e301ce2b84556810908b6298a084c1470c6218cc36186a106d606d40b0834f0fbe1f8c3e9882911021b9c38f817b05960cbc2fd82eb093e042427d853882f72e3c0f48bca82c3051c31986c30d420dac0ae8a63059628d42fd849d0a4214a41de8c5c828f5ad453140e796ce2be447e88f916720dac354832f08921b0c3f4886b08220ed41db8c152462039c10f840f0581042e04d970d004e00140f1810b0e8e001430085e701365c3401384a91496051c318815782b22b3a0a3c6a1153e0dac42f8ab882170014013874515c103ce60d979f16ed026e3e6802714f21d1c3a287cd004e5c3411b80f314f629f4529809b2f3e5d3c29740f38f9a009c0028a78813729ec53e8a7914de0854536402f831a062c04d84be804f1d1c013815702ba0e6c3e287cd005e1804350839b265a1b5cbc49799183e03cc0a38c0b1672333c1b598690d820d3c31986310fbe053c0858cca828f1a8424f87cf02c2051c2a48bfc82c31524595414786d6127c36186a130d20e0c2fd82cb0a922e7c0a38c4281e732e44ef8b4713b6305cc3483830c6618c40828c5d01e633b2085c82903d100be013839b265a1d146558cf7183e152466c402782ae0e6c99686d72f121d143a387c50f9a009c60f80050f8200bc2a48bb9169633ecb588c1a805f2e8c6578b2f2d623002013c15d03820e6c99697990c7e1b5cbc48c1f0c5a00342bb846f005e1a840bd85cd004e198442a88292ea20e841d78161021643fa0bdc62d0a5e61a45948b450a922cda017c62d030605ec5a48c19011a00ba0c1c62d17fe2cb41c180052d6a01fa0bdc549181a0f8c59d40278c5a009a0abc1c10736055a0b1c6470c8a2bba0b0c32b06ce0ebc135409b813609c2042c6cd0b7d02062f180850102195c28b81cd07d6081401b411b8c1a096207cc11b01f207f456f4155969614fc5974153983614fc600415189ba168c227414dad96049a0a2c7470972498209dc28d308d04e6567832f0d4253c443e88292ea22b3409d813915a904ee31686a10c860d8435f987d070e29d41268a4682730cbc3e283812d5e5c3452341338d42624456740a5a81e02ec05241318a0e4982066c0cd0442)) (q (ReplayFast.packedGroup 6 0x5004b968a9480ab01540bb8aa501220e1c51f824d05aa1c5c0b986110cba255c056417380aa05dc5528091070e28fc1268a9d05aa0a840628a9f152a131455086070625024602a8177154a0b5438b82a1018a2a7c1b08aa10cba2a5436388630d5208fa02ac2a1153e18b44578a6d01222a9401081df10b20e0451f8d652d6a086454d8a5710a601543774091953e29b411f8a9f054203141c28361154218b433e8a3f0aae1aa44cf92eb152a2a7438088fb03fe02441ac83ed034a056c28c4171865605c4368985a82e35bfca088275065e05ec0e68a6314c2295c10a8a5882cb05740b2413f87065ec2062c0c502e20dbc09f80c502e60d9c97f8a5a82e703141b3831925fe0dbc0b9854d14ad0c6606283672dd605c4062836725fe0dbc534406180c214d429b8bb082e705c4062413f818a0d9c09f40c5818a0c6425481590d7a05ca18cc0c5000a0dac60b836b018a001418c83230a823082191c319018a00141b598070a96302a18cc0c5000a0c641b58c32806700cc69b411b8e2a352c08d431986460c9418c80c506d63084193832919ea05644b84329820a1562193cbfd2e3e14fc60b432583be0e6c191c36b14f20c6600280c58c6a0dac1b780c51b820c645bc84b1004b00840129260818b0dac1b780c5063b15345b9431986d60dbc5b9836b06de14fc06242fb800a049a176c5c3051d0b763279334851f34d49ab41218242337c17682dd181a0a3c17d807f0a361804316966509be21fc59d882b0486048466f82ed05ba3034147862d09be2cec321838525d63344bbb8aae85f70bb41bc810500210bb616e8c0d06d60a3a05ec0210179048655781212a2632ea090c2ed0042137428e812085db156455742dda5822aba13ac0f30c0108fe0028a56847b305c1658bb483bf008499940438086077a0bbc021113503160628b76821f29ac0878bf102ee2fa42a08beb183e152c0a7417794d62f94be0814f021e153c5f8410f94d6043ca898be8821f043c5f2416f80424982087c53f17d6041e0108558813f4e442bc807505760064049c0fb0e09007638181770df9006e0b781e305be0dbc00d812706ea317c319801d012633e400883090d62027c9f18b4c813f078ca78887f10565abcb83832b0b8655142f2409380360dd408781e2803b006c12383750c99006e0f186a9183a007411c85ff0c0608ec5a68cf929e221fc43e882b1052006c67e832f2ea2027a00dc1e319f253c443e87d310fe20ac41e8c1d003a08ec5a6823d047e180c2ff823905960dbc35489e713d60b7404982ed05f6094c195832d04ea0c24008850104be32fc00c83a72802041c18c85c32da633bcb348cf32e3a128400d43198da2220a184c50f0e3509d618c81e30cc65b4c15c83b319de18e421b827704ea1bd40c490c285f7024c0f18cf929e221fc415801d0c0617fc11c836f03ae0bec0eb8cf9183a007411d831916990bb604981e319f253c443e87d310fe20ac60e801d04762d3430185ff04720b2c1b786a905da075c18483198b8653b421b858519e50c260f182fb8c42198c15c92bd18be12042878ce88127078c67c94f110fe20ac60e801d04762d3430185ff0472024c04fccf32eee2afa049c1e319f253c443e8c1d05961aa416e898d197e5c7424e889e803b078c00e887f29e233e200ecc1d0596078c1b786a905ba20ac04f81d719f218b4a78845310fa21dc3e9849704a60bb4af7834b065a041c5a6838104860bec679966b0126007204fcc1d03c60dbc354809f06961f8c440871d274a18cc677819d18bd027e4158c1d07020e0c5a6824319f20bec6798583013d0bee0f1862d05f64cba04fc1e329e221dc316824306de1aa416e86412cd610946498ac718be02ec47b82b9093611bc04f41838306612217dc6451925028e09f80a2814b258417d8369061102860508ce50966330a04cc645107a20ac2ca86612e8e075c23782b90149015e31e80bb08be116402b809902b50c5e09b9096816b25cc05a4315a4a61f02085d25302150276929809c82ab494c0aa4153a4a6054a188d253278d03d692980f4821f494c08740bfa4a602fa155d2530555035e92980d6814f494c05340a3a4a6028a187d2530c450c2e9299808825b494c0964307a4a64d6a182d2532f850bf6929836285f7494cbd64101a4a6040203cd25300f1040e9298102815b494c0564061a4a6018217bd25305f90bd69298bfa85e7494cc0542f1a4a65ee2177d25318d50ba6929930885cf494c9e142e5a4a64ee2171d25327910b86929870685bb494c9e042dba4a64eca16cd25319790416929810485a7494c69742d1a4a628ca164d25316950b069298afc8567494c59e42a9a4a63002151d25319090a869298aa2853b494c5d1429ba4a6293a14cd253195d0a3e9298cdc851b494c68a428ba4a6339a143d253181d0a169298b8084fb494c67d4271a4a6306a137d253178909ae9298d0e84d3494c68e4265a4a62ba2130d25314f909669298ada849f494c6a14237a4a6319a119d253193108969298b568443494c652421fa4a62b8210bd253165d084e9298cd28423494c61b420da4a634ea100d25319b107f69298caa83f7494c65941f9a4a631e20fbd2531a8107a69298c9083c7494c67f41d9a4a633da0ead25317c507369298a668397494c5d641c9a4a62ee20ded25317ad) (q (ReplayFast.packedGroup 6 0x222c0ec809b021208fc38582010b8601bc02a80130baa04040ca94ed25ca0a6c0d0823b050101be056806f040e020c0e64207847e17e430282010b86160c12c94ed05360e241a082df05f90806056823f0402081c0e6980705cd081e11f88891052026c48481088403222441480ad0136042411f860d121207320ecc23f0c9e015208fc2d5111220a411f809b02121afc0808c15039a0b3c1b8811e8137076436885d90d12026c00941f78a8e015204dc06f03b2026c09541d980de042a0bcc23f07020e14a2d8260823f047c0ca40a386ce028a07fc6a10d5201fa049c0930e0a03fc2bf41778026191c11f827500aa1a8423d82bb02db031424d4157818a27f20a0c0c525d504fe083813e81af1a8406b40db8706036a03cc0c500f10306062866e814303144ff40918956030202ec6d100e20c8202dc68900b5004e0488013183e0172048c09100ba041c009405d80aa017428e80a102f20284009817b155a152402e40a180260284c18805d0a3a15640fb40a18026008402e81410042307c048c05d0a3a07da009c0a10122004c09fc99b05e9004e0ab805d02da004c2a08bdc8027076402e80a1012204fc300815702da14cc09b81a90d426124264817718660db4165943310fa21dc3e98497273a080419781d7019a0bac3f695e11a4641d469495ab27ce004a0bbc54100b905b602e8d170a9a325a07ac0c501e9055e05084a705be04fcc248091099204dc1ca8250827f26340504091807a081c02ec05d02ae5f043068a63027e2b8c04883411a0902460ec86a9018a29e41bf82cb2d4a1afc30094130e0202442a38358827f07643068a632e1a1f34a098a4b14f204fc546415780ba1b7455c8c1f02ae33e41cd899b05e1055e60f8ce50a8e323202ec15702ee0174672816d182e1f3411a416d82ae0764062817702ba017467282a510ee125c1a797670469017665c816d043e0ce402e852d19f1087e0ec80c50c0204143508011043e21dc11e8373182d05b60ec80c519722ed4354821f10ee08f460b816d1571087e0ec93a50e3a33b4319822682ef055c65c80a103b203140bb8877274a33b40ce8c5d0c6648cc38e86010d52143c5da86b305fe167425f4177a45e08f460b817728c6087c67c423d892e08f467c854f191908f61a081d9018a077c010839900222d1c05b8379047902860ab80a0854b07649d28a1119da089e0ce8c5c82af055c113428d8dae0a32113d5131559055ea898227249a2b8c0ec80c506fe29e44cf8a6309862b5cace8156844f1b5c113828d80423462113c7cd007a150c04842018aae1c6c0ec80c5002215045b495ef0401087e36397b3168d08061bc8bdc83fb0e040ef41f78a5a5bc4656407383820e5c03941d9843e076410081fd0a9a14fc0fb817b0519087e10f97c1040308040fb8227051a077c1cd821e844f155c11342018402153c0fe4227840207f42a1828c8437152c5f94073859a086c09b86dd259601cc1138337036213ac27280c915bd0a86240847b0355071e36894ed063e5cac9d881c6852713f41894265820a006204ec09d06d2043a11fc06f04c9085636d85ba83672b9c08281c13006544c14940ed818a0042056c78100de02b413240838c1a042a037d70d043e0ba404186cb047e1abc10a80210972006407681b328ca53cc03780970afd085601e823f042a20acb8682e9043e015423d85f70b860a6c323981925ca068211fd70d05d20854415821f0536191c0ca862b0cca08fc010803d08f6015211fc21f2e1a0a6c10a87cb05d220ac323862b0cc6170c5e9823f04b1020eb8682e9042a20ac10f829b0c8e0424041956d0329020eb868105042a1f2c10f829b0106170c080823fae3219540f983c326260982041d70d02120854415829b043e5c1c31781a101060854415970d05d2087c2fb8105003253cc08488450caa0a9402a825924b617242338f7c81075c3414d821f0106492413096b1039908563f0970d0536087c3e68261000a57bc0e6411d8732077a055c17b09fa085434f86b10d7209d408280ab02f2042c17780c50e3a21fc415811d1526357456a411d84ea1b942a6811c842b13f4a124179957205062a68ae282570114054c31104c9011602a80450152504c1e440a981520bec02240cf818a6242054ca7f1566011402a9413157e0014534862d2a8221f438482cb0d52127cb8e8add10ee125c43f819d15aa57bc04c976114a1011602a80a9025616bc2a48abf249a01540028a690d52152455f862d0c8a29fc0229541059621fc415866505725884987814102ba184c30d80cf280229441c08cf082e718b43918a1c825702a4056c54f00a902a655980550a9a2a9c98784350c36189cb10815d0c5a00140a0817914b229bc35480cf05960db4a00812b1481015602a803d01522a540568545154902b605686b1012205cc25485e4815b015454f803d020a02e2054ca9f015a024402a803d054205cc10a9413113a2a040548a3f0a6e358a10ac2a101222a7c5528643042a2a844ab8301153508560b982a1153e18b4056809100aa00f436786b10a0254fc00e82ed150105ce04887cd00aa1212056c09105421a9c3548a9b059e295a048ca6d00aa00f445988af0542024451f821d153d0246048970d1549024654f8a6d070a0a84062862d00aa00f42a08a97000a295c354899f0596) (ReplayFast.packedGroup 6 0x49c007801d00fe023c02f831d1705017e01186a7024e003c00e86b10086017c15c8093174a19140b6800308de026e0e0857681270ea40ae96d90005023e0ea854d053901fe38d8011011e029c06285410391017e28785010e36004405180a4808702ec1e780d1048a0924a7c81d30322064c0b485b2803b1ac40ce80bb0d96018c021801d04e6073c11687028087508403186cb0e26049c35880bb0c7a03ec02181910b1a17cc0cc98428047067402f802328262eca02fc19d177a017c5d9853f1735017e00784a92496615c0b04023833a2e6c007850f000605bc2a68bd0801f0674093807f0046062c5bd800f17a2017c5de806f83be0e6c001405f831601fc0078bd1020a248c490821d10b22bd2011c19d00fe035c09385d50c5601bc02f802303ae16544108855012601fc08280110146029c09c8a228127049c05d863d2896041415c80111a8e029a037c62b00fe17540ce80d7024e02ec31e8367020a01bc9fb85950796075c22f8459085e13dc212846f05c60ae42fb88530eb61c74142829d0392099c17988590a9a0752037c3670c56175441b8821245e215443e871d050a5c1c17988590c520752011c62b00fe17540ce80d70176017c0eb83030b2a208442a802308de503c22c820b26be0ae4b8c8d332e8e2e72011c07f0baa18ac0eb85951042215418182f9004617dc31f864705720364bce971915ed017e2ea80bb04e65e5c0be82b901cd016e181988c80ab090c91294ed0b6a037450b953080a306f42e2818a809306b4001403d845e17ba015cbf51646260c4c3821c8043043c4ac8c3d12ba0874589401d8c7a02ec13c93988007004c00e80030f9a0e44095401d80de0314082801106ea000e001801d007a00840fb8a7e8043000c013800300de00ac52994f110fe20ac00e803d057618b40928054803b01bc015800314a653c443b922f10fa20a400e8a7b0042305409997b32f3e07f453f402180061afc3618a7f02f629ba00ec50f00de00ac0018a5329e222043ae887f105618b4062802114fe00741c3978d308e11bc4fa401d8006008453f86d100de00ac52994f10c5a01d40288a752cd214bc00e85c3009100763578003003a29c42a5942514dd0146001802114fe00ac5298051000601d40108a7f0c8601bc0158a53018a14bc089922503fe170c20b862108de02c2028c06f29e218b42e2804980a20152022c27f00890086010809e808b024c0f6402b800a004a001c0490056017c00182928057011404a809b0092017c0228003015618f405d83650626045436e813b27f6129c945802b0636034c16b83d92532069c0ed805b015a195c1bd40ab8092017c001805501560c4a058c1a50aed02b62478313020a01c4155409b8092011408286950a1e227a024c04900bf0114001806f004200f402f88bb117a004c10e970d14850256358810480bf01140108094808b01140019333070201bc062801106f22164056805f1472004c037862d07c6015202fc003008a216403780c500220de402f9333070202b438486a90596026c520849f0026624443e971d03dd026e04d806e815b01bc52d8a4301375ad4041c62d0025017e03780c500220de402288590006017ca1d8381010601140bd8095807a14fc02a405f808a05ec01e88590006017a041c17b00de296c5218a352d6a0bdc318819d156d017e02a873102ee14fc5214045808a0124009806f001e09d436893e530b6143c0cf4045809201bc062801100062afc02f853515260de453480550d52004c31694f1008a21fc9de8ad50132170c2ea86b704e9017e0018abf11b22374024806f018a00441bc8a6900be0b2c55984fd0106057c90e806f018a50cc440875d10fa1f4c354801106f2155c2bc81710aea06d40c480130386071417591d107763bb40cb8149057a0afc07192210bb65de2041c011216206142bc405f8a920152024c0030909003e062838506c1000e1a0806f018a000c35482cb002618b4a788877092e57bc007804901d62944a00836101350126007806f0006004ca788877092e04ac0b380b102ba0e04a33400fae1a000c037801329e221dc24b95ef10fa1f4c02f88810eba21fc41588090c5a0b2c35480c51142003ca00834b02ba180c30480bd007a06dc0249229147901263168537090260641478443088e0afc041400f80de53c443b84972bde21f43e9887f105618b416586a9018a0e040ef803d00aa0494c1383a70b86094c0eb800f147a14dc0b983cb1eca1694523400f8572079495e40038026000c002828d068201bc0628a69001e02b41b0888701e61f743ad816510f5000e024806f007a14dc00288a7114a295410e976d085e505c51c8a5f00aa0f2c23785f10c8a38d4001892914d1012604a806f018a27fc43b922f0092001451c811d015b01bc3168341018a29a400792c50cd619dc36394012e5a2962024c06f018a27fc43b849710fe1f2c316867d069e01240ae80bd11b1025603780c513fe21fc41587cb0c5a00f404a978d009211bc24094171159026e0b280f2812b00f404a8545000a28e4b868a68812b00f403780c5012a18341bc8a410022046c0c181e10209025651c970d03ee29a2041c409012901be11f809b02121afc0ec806f02f24b0a037c01300de0984041824d023d020e14d806f04c202b411f809b0212551c4ab819480df)))) (q (q (ReplayFast.packedGroup 6 0x6428e84f12bde00ca027c045009e015c231854303f5015e0368045009e155c38d8103004212042ab84912431013e02280bf008a09a402b8c1f008a015ca8981e308c6127c03086e10422008418382bb009e16042c1866d0ce60b4c10686db000a0754b588393049e1f242ef92b5015e07ccb98404f8476544c0f1862f04821f84af7804e80c3001402b804504d2544c0f1821103aa018c0ae806104fe544c0f182d1019a079c1068067049d018e1cb82692a26078c0e0973500c3118c2a481fa80af01141348057008a05ac0854057808a02a2027c00503a901160018045009e0084028839b0bda5c343e2863f00ae08cc11095130552085c11d870f0c5e00f4187806880af1f1402b8061050e544c29e827080c3109c3e2862f0a860acc1098583141d015e213862f04da1d7c112826b0e1e08ec2c183e50c165ce4424880f10a2210423691af051216c2027c13f000500f6213842903d100860018013007a00840fc804f029e5b8c087978f03460aec32380050336027416580d501e207aa027c021009e08dc2a181aa809f008401e806f03f1011601280028043000c031800300ae008401e804518d2013c088853d18bd015e0a78045007a008400197c10206013c36780c50d6214042539429172a50cc43b84972bde051c58f40458006015c01e8021002601140028b952cca21dc24b95ef163e21f416586a9009e1ac400480032a26317c38484c9093e5c745ed8c6e808b004c316804f0006008401e951318be1c24098814f093e143c0028045172a2c7c35482cb2cca090c624887f10fa1914415971d2eee31ba027c003004200f4a898c5f1892008401e8c77009e0e0c35080c50106217a027c021007a2c7c0278c6900ae008401e804f18d2544c62f849f18ee1b0c264839700c201ac6374061804200f463b86a10e12160c030886b00fe2e54165832f1a46019433f8c6d0b861f5435c86532a5101fe010803d059a03f40ac8c6c80c3008401e8c770d421d6c0678012809f008401e8061009e053a030c021007a03341158c490a7e317a010c01300061f34030802507a20082030d51307a201fc0678877092e1f340878005004a0184af78b190a7e2c5a03fc7cd021e1aa41948005028a01865768061121e242c148405fa44a5af43589342807b006401e4057983e053a01ec03d00ae053c2a5854f1875015e02b805e80d74894aeb808700a9017e087838500d6053c03f808100d6053c087805f0e6215042a38003010a31049748887089208ac5c4837901e90216087805f019a311461d8b130c1a11f44728b84810301ac4c6814e80ff098c62d806daf82000a035c54f0a8a30f2031d2c1021d017e02f82370a8e06aa02fc057029e153c0d54057983e000a029c7130cb217a2028c2a10609013e2a18c48808f1c6c008404381fe1c7201ed513000500d6b868b40806302ec05983b103a500be1948002805b09f40018299020e14fc26e40238a92048200cc24725e6000a007c0bb001e1ac402f8019005a008c1e58459005e4e8438d951f0df900be04b80871af9008e01680190572010c1b38127004618ac01785c307ae0a140ea83851a8e09ec42a866b1042164a017c00f003200bc16182c5009e00b402f86b10e061bf438d8031067a056a018c019005a017c007802f05860b1402786b10dfa1c6c38180bb08b20f640368576805f006402f800f0d6202ec31e9465005e00c4004817f281e1164bfc886d085a0a0a017c02d00320ae40218367024e008c2e181bf281e10946a7802e8063003c00c946529e600b402f86b10e061bf4118806d0e36056c2bb402d8086006412b82b900be0d9c093800f00461ac431e8063005a53cc25f83cb131a058c31580310cc62154429885110861d6c3e393a5050a0b0414e81cb00a60f0cc37820e8063170c2e28703018606f42978af706560e0c0ab402f8c5616041eb8663050a0b040708850805b010c00c800f00c61c4c12f86b10cb217a421896d703a50066017805f00860d9c011862b001e067405d863d0032090c0ff865704ee07c4a6781d7021a00d40168031094616f404085c3007a0f2c22b859710422154023871310da35240ea40478cba0fc201ec0bb00d619740744019805e017c0218367001e008c358819d017618f401e810d00320c3422f806b2b1e170468d81d1008e4fea00cc1d70d620f2c22b82c105760064004805100a6170cb8180850c321974aeb40538c56165c419970680a3533c6838554807b1ac405d84f711ee0ec405983d30c4a076c02982c6805f017c00786b1017600bc27b88f7076202cc1e9862503b6014c15b402f80be010c093800f00461ac40ce80bb0c7a075c086825b007a00bc186845f08b210bc0358425086210b423781750ba21974256805100121c0c19e80570e3601fc1cc82ae80ff01fc1799591016a2bda03fc62b0b025e3442988510eb6038406082848013002418440518d624f9437e85a712c100be1e983cb0086096c0ce810d03ae017c1b38127001e008c31586b1017618f422b81bd00a219042cb882110aa1984b83846f05e6505ca8497f910da0abc15881750bc20e5cb21802f0232074a01ec22f1c2a3c6c01e80890842116202fc6d1001d010ea09800f0d62049c02182b9003a008c05d805f16ee07245dd836b01820ea41c2888102ba1d7409e818e80bf) (ReplayFast.packedGroup 6 0x5042a68385180a307c2a38c12803f14bcc3e854d11c61c3465b401d818a0044c48887f10560004322801d2a2618b400d853f003e008c0b691af0cc611bc010814d0176067422c94f907960f6401596fd006234b4684850f013500c60ce96fd0b86031431685c508ae21e42978d1103ae1ac428783e3257a30245b1833d035d00ae062801d0022624400086450c5a21fc415866302da46bc010814d017618f4237845907a65424bfc886d0b8600bc10a81752bae197460f84dd16b25ac4613402380020044a89801d003614fc062989110fe18b415d802b0a6a00840ce802316b2342404c85c50ccd008ea89801d003600ac29a8021033a18f405d82bb0572007c00080c50022624443f882b0c8a18b460f803104864af4181802f072e21cc15782ad0122542406480cb02ea11bc246862100ba5bf401140318a922cfa017c2432eed00ae15d80010022544c00e801b0a7e0314c48887f105619143168549005600840ce802f183e2cfc666824301321714bbb8cd4805f544c00e801b000203142a4871b008e332400a84d702460c5a015d513003a006c00080c5002262442a4842b10fe20ac3ed88090c8a18b423a81730cbe111c1e585c3116e565c23683e100562d646648d092ade1714688402b818a0044c48887f1056000432f85c3003a544c0158b3f199a35742e281b30a2e5bba015d83111f6041200fc0010022544c00e801b0a7e03145e3800f004214d42a48173175e0f2cc1884fd012a4fea008c0010022007400280c50a7e1aa434f80ff003e00a60078020803f18b429a854d0e422f1c43f850f101228742a483cb27f62eba008c6a900020074a89801b000a0234008802916ed004635386a9000a2ecc04686710cd61a7c32280c50c5a19f41c2880d2aea4b14304880310a2003c31c888b00421f6c23a8357116e11b42a783e111f62e9a000c0112a260074000801b0c860314316801f191262442a2887f18f620ac0d48bf500560e141cb80590282322a008d513003a000400d8643018a18b4008801f312221fc41592a3072e2fd41c2880d028208e49978c8a803f1aa40028b96802307042ab80c51646006415d83610062323c2378005054e2e5c354801080334b0409c4011818a6244440875d10fe20ac321862d25761b1c2a88b330f720aecbc698470f4a251c1da400180320004008801d003e21f40028ba50d521c249518c0305960e5c60f8c87093e5c740358ca6802f0e5c121946129da015410480dd002e04bc14f401fa9e200145d24019802200041cb8019038200ccb9a8049025e015401788870eb653c400f80a0806700440008243072e006432181c10c5a05740198853110e4cbc01781e7026e01cc08281b101da15e406481870a12141407c857b035e095447b80f6806703143ee875b29e2033c3388135070a0d32017c54b17e61e0c63f401f8a6a0084bba800e80334a8c000d2c1003a006459880110032155c00f82bb0c8e0314316823b04320e0c06d87c90fd2214c03b8297052a0ee4332866301be052c20681bb2c9e1e940008778803f00746014019aa2604e43218011038203143168019020a007c01782b90576009c406823925f20de457786a9280a05741de402f82720704062862d005e137c018846f054e086a018c6430c5a5e340b688510cd6553a017c6430382031431680270a4e0a9c237816d0446199200fd5130022006408281390c8607042ab80c50c5a008429a854b0e4221fc44088090f9620ac3ae8041003e08a40ee83b5077211bc206848300ee052c153964f052e23aa00fc0210a6a10a4062862d0e4221dc4119513027248bc96286750a4a05742a58011003204140e082bb16420a9c07281370c1e5a6a00cc0c502720d8431680190cfa2cb40988526803303141b08bff0262086a008c0c50c5a006400f85330e4221fc415802f004e191c15d9819002100be951801f0a82007400c8c02803f006400e801e804f4b0403a401f818a011c1ba8bf6802300440104019800a007400c8b990a822e9200cc01d018a167c1658877092e02dc00c8b310a822c9200cc0c5003a1c6c0238243018a167c43e88290d520e5c00f8541003232c4277832f2ea2321c0668ca680330e5c00c8243072e007c2a080270a7a321a013c015026e1b4435882b4803f03142cf887f10561aa43168c9b0c860e14997814119290076a8980c50e121f34002801d003e009c0128b9917ee1aa42cf82cb10fa21dc24b80b7164a0e74bc78c7d093e5c743e28c94804f0094644401f803a00143e69513018a007c0138877092e00945d88c13059602dc01a4027818a18b4a788043028a2ec200fc025027e00743e6862d0a92301c1f1970d16690076019847b0c8a00143e6801d0aae169c00f8021018a003c354859f0c4205b443e85c305720aec3e9802f0d961ac438180310656075c129802680675c343e6801f0042544c019401d803e0084002801d01d900ce008802a803f02e408286cb2f12120431680c50a6e1c8443f882b2f1a544c386850a803353b406e85e300e2071a008c0050aae031400c8011008e007600e810480330064002800f017618f429988e110fe20ac0ce862d003e01d429f978d00f611bc2e1825d08b200cc5fc83d90006171409f80c30a5d007e002800f0a662384316801f0066000c29e853f027e2c82019c877092e)) (q (ReplayFast.packedGroup 5 0x1cea00fd2c10551003e00080252a26307c00c400b8002002c2128899007a008402680530c7a02ec22f839707a605d40078169006e080c9658018801f00040058425113200f401081050c7a02ec22f83d9281e0014007819d003e56b4b6f96c3093204b490f8eef0aae0704859977f2241007e0008425113200f4010804d020a18f405d845f07a605d40ce92bf2d7a04b42f5801f21664884197852304f9007e0828001025a474c0ce85ea8017544c95180010056007c027800b05b500ae00680010032005c000812d020a06742f5843904fe02ec77780391efa18f400284a724c21b7447a8939005656ac9e6402b828e1a2495f40298d621b3c0a3400b8e1a003400b871b000201442489215094e132409b88f521224a64005804b028604a48ff82650f2e00fc20382bf057a4c6200fd261020a079c00f4023a546013a00fc001001a544c00cc2d903f6118c2a4801a802f007c00c8023005201340048017009a070432b80050afe123401586810d061a1c34486b10d72016cb888243257a07d40d78169022d00ae32b836503a6592412584a30d16192401d40098cae041400486b10d9a0ccc074820503a500a600f801900520414004805e8053008c00c802b00fa00a2015c1c1002e15fa011c01f0032003401592a3004500aeb8f891880530e5c02a402380020b6c027401f819a0066000800d000e1b8410b854f05665f042a682c8801b001c09f800d02de0004a89970d02aa0892003c007027e001c00f8c1f000206a400c82110a8e0aa200fc0072f820aec0028001003e1c6c01196b12d5a0cac9db81508047075414e854d0391007e60f8006803b0aec11d82e103f60834027801b04d20674045862b05a5001e0028001004600ac00e92c1003e07ec02780292e3e356c003401f87060b9418588870fba57bc00f829c8057008c00087cd2a2600340b7802f2a2600043e68045000a1b5c1cd802b005a5ac4007402f82a609b2015c005001e0e0c11d83330576191c00283692bde5ab4b8d832b0d360b5c500976902ea4f7c1ec9699264202ca011c35b003a0d04002800100460a7403c82a3037207ea011c35b003a001400080290222355c0114029868209fc18a801f05ba0754b58824e80470d6c00e80050002044416c8007870608ec38783410c8e029c134804f03aa215c00387e117860b4a00fc3830476222c443882b0fba29dc1a58028803b000496082a900024b04108854f050d00660008011a58209b2000c005018a0044c48887f1056000432295130c5a00742a792c1003e00bc00c83610a8e153401184df18321c3460240239682307c293401f8a9e191431692c1003e) (q (ReplayFast.packedGroup 3 0x2c16d40118002003c00880158002005400c971f2582054a00cc015000200842138007004e151c0114015802e001400080150a8e075200ac341000200542a3804e802b005c0078369008e0d0400480012e3e007400c81810017003c00a80290015005e007800500021f340229513001a17f4212842b03920a2c138847b018e014c1644009802e10940008899007a00842fe800500120a7400d81fb0f9a0aa4029940f042e11bc063401b8002109444c800f05c1002600b84251132003c000842b00120b8400d4009801e000400b8425113210ac145847b000a072401e80210bfa1f343698271018e0b2409f804d0012) (ReplayFast.packedGroup 2 0x9800300020014007800900220a7411080070f9a011400682a90bfa1094077818d0b8a27dc0298216800f0004008801f000200440fd800f0036001c10b8005053a0da400580468023002400780050002005c00a826f04d209ac362801106d2011c4b782250017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35139 : (runProg 6 (evenMask 217) (s35139,get4 s35139 0) p35139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h74 h78 h86 h91 h96 h103 h106 h110 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35139 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7150 u74 74),(R u1 Z4 1)⟩,⟨(R u91 Z952 91),Z4673,(R (R Z7814 u64 64) u110 110),(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),(R Z5540 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z6434 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3879,Z7270,(R u68 Z170 68)⟩,⟨Z1130,(R (R Z4991 u15 15) u103 103),Z1130,Z1130⟩,⟨Z2044,(R (R Z5721 u103 103) u120 120),Z2044,Z2044⟩,⟨(R u121 Z2930 121),(R Z6741 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z384,Z4243,(R Z7460 u64 64),Z384⟩,⟨(R Z1339 u74 74),(R Z5224 u103 103),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 Z2271 106),Z5838,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3101,(R (R Z6897 u74 74) u110 110),Z3101,Z3101⟩⟩,⟨⟨Z651,(R Z4520 u103 103),Z7643,Z651⟩,⟨Z1553,Z5338,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6106 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3388,(R Z7039 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,Z7177,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z4713 u120 120),(R (R Z7851 u64 64) u110 110),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z5568 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z6526,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4055 u15 15),Z7332,(R u65 Z214 65)⟩,⟨Z1163,(R (R Z5009 u15 15) u103 103),Z1163,Z1163⟩,⟨(R u57 Z2097 57),(R (R Z5743 u103 103) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),Z6782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4289,(R Z7488 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1389 91),(R Z5259 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2302,Z5855,Z2302,Z2302⟩,⟨(R Z3182 u64 64),Z6934,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z742,(R Z4544 u103 103),(R Z7672 u64 64),Z742⟩,⟨(R u32 Z1607 32),(R Z5370 u103 103),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2607,Z6170,Z2607,Z2607⟩,⟨Z3446,(R Z7071 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,Z7204,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1044 u22 22),(R Z4928 u15 15),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1942,(R Z5658 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2807 53),(R Z6650 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4094 u15 15),Z7409,(R Z303 u15 15)⟩,⟨(R Z1205 u22 22),(R Z5036 u15 15),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5797,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u57 Z3001 57),(R Z6825 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4389,Z7550,(R u4 Z554 4)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R u47 Z2404 47),(R Z5871 u120 120),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3263 u111 111),Z6971,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z788 78),Z4610,Z7710,(R u78 Z788 78)⟩,⟨(R u65 Z1689 65),(R Z5399 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6250,Z2665,Z2665⟩,⟨Z3506,(R Z7095 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3835,Z7233,(R u4 Z152 4)⟩,⟨(R u86 Z1114 86),(R Z4947 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1976 u110 110),Z5687,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2880 u64 64),Z6714,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4190,(R Z7433 u64 64),(R u4 Z345 4)⟩,⟨Z1299,(R (R Z5052 u15 15) u120 120),Z1299,Z1299⟩,⟨(R Z2236 u111 111),Z5816,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3072,(R Z6868 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4478,(R Z7596 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1497,Z5305,Z1497,Z1497⟩,⟨(R u47 Z2461 47),(R Z6030 u74 74),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨(R Z889 u22 22),(R Z4636 u120 120),Z7754,(R Z889 u22 22)⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨Z2696,(R Z6346 u64 64),Z2696,Z2696⟩,⟨Z3594,(R Z7120 u74 74),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R Z7156 u74 74),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),Z4683,Z7821,(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),Z5554,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z6466,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R Z7277 u64 64),(R u68 Z174 68)⟩,⟨Z1135,(R Z4996 u15 15),Z1135,Z1135⟩,⟨Z2052,(R Z5725 u103 103),Z2052,Z2052⟩,⟨(R u121 Z2934 121),(R Z6746 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4257,Z7468,(R u1 Z396 1)⟩,⟨(R u91 Z1372 91),Z5229,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2275,Z5842,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6903,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4524 u103 103),Z7652,(R u78 Z692 78)⟩,⟨Z1568,Z5355,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6122 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R Z7043 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3749,Z7189,(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R Z4719 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z5574,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z6562,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4060 u15 15),(R Z7361 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨Z1172,(R Z5022 u15 15),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5747 u103 103) u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2953 57),Z6791,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4297 u120 120),Z7510,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1393 91),(R Z5263 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5859 u120 120),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3206,Z6940,Z3206,Z3206⟩⟩,⟨⟨Z752,(R Z4550 u103 103),(R Z7681 u64 64),Z752⟩,⟨(R u32 Z1612 32),Z5383,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2613,Z6194,Z2613,Z2613⟩,⟨Z3471,(R Z7075 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R Z7211 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4932 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1949,(R Z5662 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z6668,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z315,(R (R Z4105 u15 15) u120 120),Z7416,Z315⟩,⟨Z1235,(R Z5040 u15 15),Z1235,Z1235⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z6832,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4405 u120 120),(R Z7556 u64 64),(R u4 Z561 4)⟩,⟨Z1461,Z5289,Z1461,Z1461⟩,⟨(R u47 Z2412 47),Z5962,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3311 u120 120),Z6980,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z811,Z4618,Z7721,Z811⟩,⟨Z1706,Z5403,Z1706,Z1706⟩,⟨Z2669,Z6286,Z2669,Z2669⟩,⟨Z3538,(R Z7107 u74 74),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3858,Z7238,(R u4 Z157 4)⟩,⟨(R u86 Z1118 86),(R Z4951 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u47 Z1986 47),Z5692,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2885 u64 64),Z6725,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4212 u103 103),Z7437,(R u4 Z352 4)⟩,⟨Z1310,(R Z5056 u15 15),Z1310,Z1310⟩,⟨(R Z2240 u111 111),Z5822,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3078 u64 64),Z6876,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4486,Z7612,(R u78 Z626 78)⟩,⟨(R u32 Z1501 32),(R Z5309 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2469,Z6046,Z2469,Z2469⟩,⟨Z3357,Z7017,Z3357,Z3357⟩⟩,⟨⟨(R u86 Z897 86),Z4646,(R (R Z7765 u64 64) u110 110),(R u86 Z897 86)⟩,⟨Z1788,Z5524,Z1788,Z1788⟩,⟨Z2707,Z6370,Z2707,Z2707⟩,⟨Z3615,(R Z7126 u74 74),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R (R Z7162 u64 64) u74 74),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4690,(R Z7832 u64 64),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5558,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z6486,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3938,(R Z7282 u64 64),(R u1 Z186 1)⟩,⟨Z1151,(R Z5000 u15 15),Z1151,Z1151⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5730 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2938 121),Z6752,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4268,Z7474,(R u65 Z428 65)⟩,⟨(R u91 Z1377 91),Z5234,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2281 106),Z5846,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6907,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4528 u103 103),(R Z7659 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1593,Z5360,Z1593,Z1593⟩,⟨Z2576,(R Z6142 u74 74),Z2576,Z2576⟩,⟨Z3422,(R Z7053 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7193,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4727,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R Z5582 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z6578,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4078 u15 15) u103 103),(R (R Z7394 u64 64) u110 110),(R u78 Z263 78)⟩,⟨Z1178,(R Z5027 u15 15),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z5751 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6802 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4303,Z7522,(R u91 Z529 91)⟩,⟨(R u32 Z1413 32),(R Z5267 u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2350,(R Z5863 u120 120),Z2350,Z2350⟩,⟨Z3211,Z6947,Z3211,Z3211⟩⟩,⟨⟨(R Z756 u111 111),Z4592,Z7690,(R Z756 u111 111)⟩,⟨(R u32 Z1620 32),Z5390,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2639,(R Z6218 u110 110),Z2639,Z2639⟩,⟨Z3489,(R (R Z7081 u64 64) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,Z7220,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4936 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,Z5675,Z1962,Z1962⟩,⟨(R u53 Z2821 53),(R Z6672 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4112 u15 15),Z7423,(R Z330 u103 103)⟩,⟨(R u121 Z1270 121),(R Z5044 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2207 47),Z5808,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6838 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4414,Z7567,(R u68 Z577 68)⟩,⟨Z1472,Z5293,Z1472,Z1472⟩,⟨(R u47 (R Z2423 u15 15) 47),Z5978,(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨(R (R Z3315 u96 96) u120 120),Z6986,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z845 65),Z4623,(R (R Z7729 u64 64) u110 110),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),Z5407,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2673,Z6306,Z2673,Z2673⟩,⟨Z3564,(R Z7111 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3864,(R Z7244 u110 110),(R u68 Z162 68)⟩,⟨(R u86 Z1122 86),(R Z4971 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2031,(R Z5702 u120 120),Z2031,Z2031⟩,⟨(R u57 Z2918 57),(R Z6733 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4230,(R Z7443 u64 64),(R u68 Z366 68)⟩,⟨Z1315,Z5199,Z1315,Z1315⟩,⟨(R Z2263 u42 42),Z5829,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3090,(R Z6884 u74 74),Z3090,Z3090⟩⟩,⟨⟨(R u78 Z631 78),Z4493,(R (R Z7629 u64 64) u110 110),(R u78 Z631 78)⟩,⟨(R u86 Z1531 86),Z5328,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2499,Z6074,Z2499,Z2499⟩,⟨Z3375,Z7022,Z3375,Z3375⟩⟩,⟨⟨Z914,Z4652,Z7785,Z914⟩,⟨(R Z1813 u103 103),Z5531,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2716,(R Z6386 u110 110),Z2716,Z2716⟩,⟨Z3633,(R (R Z7133 u74 74) u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3726,(R (R Z7172 u64 64) u74 74),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z4696 u120 120),(R (R Z7839 u64 64) u110 110),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5563,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z6494,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3958 u120 120),(R Z7292 u64 64),(R u65 Z207 65)⟩,⟨Z1158,(R (R Z5005 u15 15) u103 103),Z1158,Z1158⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5736 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2943 121),Z6762,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4281,Z7481,(R Z461 u14 14)⟩,⟨(R u91 Z1384 91),Z5251,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2287,Z5850,Z2287,Z2287⟩,⟨Z3158,(R Z6913 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z734,(R Z4536 u103 103),Z7665,Z734⟩,⟨(R u91 Z1597 91),(R Z5366 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R Z6162 u74 74),Z2585,Z2585⟩,⟨Z3430,(R Z7066 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R Z7198 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4921 u15 15),Z1023,Z1023⟩,⟨Z1924,(R Z5654 u103 103),Z1924,Z1924⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6626 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4088 u15 15),Z7401,(R u86 Z270 86)⟩,⟨Z1182,(R (R Z5032 u15 15) u120 120),Z1182,Z1182⟩,⟨(R u106 Z2164 106),(R Z5792 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6820,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z541,Z4310,Z7533,Z541⟩,⟨(R u91 Z1424 91),(R Z5281 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5867,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3258 u111 111),(R Z6958 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u32 Z778 32),Z4598,Z7699,(R u32 Z778 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5395,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2659,Z6234,Z2659,Z2659⟩,⟨Z3498,(R Z7087 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,Z7228,(R u4 Z145 4)⟩,⟨(R u86 Z1105 86),(R Z4943 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1972 u110 110),Z5679,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2847 117),(R (R Z6700 u64 64) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4117 u15 15),Z7427,(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5048 u15 15),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,(R Z5812 u120 120),Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z6857,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4469 u103 103),Z7582,(R u68 Z590 68)⟩,⟨Z1479,Z5297,Z1479,Z1479⟩,⟨(R u47 Z2455 47),Z6002,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3325,Z6995,Z3325,Z3325⟩⟩,⟨⟨Z879,Z4632,(R Z7747 u64 64),Z879⟩,⟨(R u106 Z1749 106),Z5411,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2679,Z6326,Z2679,Z2679⟩,⟨Z3586,(R Z7116 u74 74),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R Z7256 u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1126 86),(R (R Z4975 u15 15) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2036,Z5707,Z2036,Z2036⟩,⟨(R u57 Z2926 57),(R Z6737 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4237 u120 120),Z7451,(R u68 Z373 68)⟩,⟨(R Z1335 u74 74),(R Z5204 u120 120),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2267,(R Z5834 u120 120),Z2267,Z2267⟩,⟨Z3097,(R Z6890 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u78 Z635 78),Z4502,Z7637,(R u78 Z635 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5333,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6094,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3382,(R Z7030 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z941 u27 27),Z4667,Z7797,(R Z941 u27 27)⟩,⟨(R Z1817 u103 103),(R Z5536 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2722 53),Z6410,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3641,(R Z7138 u74 74),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R (R Z7151 u64 64) u74 74),(R u1 Z5 1)⟩,⟨(R u91 Z954 91),(R Z4677 u120 120),(R Z7817 u64 64),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),(R Z5541 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6442,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3880,Z7272,(R u68 Z171 68)⟩,⟨Z1131,(R Z4993 u15 15),Z1131,Z1131⟩,⟨Z2046,(R Z5722 u103 103),Z2046,Z2046⟩,⟨(R u121 Z2931 121),(R Z6742 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,Z4246,Z7461,Z387⟩,⟨(R Z1340 u74 74),Z5226,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 Z2272 106),(R Z5839 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3102,(R Z6899 u74 74),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z680 78),(R Z4521 u103 103),Z7646,(R u78 Z680 78)⟩,⟨(R u32 Z1555 32),Z5339,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6110 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,(R Z7040 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,Z7182,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4714 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5569,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R Z6530 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4056 u15 15),Z7337,(R u65 Z218 65)⟩,⟨Z1164,(R (R Z5010 u15 15) u103 103),Z1164,Z1164⟩,⟨(R u57 Z2100 57),(R Z5744 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2948 57),Z6785,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4291,Z7495,Z493⟩,⟨(R u91 Z1390 91),(R Z5260 u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2304,Z5856,Z2304,Z2304⟩,⟨Z3183,Z6935,Z3183,Z3183⟩⟩,⟨⟨Z743,(R Z4545 u103 103),(R Z7674 u110 110),Z743⟩,⟨(R u32 Z1608 32),(R Z5371 u103 103),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2608,Z6174,Z2608,Z2608⟩,⟨Z3447,(R Z7072 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,Z7205,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4929 u15 15),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1945,(R (R Z5659 u103 103) u120 120),Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6654,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,(R Z4096 u15 15),(R Z7410 u64 64),Z304⟩,⟨(R u86 Z1209 86),(R Z5037 u15 15),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5798 u120 120),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z3002 57),Z6827,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4392,Z7552,(R u4 Z555 4)⟩,⟨Z1449,Z5286,Z1449,Z1449⟩,⟨(R u47 Z2406 47),Z5872,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3291,Z6974,Z3291,Z3291⟩⟩,⟨⟨(R u78 Z797 78),Z4612,Z7712,(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),Z5400,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6266,Z2666,Z2666⟩,⟨Z3522,(R Z7098 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3837,(R Z7234 u110 110),(R u4 Z153 4)⟩,⟨(R u86 Z1115 86),(R (R Z4948 u15 15) u120 120),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1981,Z5688,Z1981,Z1981⟩,⟨(R Z2881 u64 64),Z6716,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,Z7434,(R u4 Z346 4)⟩,⟨Z1300,(R (R Z5053 u15 15) u120 120),Z1300,Z1300⟩,⟨(R Z2237 u111 111),Z5817,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3073 u64 64),Z6869,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4479,Z7598,(R (R Z621 u14 14) u15 15)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨(R u47 Z2463 47),Z6034,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩,⟨⟨(R Z890 u22 22),Z4637,Z7757,(R Z890 u22 22)⟩,⟨Z1771,Z5417,Z1771,Z1771⟩,⟨Z2700,Z6350,Z2700,Z2700⟩,⟨Z3596,(R Z7121 u74 74),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z7158 u74 74),(R u1 Z9 1)⟩,⟨Z966,Z4685,(R Z7822 u64 64),Z966⟩,⟨(R u4 Z1836 4),(R Z5555 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),Z6469,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z3884,Z7278,Z175⟩,⟨Z1137,(R Z4997 u15 15),Z1137,Z1137⟩,⟨Z2056,(R Z5727 u103 103),Z2056,Z2056⟩,⟨(R u121 Z2935 121),(R (R Z6747 u64 64) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4265,(R Z7470 u110 110),(R u1 Z398 1)⟩,⟨(R u91 Z1373 91),(R Z5231 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2278,(R Z5843 u120 120),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6904,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4525 u103 103),Z7654,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u91 Z1590 91),Z5356,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6126 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R Z7044 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z7190,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4720 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z5575,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R Z6566 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4068 u15 15),Z7386,(R Z250 u14 14)⟩,⟨Z1175,(R Z5024 u15 15),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5748 u103 103) u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2955 57),(R Z6792 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4298 u120 120),(R Z7511 u64 64),(R (R Z519 u15 15) u27 27)⟩,⟨Z1394,(R (R Z5264 u103 103) u120 120),Z1394,Z1394⟩,⟨(R (R Z2345 u110 110) u111 111),Z5860,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3207 u110 110),(R Z6942 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4551 u103 103),(R (R Z7684 u64 64) u110 110),(R Z753 u111 111)⟩,⟨(R u32 Z1614 32),Z5387,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3472,(R Z7076 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,Z7213,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4933 u15 15) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z5672,Z1951,Z1951⟩,⟨(R u53 Z2818 53),(R Z6669 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z321,(R (R Z4106 u15 15) u120 120),Z7417,Z321⟩,⟨(R u57 Z1242 57),(R Z5041 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2194 47),(R Z5803 u120 120),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z3026 121),Z6833,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4406 u120 120),(R Z7562 u110 110),(R u4 Z563 4)⟩,⟨Z1469,Z5290,Z1469,Z1469⟩,⟨(R u47 Z2413 47),Z5966,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6981 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z814 1),Z4620,(R Z7722 u64 64),(R u1 Z814 1)⟩,⟨Z1712,(R Z5404 u120 120),Z1712,Z1712⟩,⟨Z2670,Z6294,Z2670,Z2670⟩,⟨Z3540,(R Z7108 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,Z7240,(R u4 Z158 4)⟩,⟨(R u86 Z1119 86),(R Z4967 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u47 Z1995 47),Z5696,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2914 57),Z6726,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4219,Z7438,(R u4 Z353 4)⟩,⟨Z1311,Z5194,Z1311,Z1311⟩,⟨(R Z2241 u111 111),Z5823,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3084,(R Z6877 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z627 78),Z4487,Z7621,(R u78 Z627 78)⟩,⟨(R u32 Z1504 32),Z5310,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2472,Z6058,Z2472,Z2472⟩,⟨Z3359,(R Z7018 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u86 Z901 86),Z4647,(R Z7768 u64 64),(R u86 Z901 86)⟩,⟨Z1794,Z5525,Z1794,Z1794⟩,⟨(R Z2713 u120 120),Z6377,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3617,(R (R Z7127 u64 64) u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z7165 u74 74),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z4691,Z7835,(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5559,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z6488,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3942,Z7285,(R u1 Z193 1)⟩,⟨Z1152,(R Z5001 u15 15),Z1152,Z1152⟩,⟨(R Z2078 u103 103),(R Z5731 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2939 121),Z6753,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4270 u103 103),(R Z7475 u110 110),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R Z5247 u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2282 106),(R Z5847 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6909,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4530 u103 103),Z7660,(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1594,Z5361,Z1594,Z1594⟩,⟨Z2581,(R Z6145 u74 74),Z2581,Z2581⟩,⟨Z3424,(R Z7056 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7194,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4729,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R Z5583 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z6594,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4079 u15 15) u103 103),(R Z7397 u64 64),(R u86 Z264 86)⟩,⟨Z1179,(R Z5028 u15 15),Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z5752 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2976 121),Z6804,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4304,Z7525,(R u91 Z531 91)⟩,⟨(R Z1418 u27 27),Z5277,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2351,(R Z5864 u120 120),Z2351,Z2351⟩,⟨(R Z3233 u64 64),Z6948,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z757 u111 111),Z4594,Z7691,(R Z757 u111 111)⟩,⟨(R u32 Z1623 32),Z5391,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2645,Z6226,Z2645,Z2645⟩,⟨Z3491,(R Z7083 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,Z7222,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4938 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R Z5676 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R Z6686 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4113 u15 15),Z7424,(R Z332 u103 103)⟩,⟨(R u121 Z1271 121),(R Z5045 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨(R u121 Z3036 121),Z6842,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4416,Z7572,(R u68 Z580 68)⟩,⟨Z1473,(R Z5294 u120 120),Z1473,Z1473⟩,⟨(R u47 (R Z2424 u15 15) 47),Z5982,(R u47 (R Z2424 u15 15) 47),(R u47 (R Z2424 u15 15) 47)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6988 u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z854 65),Z4624,(R Z7732 u64 64),(R u65 Z854 65)⟩,⟨(R u106 Z1743 106),(R Z5408 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2674,Z6310,Z2674,Z2674⟩,⟨Z3566,(R Z7112 u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,Z7246,(R u68 Z163 68)⟩,⟨(R u86 Z1123 86),(R Z4972 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2032,(R Z5704 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2920 57),(R Z6734 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4233,Z7444,(R u68 Z367 68)⟩,⟨Z1316,Z5200,Z1316,Z1316⟩,⟨(R Z2264 u42 42),Z5831,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3091,(R Z6886 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z632 78),(R Z4497 u120 120),(R Z7632 u64 64),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),(R Z5329 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2500,Z6077,Z2500,Z2500⟩,⟨Z3376,(R Z7023 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z917,(R Z4658 u120 120),(R Z7786 u64 64),Z917⟩,⟨(R Z1814 u103 103),(R Z5533 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2717 u120 120),Z6394,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3635,(R Z7135 u74 74),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,Z7173,(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4701,(R Z7842 u64 64),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5564,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z6509,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3962,Z7295,(R u65 Z208 65)⟩,⟨Z1160,(R (R Z5006 u15 15) u103 103),Z1160,Z1160⟩,⟨(R Z2082 u120 120),(R Z5737 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2944 121),(R Z6763 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4286,(R Z7482 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1386 91),(R Z5254 u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2293,Z5851,Z2293,Z2293⟩,⟨(R Z3179 u64 64),(R Z6916 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z736,(R (R Z4538 u103 103) u120 120),(R Z7666 u64 64),Z736⟩,⟨(R u91 Z1598 91),(R Z5367 u103 103),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2598,(R Z6164 u74 74),Z2598,Z2598⟩,⟨Z3441,(R Z7068 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,Z7200,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4923 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,(R Z5655 u103 103),Z1935,Z1935⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6630,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4089 u15 15),Z7403,(R u86 (R u78 Z274 78) 86)⟩,⟨(R u32 Z1191 32),(R Z5033 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2176 106),Z5793,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2981 121),Z6821,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z546,Z4376,Z7540,Z546⟩,⟨(R u91 Z1429 91),Z5282,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2374 u14 14) u42 42),Z5868,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3259,Z6964,Z3259,Z3259⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4604,(R Z7704 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5396,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2660,Z6238,Z2660,Z2660⟩,⟨Z3501,(R Z7089 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3831,Z7229,(R u4 Z146 4)⟩,⟨(R u86 Z1107 86),(R Z4944 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1973,Z5680,Z1973,Z1973⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6710 u64 64),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4118 u15 15),Z7428,(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z5049 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R Z5813 u120 120),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6862 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4470 u103 103),(R Z7584 u110 110),(R u68 Z592 68)⟩,⟨Z1485,(R Z5299 u120 120),Z1485,Z1485⟩,⟨(R u47 Z2456 47),(R Z6014 u110 110),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3331,(R Z7000 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z885 u22 22),(R Z4633 u120 120),Z7748,(R Z885 u22 22)⟩,⟨(R u106 Z1752 106),(R Z5412 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2683,Z6330,Z2683,Z2683⟩,⟨Z3589,(R (R Z7117 u64 64) u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,Z7259,(R u68 Z167 68)⟩,⟨(R u86 Z1127 86),(R Z4976 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2038,(R Z5717 u103 103),Z2038,Z2038⟩,⟨(R u57 Z2927 57),(R Z6738 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4238 u120 120),(R Z7452 u64 64),(R u68 Z377 68)⟩,⟨Z1336,Z5205,Z1336,Z1336⟩,⟨(R Z2268 u42 42),Z5835,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3098,(R Z6892 u74 74),Z3098,Z3098⟩⟩,⟨⟨Z637,Z4506,(R Z7639 u110 110),Z637⟩,⟨(R u86 Z1544 86),Z5334,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6098 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3384,(R (R Z7033 u64 64) u110 110),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z945 91),Z4670,Z7801,(R u91 Z945 91)⟩,⟨Z1818,(R Z5537 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2723 53),Z6414,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3644,(R Z7139 u74 74),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z7152 u74 74),(R u1 Z6 1)⟩,⟨Z956,(R Z4678 u120 120),Z7818,Z956⟩,⟨(R u4 Z1831 4),Z5551,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z6446 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3881,Z7273,(R u68 Z172 68)⟩,⟨Z1132,(R Z4994 u15 15),Z1132,Z1132⟩,⟨Z2047,(R Z5723 u103 103),Z2047,Z2047⟩,⟨(R u121 Z2932 121),(R Z6743 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4250,Z7462,(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),Z5227,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2273,Z5840,Z2273,Z2273⟩,⟨Z3103,(R (R Z6900 u64 64) u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z681 78),(R Z4522 u103 103),Z7650,(R u78 Z681 78)⟩,⟨(R u32 Z1557 32),(R Z5352 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6114 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R Z7041 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3742,Z7186,(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z4717 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6546,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4057 u15 15),Z7341,(R u65 Z219 65)⟩,⟨Z1165,(R (R Z5011 u15 15) u103 103),Z1165,Z1165⟩,⟨(R u57 Z2102 57),(R Z5745 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2950 57),Z6786,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4293,Z7501,(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),(R Z5261 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2320,(R Z5857 u120 120),Z2320,Z2320⟩,⟨Z3197,Z6936,Z3197,Z3197⟩⟩,⟨⟨Z745,(R Z4546 u103 103),Z7676,Z745⟩,⟨(R u32 Z1609 32),(R Z5372 u103 103),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2610,Z6178,Z2610,Z2610⟩,⟨Z3469,(R Z7073 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,Z7206,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4930 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1947,(R Z5660 u103 103),Z1947,Z1947⟩,⟨(R u53 Z2809 53),(R Z6658 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4100 u15 15),Z7411,(R Z306 u15 15)⟩,⟨(R u86 Z1211 86),(R (R Z5038 u15 15) u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5799,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z3010 57),(R Z6828 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4396,(R Z7553 u110 110),(R u4 Z557 4)⟩,⟨Z1450,Z5287,Z1450,Z1450⟩,⟨(R u47 Z2407 47),Z5954,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3293,Z6976,Z3293,Z3293⟩⟩,⟨⟨(R u78 Z799 78),Z4613,Z7713,(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6270,Z2667,Z2667⟩,⟨Z3524,(R Z7099 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,Z7236,(R u4 Z154 4)⟩,⟨(R u86 Z1116 86),(R Z4949 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u47 Z1982 47),(R Z5689 u120 120),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2883 u64 64),Z6719,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4209 u103 103),Z7435,(R u4 Z347 4)⟩,⟨Z1302,(R Z5054 u15 15),Z1302,Z1302⟩,⟨(R Z2238 u111 111),(R Z5819 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3074 u64 64),Z6872,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4484,Z7599,(R (R Z622 u14 14) u15 15)⟩,⟨Z1499,(R Z5307 u120 120),Z1499,Z1499⟩,⟨Z2465,Z6038,Z2465,Z2465⟩,⟨Z3353,(R Z7015 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u86 Z891 86),Z4641,(R Z7758 u64 64),(R u86 Z891 86)⟩,⟨Z1782,(R Z5521 u103 103),Z1782,Z1782⟩,⟨Z2701,Z6358,Z2701,Z2701⟩,⟨Z3613,(R Z7122 u74 74),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3684,(R (R Z7159 u74 74) u110 110),(R u1 Z10 1)⟩,⟨Z970,Z4686,(R Z7826 u64 64),Z970⟩,⟨(R u4 Z1837 4),Z5556,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),Z6470,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3910,(R Z7279 u110 110),(R u1 Z176 1)⟩,⟨Z1143,(R (R Z4998 u15 15) u120 120),Z1143,Z1143⟩,⟨Z2067,(R (R Z5728 u103 103) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2936 121),Z6749,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4266,Z7472,(R u65 Z424 65)⟩,⟨(R u91 Z1374 91),Z5232,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2279 106),Z5844,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6905,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4526 u103 103),(R Z7656 u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u91 Z1591 91),Z5358,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,(R Z6130 u74 74),Z2560,Z2560⟩,⟨Z3418,(R Z7047 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7191,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z4721,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z5580,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R Z6568 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4073 u15 15),(R Z7387 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨Z1176,(R (R Z5025 u15 15) u120 120),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5749 u103 103) u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2973 121),Z6796,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z520,Z4301,Z7516,Z520⟩,⟨(R u32 Z1406 32),(R Z5265 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2346 u110 110),Z5861,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3208 u110 110),Z6944,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4552 u103 103),(R Z7687 u64 64),(R Z754 u111 111)⟩,⟨(R u32 Z1617 32),Z5388,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2634,Z6210,Z2634,Z2634⟩,⟨Z3475,(R (R Z7078 u74 74) u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,Z7215,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4934 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z5673,Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6670 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z328,(R (R Z4108 u15 15) u120 120),Z7421,Z328⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5042 u15 15),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2196 47),Z5806,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z3027 121),(R Z6835 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4408 u120 120),(R (R Z7563 u64 64) u110 110),(R u4 Z564 4)⟩,⟨Z1470,Z5291,Z1470,Z1470⟩,⟨(R u47 Z2415 47),Z5970,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3313 u96 96),Z6982,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u65 Z840 65),Z4621,(R Z7726 u64 64),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),Z5405,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2671,Z6298,Z2671,Z2671⟩,⟨Z3550,(R Z7109 u74 74),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,Z7242,(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),(R (R Z4968 u15 15) u103 103),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2000,Z5697,Z2000,Z2000⟩,⟨(R u57 Z2916 57),(R Z6730 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4220,(R Z7440 u110 110),(R u68 Z361 68)⟩,⟨Z1313,Z5196,Z1313,Z1313⟩,⟨Z2242,(R Z5824 u120 120),Z2242,Z2242⟩,⟨Z3086,(R (R Z6880 u64 64) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z628 78),Z4489,(R Z7622 u64 64),(R u78 Z628 78)⟩,⟨Z1507,Z5311,Z1507,Z1507⟩,⟨Z2497,Z6062,Z2497,Z2497⟩,⟨Z3372,Z7020,Z3372,Z3372⟩⟩,⟨⟨(R u86 Z903 86),Z4648,Z7776,(R u86 Z903 86)⟩,⟨Z1799,(R Z5528 u120 120),Z1799,Z1799⟩,⟨(R Z2714 u120 120),Z6378,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3619,(R Z7128 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R (R Z7168 u74 74) u110 110),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z4692,(R Z7836 u64 64),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5561,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z6490 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3950,(R Z7288 u110 110),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z5003 u15 15) u103 103),Z1153,Z1153⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5733 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2940 121),Z6758,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4272 u103 103),Z7477,(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),Z5249,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2284 106),(R Z5848 u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6910,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z732,(R Z4533 u103 103),Z7661,Z732⟩,⟨Z1595,Z5362,Z1595,Z1595⟩,⟨Z2582,(R Z6146 u74 74),Z2582,Z2582⟩,⟨Z3425,(R Z7057 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7195,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z4730,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),Z5584,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R Z6598 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4080 u15 15) u103 103),Z7399,(R u86 (R u78 Z268 78) 86)⟩,⟨Z1180,(R Z5029 u15 15),Z1180,Z1180⟩,⟨(R u121 Z2126 121),Z5789,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6813,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4306,Z7529,(R u91 Z535 91)⟩,⟨(R u91 Z1422 91),Z5278,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,(R Z5865 u120 120),Z2356,Z2356⟩,⟨Z3244,Z6953,Z3244,Z3244⟩⟩,⟨⟨Z758,Z4596,Z7695,Z758⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5393 u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2649,(R Z6230 u64 64),Z2649,Z2649⟩,⟨Z3493,(R Z7084 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R Z7223 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1103 86),(R Z4940 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1966,Z5677,Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z6694 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4114 u15 15),Z7425,(R Z333 u103 103)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5046 u15 15),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z5810,Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R Z6847 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4418,Z7576,(R u68 Z581 68)⟩,⟨Z1474,Z5295,Z1474,Z1474⟩,⟨(R u47 (R Z2425 u15 15) 47),Z5986,(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3321,Z6990,Z3321,Z3321⟩⟩,⟨⟨Z859,Z4625,Z7735,Z859⟩,⟨Z1744,Z5409,Z1744,Z1744⟩,⟨Z2677,Z6314,Z2677,Z2677⟩,⟨Z3570,(R Z7113 u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R Z7247 u64 64),(R u68 Z164 68)⟩,⟨(R u86 Z1124 86),(R Z4973 u15 15),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2033,Z5705,Z2033,Z2033⟩,⟨(R u57 Z2921 57),(R Z6735 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4234,Z7445,(R u68 Z371 68)⟩,⟨Z1325,Z5202,Z1325,Z1325⟩,⟨(R Z2265 u42 42),(R Z5832 u120 120),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3095,(R Z6887 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z633 78),(R Z4498 u120 120),Z7634,(R u78 Z633 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5331,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6078,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3378,Z7025,Z3378,Z3378⟩⟩,⟨⟨(R Z938 u27 27),Z4662,(R Z7792 u110 110),(R Z938 u27 27)⟩,⟨Z1815,(R Z5534 u103 103),Z1815,Z1815⟩,⟨(R Z2718 u120 120),(R Z6398 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3637,(R (R Z7136 u64 64) u74 74),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z7174,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4706,(R (R Z7845 u64 64) u110 110),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5565,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z6510,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3970,Z7301,(R u65 Z212 65)⟩,⟨Z1161,(R (R Z5007 u15 15) u103 103),Z1161,Z1161⟩,⟨Z2083,(R Z5740 u103 103),Z2083,Z2083⟩,⟨(R u121 Z2945 121),Z6779,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4287,(R Z7484 u110 110),(R Z464 u42 42)⟩,⟨(R u91 Z1387 91),Z5256,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨(R Z3180 u64 64),Z6932,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4540 u103 103) u120 120),Z7667,Z737⟩,⟨Z1599,(R Z5368 u103 103),Z1599,Z1599⟩,⟨Z2602,(R (R Z6166 u64 64) u74 74),Z2602,Z2602⟩,⟨Z3443,(R Z7069 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R Z7201 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4925 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z5656 u103 103),Z1937,Z1937⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6638 u110 110),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z281,(R Z4091 u15 15),Z7404,Z281⟩,⟨(R u32 Z1200 32),(R Z5034 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5794,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6823,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4380 u103 103),Z7544,(R u4 Z548 4)⟩,⟨(R u91 Z1430 91),Z5283,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2402 47),(R Z5869 u120 120),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3260 u111 111),Z6965,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4606 u120 120),Z7705,(R u78 Z785 78)⟩,⟨Z1659,Z5397,Z1659,Z1659⟩,⟨Z2661,Z6242,Z2661,Z2661⟩,⟨Z3503,(R (R Z7091 u74 74) u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3832,Z7230,(R u4 Z150 4)⟩,⟨(R u86 Z1110 86),(R Z4945 u15 15),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1974 u110 110),(R Z5683 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2875,(R Z6712 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z340 4),(R Z4119 u15 15),(R Z7430 u110 110),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5050 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z5814,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6863,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z599,(R Z4471 u103 103),Z7586,Z599⟩,⟨Z1495,Z5301,Z1495,Z1495⟩,⟨(R u47 Z2458 47),Z6022,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨(R Z887 u22 22),(R Z4634 u120 120),Z7752,(R Z887 u22 22)⟩,⟨(R u106 Z1755 106),(R Z5414 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2684,(R Z6334 u110 110),Z2684,Z2684⟩,⟨Z3591,(R Z7118 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,Z7263,(R u68 Z168 68)⟩,⟨(R u86 Z1128 86),(R Z4977 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2040,(R Z5718 u103 103),Z2040,Z2040⟩,⟨(R u57 Z2928 57),(R Z6739 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4239 u120 120),Z7455,(R u68 Z378 68)⟩,⟨(R Z1337 u74 74),Z5206,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2269 106),Z5836,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3099,(R Z6895 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z639,Z4509,Z7641,Z639⟩,⟨(R u78 Z1545 78),(R Z5336 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2505 u111 111),(R Z6100 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3385,(R Z7036 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z948 91),Z4671,Z7806,(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),(R (R Z5538 u103 103) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6425,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3645,(R Z7143 u74 74),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R Z7153 u74 74),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),Z4681,(R Z7819 u110 110),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z5552,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z6450,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3882,Z7276,(R u68 Z173 68)⟩,⟨Z1134,(R Z4995 u15 15),Z1134,Z1134⟩,⟨Z2050,(R Z5724 u103 103),Z2050,Z2050⟩,⟨(R u121 Z2933 121),(R (R Z6744 u74 74) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4252,Z7466,(R u1 Z392 1)⟩,⟨(R u91 Z1370 91),Z5228,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2274,Z5841,Z2274,Z2274⟩,⟨Z3104,Z6902,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z686 78),(R Z4523 u103 103),(R Z7651 u64 64),(R u78 Z686 78)⟩,⟨(R u32 Z1562 32),Z5354,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6118 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R Z7042 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3745,Z7188,(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z4718 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z5571,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R Z6554 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R Z4059 u15 15),(R Z7342 u64 64),Z225⟩,⟨Z1169,(R Z5021 u15 15),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5746 u103 103),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2951 57),Z6787,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4296,Z7506,(R Z515 u15 15)⟩,⟨(R u91 Z1392 91),(R Z5262 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5858 u120 120),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3205 u110 110),Z6939,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z748,(R Z4549 u103 103),(R Z7677 u64 64),Z748⟩,⟨(R u32 Z1611 32),Z5382,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2611,Z6186,Z2611,Z2611⟩,⟨Z3470,(R Z7074 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3801,Z7209,Z88⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4931 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1948,(R Z5661 u103 103),Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z6666,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4104 u15 15),Z7412,(R Z307 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5039 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z5800,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 Z3011 57),Z6831,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4397,Z7555,(R u4 Z560 4)⟩,⟨Z1455,(R Z5288 u120 120),Z1455,Z1455⟩,⟨(R u47 Z2409 47),(R Z5958 u74 74),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3296,(R Z6978 u110 110),Z3296,Z3296⟩⟩,⟨⟨(R Z809 u96 96),Z4617,(R Z7719 u110 110),(R Z809 u96 96)⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z6278 u110 110),Z2668,Z2668⟩,⟨Z3536,(R Z7101 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3854,(R Z7237 u64 64),(R u4 Z156 4)⟩,⟨(R u86 Z1117 86),(R Z4950 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1984,Z5691,Z1984,Z1984⟩,⟨(R Z2884 u64 64),Z6724,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4210 u103 103),Z7436,(R u4 Z351 4)⟩,⟨Z1305,(R Z5055 u15 15),Z1305,Z1305⟩,⟨Z2239,Z5821,Z2239,Z2239⟩,⟨(R Z3075 u64 64),(R Z6873 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4485,Z7606,(R (R Z623 u14 14) u15 15)⟩,⟨Z1500,(R Z5308 u120 120),Z1500,Z1500⟩,⟨Z2467,Z6042,Z2467,Z2467⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩,⟨⟨(R u86 Z895 86),Z4645,(R Z7762 u64 64),(R u86 Z895 86)⟩,⟨Z1787,Z5523,Z1787,Z1787⟩,⟨Z2706,Z6362,Z2706,Z2706⟩,⟨Z3614,(R (R Z7124 u74 74) u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R Z7161 u74 74),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z4689,(R (R Z7829 u64 64) u110 110),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5557,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z6478 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3930 u103 103),Z7281,(R u1 Z180 1)⟩,⟨Z1146,(R Z4999 u15 15),Z1146,Z1146⟩,⟨Z2071,(R Z5729 u103 103),Z2071,Z2071⟩,⟨(R u121 Z2937 121),Z6750,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4267,(R Z7473 u64 64),(R u65 Z427 65)⟩,⟨(R u91 Z1375 91),Z5233,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2280 106),Z5845,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6906,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4527 u103 103),Z7658,(R (R u78 Z702 78) u110 110)⟩,⟨(R u91 Z1592 91),(R Z5359 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2575,(R Z6134 u74 74),Z2575,Z2575⟩,⟨Z3420,(R Z7051 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7192,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z4722,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),(R Z5581 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),Z6577,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4077 u15 15) u103 103),Z7390,(R u86 (R u78 Z262 78) 86)⟩,⟨Z1177,(R Z5026 u15 15),Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z5750 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2974 121),Z6800,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4302,Z7520,(R u91 Z525 91)⟩,⟨(R u32 Z1407 32),(R Z5266 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2347 u111 111),Z5862,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3209 u110 110),(R Z6945 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z755 u111 111),Z4590,Z7688,(R Z755 u111 111)⟩,⟨(R u32 Z1618 32),Z5389,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2635,Z6212,Z2635,Z2635⟩,⟨Z3488,(R Z7080 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,Z7216,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4935 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z5674,Z1957,Z1957⟩,⟨(R u53 Z2820 53),(R Z6671 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4109 u15 15),(R Z7422 u64 64),(R Z329 u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z5043 u15 15) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z5807 u120 120),Z2198,Z2198⟩,⟨(R u121 Z3028 121),Z6837,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4412,(R Z7566 u64 64),(R u4 Z566 4)⟩,⟨Z1471,Z5292,Z1471,Z1471⟩,⟨(R u47 Z2418 47),Z5974,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R (R Z3314 u96 96) u120 120),Z6984,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z843 65),Z4622,(R Z7728 u110 110),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),Z5406,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2672,Z6302,Z2672,Z2672⟩,⟨Z3563,(R Z7110 u74 74),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,Z7243,(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),(R Z4970 u15 15),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2030,Z5701,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z6731 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4224,Z7442,(R u68 Z365 68)⟩,⟨Z1314,(R Z5197 u103 103),Z1314,Z1314⟩,⟨Z2248,Z5827,Z2248,Z2248⟩,⟨Z3088,(R Z6883 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z629 78),Z4490,(R Z7628 u110 110),(R u78 Z629 78)⟩,⟨(R u32 Z1513 32),Z5312,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2498,Z6066,Z2498,Z2498⟩,⟨Z3373,(R Z7021 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z908 86),Z4650,(R Z7783 u110 110),(R u86 Z908 86)⟩,⟨Z1805,Z5530,Z1805,Z1805⟩,⟨(R Z2715 u120 120),Z6379,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3620,(R Z7131 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R (R (R Z7169 u64 64) u74 74) u110 110),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z4693 u120 120),(R Z7838 u110 110),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z5562 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R Z6492 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3954,(R (R Z7289 u64 64) u110 110),(R u65 Z206 65)⟩,⟨Z1154,(R (R Z5004 u15 15) u103 103),Z1154,Z1154⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5734 u103 103) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2942 121),Z6759,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4278,(R Z7478 u64 64),(R Z436 u74 74)⟩,⟨(R u91 Z1381 91),Z5250,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2285,(R Z5849 u120 120),Z2285,Z2285⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6911,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z733,(R Z4535 u103 103),(R Z7663 u110 110),Z733⟩,⟨(R u91 Z1596 91),(R Z5365 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2583,(R (R Z6154 u74 74) u110 110),Z2583,Z2583⟩,⟨Z3427,(R Z7062 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7196,(R u65 Z34 65)⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨(R Z1919 u103 103),Z5586,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2785 117),(R Z6614 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4086 u15 15),Z7400,(R u78 Z269 78)⟩,⟨Z1181,(R Z5030 u15 15),Z1181,Z1181⟩,⟨(R u121 Z2128 121),Z5791,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),Z6818,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4309,(R Z7530 u64 64),(R u91 Z538 91)⟩,⟨(R u91 Z1423 91),Z5280,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2362,Z5866,Z2362,Z2362⟩,⟨Z3246,Z6957,Z3246,Z3246⟩⟩,⟨⟨(R u32 Z777 32),Z4597,(R Z7696 u64 64),(R u32 Z777 32)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5394,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2658,(R Z6232 u64 64),Z2658,Z2658⟩,⟨Z3495,(R Z7085 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,Z7227,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1104 86),(R (R Z4941 u15 15) u103 103),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1971 u110 110),Z5678,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2845 117),(R (R Z6698 u64 64) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R Z4116 u15 15),Z7426,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5047 u15 15) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2223,(R Z5811 u120 120),Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6851,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R Z7577 u64 64),(R u68 Z589 68)⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨Z2454,Z5994,Z2454,Z2454⟩,⟨Z3323,(R Z6991 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z864,Z4629,(R Z7740 u64 64),Z864⟩,⟨(R u106 Z1746 106),Z5410,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2678,Z6322,Z2678,Z2678⟩,⟨Z3585,(R (R Z7114 u74 74) u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,Z7251,(R u68 Z165 68)⟩,⟨(R u86 Z1125 86),(R Z4974 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2034,Z5706,Z2034,Z2034⟩,⟨(R u57 Z2922 57),(R Z6736 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4236,Z7447,(R u68 Z372 68)⟩,⟨Z1329,Z5203,Z1329,Z1329⟩,⟨(R Z2266 u42 42),(R Z5833 u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3096,(R Z6889 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z634 78),Z4501,Z7635,(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),Z5332,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6086 u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3380,(R Z7026 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z940,Z4664,(R (R Z7793 u64 64) u110 110),Z940⟩,⟨(R Z1816 u103 103),(R Z5535 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),Z6402,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3639,(R Z7137 u74 74),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7176,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),Z4708,(R Z7848 u64 64),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z5567,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z6518 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4054 u15 15),Z7318,(R u65 Z213 65)⟩,⟨Z1162,(R (R (R Z5008 u15 15) u103 103) u120 120),Z1162,Z1162⟩,⟨(R u57 Z2095 57),(R Z5741 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,Z6781,Z2946,Z2946⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4288,(R (R Z7485 u64 64) u110 110),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1388 91),Z5257,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2299 47),Z5854,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3181 u64 64),Z6933,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z739,(R Z4542 u103 103),Z7671,Z739⟩,⟨(R Z1603 u96 96),(R (R Z5369 u103 103) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2605,(R (R Z6168 u64 64) u74 74),Z2605,Z2605⟩,⟨Z3445,(R Z7070 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,Z7203,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4926 u15 15) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,(R Z5657 u103 103),Z1939,Z1939⟩,⟨Z2806,Z6646,Z2806,Z2806⟩⟩,⟨⟨(R Z302 u15 15),(R Z4092 u15 15),Z7405,(R Z302 u15 15)⟩,⟨(R u32 Z1202 32),(R Z5035 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z5795,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u57 Z3000 57),Z6824,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4388,Z7546,(R u4 Z551 4)⟩,⟨(R Z1446 u96 96),Z5284,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2403 47),(R Z5870 u120 120),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3261 u111 111),(R Z6970 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4608 u120 120),Z7706,(R u78 Z786 78)⟩,⟨(R u1 Z1663 1),Z5398,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6246,Z2663,Z2663⟩,⟨Z3505,(R Z7093 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3833,Z7232,(R u4 Z151 4)⟩,⟨(R u86 Z1113 86),(R Z4946 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1975 u110 110),Z5686,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2878,(R Z6713 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z341 4),(R Z4120 u15 15),Z7432,(R u4 Z341 4)⟩,⟨Z1288,(R (R Z5051 u15 15) u120 120),Z1288,Z1288⟩,⟨Z2235,Z5815,Z2235,Z2235⟩,⟨Z3052,Z6864,Z3052,Z3052⟩⟩,⟨⟨Z619,Z4477,(R Z7587 u64 64),Z619⟩,⟨Z1496,Z5304,Z1496,Z1496⟩,⟨(R u47 Z2459 47),(R Z6026 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3341,(R Z7008 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z888,(R Z4635 u120 120),(R Z7753 u64 64),Z888⟩,⟨Z1761,Z5415,Z1761,Z1761⟩,⟨Z2694,Z6342,Z2694,Z2694⟩,⟨Z3593,(R Z7119 u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,Z7266,(R u68 Z169 68)⟩,⟨Z1129,(R Z4978 u15 15),Z1129,Z1129⟩,⟨Z2042,(R Z5720 u103 103),Z2042,Z2042⟩,⟨(R u57 Z2929 57),(R Z6740 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4242,Z7459,(R u68 Z379 68)⟩,⟨(R Z1338 u74 74),Z5223,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2270 106),Z5837,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3100,(R Z6896 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z641,(R Z4518 u103 103),(R Z7642 u64 64),Z641⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5337,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2506 u110 110),(R Z6102 u74 74),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3386,(R Z7038 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z950,Z4672,(R Z7807 u64 64),Z950⟩,⟨(R u4 Z1825 4),(R Z5539 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6426,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,(R Z7146 u74 74),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35139 ok35139)
