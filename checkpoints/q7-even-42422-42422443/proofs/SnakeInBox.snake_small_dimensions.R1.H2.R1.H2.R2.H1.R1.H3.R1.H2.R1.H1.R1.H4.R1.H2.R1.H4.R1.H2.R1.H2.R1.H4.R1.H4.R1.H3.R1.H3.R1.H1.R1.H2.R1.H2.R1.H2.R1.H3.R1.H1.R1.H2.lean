import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31096 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375437) (lf 8560181045397803286550) (lf 548869)) (node (lf 7046766631) (lf 1117010363385823237) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 963882476215304246) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 1022431477910601798) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3359091) (lf 7674737335355692335136) (lf 11476770955)) (node (lf 62125695688721) (lf 126450682740780) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461298454544) (lf 1135009369000935482) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911023) (lf 7674674273965792755724) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966248267908) (lf 1035923578652311557) (lf 108863999754296) (lf 98966248267908)) (node (lf 12416622745) (lf 927837185984872494) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068054) (lf 8855401038958056620110) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798679) (lf 101164599672846) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780943) (lf 963872583764852794) (lf 2214780943) (lf 2214780943)) (node (lf 1597507) (lf 1080962874132054068) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1022398488668962828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 7674692292762348781588) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3391829) (lf 720660609083113498) (lf 1335443)) (node (lf 8560118009301034123428) (lf 1117018059967332357) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 125351037141046) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007725) (lf 1859678) (lf 1007725) (lf 1007725))) (node (node (lf 5301985295) (lf 3375485) (lf 91270471270436) (lf 5301985295)) (node (lf 12148170915) (lf 963882476215304236) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 8855473085556978401338) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 120955675049996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 98961684070407) (lf 120958896275516) (lf 2214797333)) (node (lf 105015911276699) (lf 8855274920576303972398) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509721) (lf 1135024762163740756) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 891790797853736974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551816850932691550222) (lf 1080976069681348684) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 918844288368394372) (lf 8486421107193269551156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 1022425976996937748) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 120956211920916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3318163) (lf 891797394923503642) (lf 1171591)) (node (lf 33538124849165) (lf 1135039056419192944) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 1035953265466703926) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 7231790286609372577804) (lf 1663147) (lf 1663147))) (node (node (lf 5436088337) (lf 9060139052) (lf 6936804525309719674918) (lf 5436088337)) (node (lf 101716973625493) (lf 138546787287084) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995624981) (lf 1080976068271833164) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007267) (lf 8117243010447808053262) (lf 2007267) (lf 2007267))) (node (node (lf 483355) (lf 112159112134710) (lf 7674737355146901635140) (lf 483355)) (node (lf 8389107765) (lf 9150512897748741242926) (lf 8389107765) (lf 8389107765)) (node (lf 120960373571738) (lf 8412724221582542372950) (lf 120960373571738) (lf 120960373571738)) (node (lf 14020088513050675216444) (lf 675621314274443284) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013838499) (lf 1117005966212005966) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 8412679166894570913844) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 1022425977399590938) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244337) (lf 8117288050842128351254) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3457383) (lf 7969786161343779700768) (lf 1646727)) (node (lf 105015240155307) (lf 927840484519739436) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656582) (lf 8855355991966666555450) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980484325) (lf 6936669403027247153164) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 95666571755566) (lf 101166881374256) (lf 12013707411)) (node (lf 34638307581975) (lf 1135033558256893996) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 9298185946023162839116) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566549) (lf 8117288046444081840142) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241394709) (lf 131948911968263) (lf 13288325190) (lf 6241394709)) (node (lf 12819341497) (lf 8855464071760653877294) (lf 12819341497) (lf 12819341497)) (node (lf 139103322218701) (lf 8855464099248444571744) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 7674584206371291693076) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 131950321729620) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012103) (lf 9298194940028278063156) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1044959918857977888) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7010591492808599076886) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 118757322850326) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1135024762902249558) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 1080976068271767606) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899593) (lf 1022435876628267088) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3506547) (lf 936836689732173856) (lf 13624270987)) (node (lf 16174686383) (lf 918836583665713196) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 8855401027962940342330) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 103363488743436) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 1116988373152940037) (lf 12348801080) (lf 5838921751)) (node (lf 1116994424494424216) (lf 1026916379263418414) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287348821) (lf 9150593980134220103758) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 103363622961166) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612431) (lf 1026922976333217797) (lf 6375612431) (lf 6375612431)) (node (lf 14161584323) (lf 837768492375031860) (lf 14161584323) (lf 14161584323)) (node (lf 12986944727638820388896) (lf 846753702403866636) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227927) (lf 103364025614356) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3539285) (lf 91269800181786) (lf 106501)) (node (lf 3959808043) (lf 1135032459349426276) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 138546787287094) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 5682236762817187397644) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 3473789) (lf 101166076067876) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 1117004865827602476) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5704933443) (lf 9298239979323086733370) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367650955440) (lf 5682263785514463297550) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5973155865) (lf 1026919680013271092) (lf 891817186132803646) (lf 5973155865)) (node (lf 855787295844155546) (lf 918829987132964910) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904298930329) (lf 1117015860944044116) (lf 136904298930329) (lf 136904298930329)) (node (lf 136904835801273) (lf 972855591146553358) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613844475918) (lf 113258758045774) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1026932878649892996) (lf 8265069185507607035956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 1044959918052671508) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 6493947550754970746902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3473761) (lf 118757591285786) (lf 204807)) (node (lf 90673421238057828838834188) (lf 95661135872044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 1080990361923141686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 81373255860236) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 125353251864620) (lf 7010609516003201613862) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 1080981565829988396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 8486466156383682871372) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7010456380421731205134) (lf 2023635) (lf 2023635))) (node (node (lf 2214813717) (lf 8926167094) (lf 936856480941473860) (lf 2214813717)) (node (lf 139100906021045) (lf 1080959575597416494) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057749) (lf 9298167937122211463254) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104127525053) (lf 8559982885914686996500) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 1135020364855738446) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 9298122882434240004148) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 1022438072027676698) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 6936714444521079078934) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646725) (lf 3391851) (lf 828750298675085344) (lf 1646725)) (node (lf 105015240155279) (lf 1026919677798285356) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416623758) (lf 7896134307331279798330) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584211047) (lf 6936696424625011425292) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 918829990421299246) (lf 7674728336952530599984) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 810743594062610478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 9150666036628746534988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 7674584203072756809742) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093812749) (lf 136347495350279) (lf 120960238452816) (lf 4093812749)) (node (lf 12819308705) (lf 9150620984139798331438) (lf 12819308705) (lf 12819308705)) (node (lf 6510338127) (lf 9150621011627589025888) (lf 6510338127) (lf 6510338127)) (node (lf 3547567) (lf 6936723450620822208532) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 138546787287045) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 918836583665713206) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 15235055652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 7674692293861860409366) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 127553416003606) (lf 1597573)) (node (lf 12416524455) (lf 1035951066443415557) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 963883575726948406) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579048063176) (lf 15235416144) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3408249) (lf 118757993938976) (lf 1155085)) (node (lf 1466419) (lf 1008908577555300396) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 8486511182484352008250) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 107761535320076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 1135002772535476270) (lf 8560145037491505184828) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 1135002771930923054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769429) (lf 9298194954321929224270) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 8117423154432903200782) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375563287) (lf 1116994970222804997) (lf 6375563287) (lf 6375563287)) (node (lf 1613893) (lf 8855274923874838855732) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 15234859020) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 107762072190996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3473751) (lf 101165404979226) (lf 1155205)) (node (lf 11745452171) (lf 1117019160351539302) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1080981565829988406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941731) (lf 7305550241306580729868) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 95666571689989) (lf 855774095462613028) (lf 1140973581)) (node (lf 33538930286613) (lf 1080977167783411756) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 8265069198701746569292) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8559955861018387841038) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 1116991671687872517) (lf 972881979425620030) (lf 14563877015)) (node (lf 33539064504365) (lf 8855355985369596788782) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117012018962432152) (lf 1117018059967332436) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9187586568371679461560) (lf 9530228750) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6509830169) (lf 1026933973664432206) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 9150512901047276126260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 972859989528608790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 8117261029244364079126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335877) (lf 3391845) (lf 10335535130) (lf 335877)) (node (lf 26941189316623) (lf 963865983540641836) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 1135039055815114806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 6789077436038792790028) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 136347495268357) (lf 108862791794726) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1080987063388209196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 8412724216084984234060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1728691) (lf 84671925010446) (lf 1728691) (lf 1728691))) (node (node (lf 1812111373) (lf 123154362794038) (lf 13154107460) (lf 1812111373)) (node (lf 34638576148527) (lf 8486466139891008454702) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389402717) (lf 9298185951520720978006) (lf 8389402717) (lf 8389402717)) (node (lf 139104060407996) (lf 6936696429023057936404) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 88255274378863047984037892) (lf 123154362794068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 9150593965840568942644) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 15234973722) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3285391) (lf 103364830920736) (lf 1384601)) (node (lf 131404458745999) (lf 1135006070465789996) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 9150512904345811009594) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 87970325725196) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 95666437783598) (lf 118759067680816) (lf 1220629)) (node (lf 66524279136297) (lf 8264952088618760306734) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038389123694614) (lf 1008919572671791182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 8560036925811680657422) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020239933460) (lf 138546787041287) (lf 14496284760) (lf 10478164998020239933460)) (node (lf 12685025441) (lf 9298276001523035996206) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051105) (lf 9298276029010826690656) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 7674638249566820237332) (lf 3227913) (lf 3227913))) (node (node (lf 8486285992611741450374) (lf 1026938369496236037) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1008908577555300406) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 1044959919931719728) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 7674701301061115166742) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 6936696432321592819738) (lf 1597575)) (node (lf 15637749925) (lf 1035953265466703877) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 1117005965339246646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579047833768) (lf 14496325720) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3506553) (lf 10738188320) (lf 918813498284261508)) (node (lf 3691405347) (lf 1116994970222805036) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609906966728) (lf 8486529196882861523002) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074449) (lf 114358605185036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910037) (lf 927840484519739397) (lf 108864268189756) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 7896044228741662457902) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048106303450790821912) (lf 1008923970718318676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164280) (lf 7305793436785970806798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 112155823800325) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 918833285667848244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823778976) (lf 1022401787740766228) (lf 123709823778976) (lf 123709823778976)) (node (lf 3490079) (lf 114359142055956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3211609) (lf 8117423161029972967450) (lf 122887)) (node (lf 33538124898341) (lf 1135033558995271782) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898083468) (lf 1035951066443415606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 5682263784414951669772) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 131950455947269) (lf 120957285662756) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 123151745450028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076883) (lf 9298086866831360507980) (lf 51133264076883) (lf 51133264076883)) (node (lf 811059) (lf 6936651389728249266190) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 1135006070465789957) (lf 120959030493246) (lf 12416458905)) (node (lf 68723570860077) (lf 7896134300734210031662) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832722075) (lf 1135033558256894036) (lf 14832722075) (lf 14832722075)) (node (lf 1007675) (lf 6789077440436839301140) (lf 1007675) (lf 1007675))) (node (node (lf 123156108083344) (lf 1080977167783411717) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 1026919677798547508) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 15234940950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440943) (lf 6789122477532624715798) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1106053) (lf 3539301) (lf 6789149504627947126816) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 1135002771930857516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 7896125300132025040954) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 7969669056758351577100) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252850316) (lf 810743599364210734) (lf 11140841510) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 1080989262411497516) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400518164) (lf 9298167931624653324364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121131109) (lf 6936696425724523053070) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241345549) (lf 126452763508790) (lf 972886377472131142) (lf 6241345549)) (node (lf 12819325103) (lf 8412724199592309817390) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 9150666042126304673878) (lf 8389369933) (lf 8389369933)) (node (lf 2015422) (lf 87970862596116) (lf 2015422) (lf 2015422))) (node (node (lf 810740302977712260) (lf 126450682986501) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 9150611980239078457396) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 1022431475360464928) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227961) (lf 7674638250666331865110) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1138699) (lf 3457393) (lf 7674728328156437577760) (lf 1138699)) (node (lf 1450033) (lf 5637586988) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1026922976333430842) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 7674593209172499939340) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 963865986829303854) (lf 7010609525898806263864) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 9150395804158429397038) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 118211661586583) (lf 1135020364117213262) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 96766553096206) (lf 2023543) (lf 2023543))) (node (node (lf 2214813719) (lf 927843786745823290) (lf 15570108510) (lf 2214813719)) (node (lf 104466222612640) (lf 963869282075590708) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332555800657) (lf 9150666050922397696102) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 7674674278363839266836) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 1035945571099918422) (lf 1384489) (lf 1384489)) (node (lf 1679563) (lf 1116994970222805046) (lf 1679563) (lf 1679563)) (node (lf 66527500738601) (lf 12617277500) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211591) (lf 104463671476246) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 108861718052886) (lf 155655)) (node (lf 3825541157) (lf 1117010364392734806) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 1008918473160097846) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 1022435875957178438) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624254603) (lf 3391859) (lf 891800693458386976) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 131948911968300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 8265105217603160948794) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958095) (lf 101164465455116) (lf 1958095) (lf 1958095))) (node (node (lf 1237015) (lf 1035923580733145134) (lf 114361557975096) (lf 1237015)) (node (lf 16711622837) (lf 95663149203502) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270018969750) (lf 9150548944137946316878) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798647) (lf 7010609502809062080526) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128791) (lf 1008908577555300357) (lf 4228128791) (lf 4228128791)) (node (lf 4765294659) (lf 1116991671687888948) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 1022405085738827788) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326229) (lf 7969840197942238478356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3424597) (lf 8560009910810986151962) (lf 1597587)) (node (lf 1400875) (lf 1117018060839911524) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 126450682986550) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 15570108515) (lf 893003) (lf 893003))) (node (node (lf 113811198697611) (lf 3391869) (lf 96768029491236) (lf 113811198697611)) (node (lf 12148170899) (lf 1008918473160097836) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 9150620990736868098106) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 9396011020) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410069) (lf 963869282075574277) (lf 12617236540) (lf 3825410069)) (node (lf 105015911211163) (lf 9150422825756193669166) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043081) (lf 1026943867054456916) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238745) (lf 108861181181966) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960966120767406094) (lf 1117004865827602437) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8412634141899923931268) (lf 8855355988668131672116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1022431474555158548) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 9932881940) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3375457) (lf 936833391197290522) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1135043453861691397) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104534087) (lf 1080989262411497526) (lf 52232104534087) (lf 52232104534087)) (node (lf 1071986468854513834) (lf 8117234002149041668108) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 5436219409) (lf 102263507337260) (lf 7010591501604692099110) (lf 5436219409)) (node (lf 134702591025317) (lf 1008923970718318636) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 1117004865827668044) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 675618015739559950) (lf 2007251) (lf 2007251))) (node (node (lf 12550627475) (lf 113254932594693) (lf 891820484667686980) (lf 12550627475)) (node (lf 8389107757) (lf 963865983540953134) (lf 8389107757) (lf 8389107757)) (node (lf 14094516378) (lf 8486511197877514797142) (lf 14094516378) (lf 14094516378)) (node (lf 14020088513050138345532) (lf 82473304375316) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11476983971) (lf 1117005966346223694) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 8486466143189543338036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003056068993060733092) (lf 1022431474957811738) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 720658410059857942) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187973) (lf 3506535) (lf 792721501656055840) (lf 1187973)) (node (lf 97318524510351) (lf 98961684070444) (lf 97318524510351) (lf 97318524510351)) (node (lf 936862535504150670) (lf 9150503897146556252218) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906676941) (lf 8559982881516640485388) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 837765192095219717) (lf 103365904662576) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1117024657037197356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 8855473095452583051340) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 720654012013346830) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093911053) (lf 131950455947318) (lf 127556637229126) (lf 4093911053)) (node (lf 12819341489) (lf 9150611976940543574062) (lf 12819341489) (lf 12819341489)) (node (lf 138553499295948) (lf 9150612004428334268512) (lf 138553499295948) (lf 138553499295948)) (node (lf 3449251) (lf 7969732111551181389844) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 136347495596037) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 9150666023434607001652) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 15235022880) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 828744801116946454) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 120956346138646) (lf 1138821)) (node (lf 7046897705) (lf 1026943869269082208) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1117004865827602486) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835899561) (lf 124808529166416) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3539315) (lf 114359947362336) (lf 11476885643)) (node (lf 16174686377) (lf 927843783054671916) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353743) (lf 9150548933142830039098) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 104463000387596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546404981246148614) (lf 1116988374025961518) (lf 127555697705016) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1035923578652377134) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 9298167932724164952142) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 7231979438893234110478) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858209) (lf 1026922978548154426) (lf 6375858209) (lf 6375858209)) (node (lf 13624729795) (lf 7896044232040197341236) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 1022431474018287628) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293463) (lf 104463537258516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 172037) (lf 3359063) (lf 7010555466210603302938) (lf 172037)) (node (lf 3959775267) (lf 1080990361923141637) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 1008923970718318646) (lf 121509793800333) (lf 121509793800333)) (node (lf 614443) (lf 5903597691702104670220) (lf 614443) (lf 614443))) (node (node (lf 927837190414786694) (lf 3506557) (lf 7010609514903689986084) (lf 927837190414786694)) (node (lf 1482805) (lf 113255335444524) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 9298276008120105762874) (lf 5704933395) (lf 5704933395)) (node (lf 1085497268139327664) (lf 5903624714399380570126) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893333) (lf 1026919677798285319) (lf 108864402407486) (lf 10268893333)) (node (lf 846779546229620890) (lf 7896125293534955274286) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1117015867454570696) (lf 1135030259721961556) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933528) (lf 118756785979406) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613441822734) (lf 963883579015348302) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1630279) (lf 8412643138097551884340) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9932922900) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 6936669408524805292054) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598023) (lf 3490145) (lf 990876586725834778) (lf 598023)) (node (lf 1433647) (lf 837765192095219756) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 1117019159478976566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194637) (lf 5682272791614206427148) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 126450682658821) (lf 7231970444888118886438) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 1117010363385823276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 8855401037858544992332) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023603) (lf 7231817309306648477710) (lf 2023603) (lf 2023603))) (node (node (lf 2214813709) (lf 117653515976709) (lf 114362363281476) (lf 2214813709)) (node (lf 16980091061) (lf 1116988373153251374) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 8486529212276024311894) (lf 6510321749) (lf 6510321749)) (node (lf 139104597410012) (lf 84672327663636) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 55528894308389) (lf 117653516222469) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 8412724202890844700724) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 124804905287706) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 7010501420816051503126) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1253521) (lf 3457387) (lf 101165807632416) (lf 1253521)) (node (lf 131403519221903) (lf 1035926877187244076) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 8265069188806141919290) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 7674566187574735667212) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 927837185984806917) (lf 107763951239216) (lf 12013756563)) (node (lf 1515577) (lf 6862999539014284247086) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9298239989218691383372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582645) (lf 8560027918612425900046) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241296397) (lf 136348502523958) (lf 13959413840) (lf 6241296397)) (node (lf 12819243169) (lf 9298194936729743179822) (lf 12819243169) (lf 12819243169)) (node (lf 6376054863) (lf 9298194964217533874272) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 7010510426915794632724) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 138547391594580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 927843783054671926) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1022413883576811558) (lf 62129454243913) (lf 62129454243913)) (node (lf 3350935) (lf 846759199626461206) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 6051252716781923729434) (lf 1138823)) (node (lf 15637749927) (lf 1117015861816655968) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 1008919572671742006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063144) (lf 990910671921840216) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167751181) (lf 3424633) (lf 990879885260718112) (lf 5167751181)) (node (lf 3691421747) (lf 1026922976333217836) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 8855446063959214129210) (lf 123709085556881) (lf 123709085556881)) (node (lf 111225344864161882050265136) (lf 891789698342109196) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117657945956486) (lf 1135002772669693998) (lf 104466221613116) (lf 117657945956486)) (node (lf 94905178124558541550665754) (lf 7527109347266800336942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 9150666037728258162766) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 855762000834707470) (lf 2039929) (lf 2039929))) (node (node (lf 4228079631) (lf 1116994971095728186) (lf 4228079631) (lf 4228079631)) (node (lf 55531042054213) (lf 9150422829054728552500) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709823844560) (lf 1022398488803180558) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522845) (lf 891794096388620308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3490135) (lf 7010609509406131847194) (lf 1220741)) (node (lf 12550758563) (lf 1117019160485757030) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1117010363385823286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 7674485122781442850828) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 9060139013) (lf 8560181053094384680996) (lf 2214731791)) (node (lf 31339638464533) (lf 1117005965339246636) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 8412643151291691417676) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 81373390077966) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1116991672560844852) (lf 8560262132181328658494) (lf 10805780629)) (node (lf 4094124085) (lf 9150503890549486485550) (lf 4094124085) (lf 4094124085)) (node (lf 9150593986187843141784) (lf 1135032458745249876) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531562716496056) (lf 127552879132686) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6509830161) (lf 1035941170838618117) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 9298086853637220974644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 8559982887014198624278) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598021) (lf 3424613) (lf 127553684439066) (lf 598021)) (node (lf 34637904994319) (lf 1026916379263352876) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 1135043453861691446) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693613) (lf 6936651388628737638412) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 136348368306220) (lf 114360350015526) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 1117015860944044076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 8486511192379956658252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019663920054450) (lf 6125039686479826386958) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4093861909) (lf 125351036895237) (lf 127556503011396) (lf 4093861909)) (node (lf 4228341815) (lf 8855401021365870575662) (lf 4228341815) (lf 4228341815)) (node (lf 68725718556749) (lf 8855473100950141190230) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139544861982818492) (lf 7674566191972782178324) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88255274414891845003001860) (lf 125351037140997) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 9298167918430513791028) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288199) (lf 1022418281220735008) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473719) (lf 8560036930209727168534) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646745) (lf 3375473) (lf 855771896439357472) (lf 1646745)) (node (lf 8781505959783715651750) (lf 102258474139692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 9298086856935755857978) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 7674584201973245181964) (lf 7449731119) (lf 7449731119))) (node (node (lf 5704458261) (lf 95666572001326) (lf 120958090969136) (lf 5704458261)) (node (lf 66524279136281) (lf 8412526041208705155118) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441748119) (lf 1035941170838667342) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 91268994875406) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020239933452) (lf 138547525812278) (lf 127557845188696) (lf 10478164998020239933452)) (node (lf 12416589985) (lf 837768490630168628) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 9298194966416557129828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 96766955749396) (lf 3260681) (lf 3260681))) (node (node (lf 1035920284480454790) (lf 1026938369496236039) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214723) (lf 1026922976333217846) (lf 5302214723) (lf 5302214723)) (node (lf 62129454227529) (lf 15235153968) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260741) (lf 7969849206241004863510) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3260753) (lf 7010483408616565243930) (lf 1204363)) (node (lf 12416589993) (lf 1035953267547095140) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 1135020364117164086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052578913616040) (lf 15235481688) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112159649513604) (lf 3539321) (lf 127554087092256) (lf 112159649513604)) (node (lf 3959840803) (lf 1135009369000722476) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 8855464078357723643962) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074417) (lf 8560262104693537964044) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797335) (lf 927840488210939956) (lf 114361826410556) (lf 2214797335)) (node (lf 105016045559963) (lf 8264979110216524578862) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 1035945568885194836) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 7674728318260832927758) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375530511) (lf 963882479503720524) (lf 6375530511) (lf 6375530511)) (node (lf 97926681115941660810297348) (lf 7896125296833490157620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709555343520) (lf 1022405086275698708) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522847) (lf 972858889681436692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 188423) (lf 3227993) (lf 855768597904474138) (lf 188423)) (node (lf 33538393350181) (lf 1117024657037197317) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1080987063388209206) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 5903624713299868942348) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 95666437472300) (lf 127554355527716) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 125351037141036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 963882476215369804) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 7010438366023221690382) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 1135006071070359604) (lf 1044939574134685758) (lf 14563942553)) (node (lf 8389107771) (lf 8265069182209072152622) (lf 8389107771) (lf 8389107771)) (node (lf 14765670602) (lf 1117024657037197396) (lf 14765670602) (lf 14765670602)) (node (lf 2072701) (lf 7305586274501646270484) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 1080977169192976462) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1080962874132299828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 1022405086678351898) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457327) (lf 6936696430122569564182) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3359079) (lf 91270202834976) (lf 1187975)) (node (lf 91277957943850287122137102) (lf 98959670804524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 8265060181606887161914) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 8117243009348296425484) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 95661135872005) (lf 127554489745446) (lf 1543675923)) (node (lf 34638441930775) (lf 1117018059967332396) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 8486529206778466173004) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 7010483402019495477262) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241624091) (lf 126452897726518) (lf 8560262136579375169606) (lf 6241624091)) (node (lf 1564859) (lf 8855446057362144362542) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 9298239994716249522262) (lf 15101305037) (lf 15101305037)) (node (lf 1949886) (lf 6936714443421567451156) (lf 1949886) (lf 1949886))) (node (node (lf 1026913085091496068) (lf 126452763508820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 9298185932829023305780) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 1022435873407041568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 8560081966206000955414) (lf 3277113) (lf 3277113)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 882793494203629600) (lf 5033271307)) (node (lf 26941189365777) (lf 117653515976748) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192777) (lf 1035930175722389562) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 8560036924712169029644) (lf 16175194287) (lf 16175194287))) (node (node (lf 83572884127876) (lf 1008901982968873006) (lf 103366441533496) (lf 83572884127876)) (node (lf 11511308765289750265880) (lf 9297969756748374245422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 8265105228598277226574) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 7010591488410552565774) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813711) (lf 927843786880041018) (lf 2214813711) (lf 2214813711)) (node (lf 104466222547104) (lf 1008905279020384308) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332555800609) (lf 9298240003512342544486) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 101165002326036) (lf 3244301) (lf 3244301))) (node (node (lf 2751782949) (lf 1080981565829988357) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 1135009369000722486) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404901) (lf 15235252284) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548871) (lf 3440973) (lf 936831192174034966) (lf 548871)) (node (lf 7046766629) (lf 1135024762163740677) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 1026932871938015286) (lf 1663115) (lf 1663115)) (node (lf 136904835915945) (lf 124807858077766) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403045515) (lf 3424627) (lf 8560181050895361425440) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 136347495350316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 8412679170193105797178) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958063) (lf 8117414146134136815628) (lf 1958063) (lf 1958063))) (node (node (lf 5838675991) (lf 1080959575597105157) (lf 118759604551736) (lf 5838675991)) (node (lf 16711622825) (lf 963865983540707374) (lf 16711622825) (lf 16711622825)) (node (lf 1108003719927611542) (lf 9298122896727891165262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 846754801579950094) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612439) (lf 1008908580038639674) (lf 6375612439) (lf 6375612439)) (node (lf 13356277955) (lf 7527109350565335220276) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600452128) (lf 1022407284762116108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 8117414150532183326740) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3473749) (lf 87971265249306) (lf 1597603)) (node (lf 3154485291) (lf 1117018059967332359) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 131948912214070) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 15571116136) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3416479) (lf 6936804524210208047140) (lf 783705509597364358)) (node (lf 12550824099) (lf 1035940071326973996) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 9298194943326812946490) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 127552744914956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825475609) (lf 1008905281503756340) (lf 127555966140476) (lf 3825475609)) (node (lf 855787295844221098) (lf 9297996778346138517550) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136903762043033) (lf 1035951066443415636) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238713) (lf 936826794127523854) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613844508694) (lf 1135019265209892940) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1026930679425286276) (lf 9150503893848021368884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1022435872601735188) (lf 1892579) (lf 1892579)) (node (lf 3326245) (lf 127553281785876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1368199) (lf 3408225) (lf 114359544709146) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 1135043454465704056) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 43435743043599) (lf 1117018059967332406) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 666609716973174796) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 112155286667269) (lf 7674674288259443916838) (lf 9731956877)) (node (lf 134702591025301) (lf 1026938369496236076) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 1135019264605585484) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 82472901722126) (lf 2007219) (lf 2007219))) (node (node (lf 12550627467) (lf 113258757996598) (lf 108864805060676) (lf 12550627467)) (node (lf 12685107381) (lf 1008901980485746734) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 5903651739295679725588) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013854883) (lf 1135020364117164037) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 8855401024664405458996) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 972862188551864346) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 8560009908611962896406) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253509) (lf 3539303) (lf 8560081971703559094304) (lf 1253509)) (node (lf 105015240155303) (lf 963869282075574316) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 9298077849736501100602) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 84671790792716) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 837765197128482862) (lf 855780692532379696) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 1135039055815114796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 9150621000632472748108) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564565) (lf 87970459942926) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241394701) (lf 136347495350277) (lf 972891875030270032) (lf 6241394701)) (node (lf 12819341473) (lf 9298185929530488422446) (lf 12819341473) (lf 12819341473)) (node (lf 53332690001999) (lf 9298185957018279116896) (lf 53332690001999) (lf 53332690001999)) (node (lf 3482023) (lf 90169885884436) (lf 3482023) (lf 3482023))) (node (node (lf 56628540153895) (lf 136348368306260) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 9298239976024551850036) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 1022408385884373028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 101165136543766) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1044917583902130198) (lf 1204357)) (node (lf 11342766245) (lf 1026943867054456839) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1135019264605519926) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1044959922079203408) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624369291) (lf 3252619) (lf 972865486751203360) (lf 13624369291)) (node (lf 16174686353) (lf 102260219002924) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573265) (lf 9298122885732774887482) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 7674728317161321299980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83573018345606) (lf 1116988374160179246) (lf 7969849227131725791292) (lf 83573018345606)) (node (lf 34638710399027) (lf 1080959575597170734) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526963769431) (lf 9150611994532729618510) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023655) (lf 7305766415188206534670) (lf 2023655) (lf 2023655))) (node (node (lf 1812127759) (lf 1035930177802911802) (lf 1812127759) (lf 1812127759)) (node (lf 14161600707) (lf 8264979113515059462196) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1022435872064864268) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440925) (lf 7305793440084505690132) (lf 3440925) (lf 3440925)))) (node (node (node (lf 303109) (lf 3408215) (lf 8560081968405024210970) (lf 303109)) (node (lf 3959775243) (lf 1080990363332509798) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629901) (lf 1026938369496236086) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133264657432618) (lf 6493893502061884063756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927837190347636870) (lf 3539325) (lf 103365099356196) (lf 927837190347636870)) (node (lf 31339638579221) (lf 963883575726948396) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151123) (lf 927853679062138956) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 7674512145478718750734) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 1035926879268028468) (lf 936853182406590526) (lf 10805780631)) (node (lf 855786745484361882) (lf 8265060175009817395246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008925627905540248) (lf 1035953265466703956) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933496) (lf 990869989656068110) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 1008919575289135182) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 8486430114392524308532) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 15234924564) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 7231817313704694988822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 139269) (lf 3514795) (lf 120956614574106) (lf 139269)) (node (lf 26941189349415) (lf 918829986595848236) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1135033558256894006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 5903633720499123699724) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 126452763508780) (lf 103365233573926) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 1135024762163740716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 9150548943038434689100) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859795) (lf 8117261024846317568014) (lf 1859795) (lf 1859795))) (node (node (lf 4093911067) (lf 117656670355510) (lf 118760409858116) (lf 4093911067)) (node (lf 138551150198964) (lf 1135002771931168814) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725987057741) (lf 8855464093750886432854) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104597409980) (lf 6493974571253223391252) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 55528894341157) (lf 117656670355540) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 8486511179185817124916) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 6494001593950499291158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384593) (lf 3506539) (lf 8117414157129253093408) (lf 1384593)) (node (lf 105015105904783) (lf 1080962874132037676) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 8486430117691059191866) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 8117288045344570212364) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 927837189676056622) (lf 108863462883376) (lf 14161240211)) (node (lf 31339772813353) (lf 7527082325669036064814) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511405016791359471638) (lf 9298276018015710412876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114405) (lf 90169483231246) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241624085) (lf 138546787041285) (lf 127557308317776) (lf 6241624085)) (node (lf 12685090993) (lf 9150666020136072118318) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 7305658332095684329492) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 138546787287047) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 102260219002934) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 1022425978204897318) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 103364159832086) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 6125039693076896153626) (lf 1204359)) (node (lf 11879653541) (lf 1117015861950873696) (lf 11879653541) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 1026933971449659446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 124809066037336) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 120957017227296) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1035930175722176556) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 9150593969139103825978) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 8560181039900245147660) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117657878806662) (lf 98964972421172) (lf 7969876248729490063420) (lf 117657878806662)) (node (lf 94905178124558541550600218) (lf 7600896323561772761134) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865689) (lf 9298239990318203011150) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 8560145012202737745934) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563279) (lf 1135009369605242938) (lf 6375563279) (lf 6375563279)) (node (lf 55531042086981) (lf 9297996781644673400884) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 1022431474152505358) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359007) (lf 8560181044298291658772) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1351813) (lf 3539287) (lf 846761398649716762) (lf 1351813)) (node (lf 12550758539) (lf 1135033558256893957) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1135024762163740726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941675) (lf 639588119208902668) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 9060384773) (lf 114360215797796) (lf 3288473615)) (node (lf 33538661720085) (lf 1135020364117164076) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 8486430127586663841868) (lf 1728707) (lf 1728707)) (node (lf 1007715) (lf 5903633721598635327502) (lf 1007715) (lf 1007715))) (node (node (lf 12416393365) (lf 1116991671687872519) (lf 118760007204926) (lf 12416393365)) (node (lf 68723570860085) (lf 9298077843139431333934) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454455960) (lf 1080990361923141716) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121530463204868280) (lf 5682272796012252938260) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813465) (lf 1035941172919189582) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 963869282075836468) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132933) (lf 124804636852246) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359023) (lf 84672461881366) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598057) (lf 3457381) (lf 7674584212968361459744) (lf 598057)) (node (lf 34637770711055) (lf 1080959575597105196) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 7600977394952135344186) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501005) (lf 7010438364923710062604) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 138547391594540) (lf 118758396592166) (lf 14027071633)) (node (lf 31339772796967) (lf 1135030259721961516) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 8855446073854818779212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 6493974567954688507918) (lf 2007157) (lf 2007157))) (node (node (lf 6241345557) (lf 125353251864630) (lf 936857580453101638) (lf 6241345557)) (node (lf 4228341807) (lf 9150548926545760272430) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 9150621006130030886998) (lf 6241820749) (lf 6241820749)) (node (lf 2015470) (lf 8117288049742616723476) (lf 2015470) (lf 2015470))) (node (node (lf 125906229436579) (lf 125353251864660) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 8486529193584326639668) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 1022420480244023328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 91269531746326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646761) (lf 3408241) (lf 104464342564896) (lf 1646761)) (node (lf 8781505959783715651726) (lf 112155286749228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 963872580610719802) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 90169349013516) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704687637) (lf 963865983540641797) (lf 11811930160) (lf 5704687637)) (node (lf 66524279119913) (lf 8486313017503677579310) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415303) (lf 1080977167783460942) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 7010555459613533536270) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164998019837231116) (lf 918836587491065914) (lf 14764720220) (lf 10478164998019837231116)) (node (lf 855787295642878112) (lf 918833285130797108) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690018337) (lf 9298240002412830916708) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293449) (lf 6936804515414115024916) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583082487942) (lf 1035945568885194757) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302214667) (lf 1035930175722176566) (lf 5302214667) (lf 5302214667)) (node (lf 62129454227497) (lf 12348842040) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342661) (lf 855766398881218582) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3342673) (lf 7231844337501482516506) (lf 1335435)) (node (lf 15637815465) (lf 1080989262411497477) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 117653516222518) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 14764761180) (lf 909421) (lf 909421))) (node (node (lf 112159850864772) (lf 3187075) (lf 6936723459416915230756) (lf 112159850864772)) (node (lf 3959840787) (lf 927853678659469356) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 9150611983537613340730) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 118756651761676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 98961684070405) (lf 8560262131081817030716) (lf 3825410071)) (node (lf 103916399648923) (lf 8412553062806469427246) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 1080981565829988436) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643491687329514818043960) (lf 882783598598979598) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375858199) (lf 1035940071326973957) (lf 6375858199) (lf 6375858199)) (node (lf 97926681115943860034904068) (lf 8265060178308352278580) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013430876934635680) (lf 1022413882368851988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178789) (lf 118757188632596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3277145) (lf 8560145018799807512602) (lf 319495)) (node (lf 26941055082509) (lf 1117024657037197319) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 1117015860944044086) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859787) (lf 6051198665889813790732) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 98964972404780) (lf 8560081975002093977638) (lf 5435957261)) (node (lf 103915996995749) (lf 131948912214060) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 1008918473160163404) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 7231799294908138962958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 102263507337270) (lf 12751454270) (lf 14564139161)) (node (lf 4094074925) (lf 8486430111093989425198) (lf 4094074925) (lf 4094074925)) (node (lf 14765670554) (lf 1135039055815114836) (lf 14765670554) (lf 14765670554)) (node (lf 14020088513050675347548) (lf 7674521155976508391444) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532131) (lf 1080977169327194190) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1116991671688134708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 1022418280818081818) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506479) (lf 7231844335302459260950) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1253511) (lf 3408231) (lf 7231916398394055458848) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 837768490630152236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 8412634134196832010298) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517101) (lf 82472767504396) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 95666437537838) (lf 7969822198936891752496) (lf 10134659219)) (node (lf 31339772698647) (lf 1080990361923141676) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 8855464088253328293964) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 7231844330904412749838) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214764557) (lf 131948911968261) (lf 118760544075846) (lf 2214764557)) (node (lf 1564847) (lf 9150593962542034059310) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 9298276023513268551766) (lf 16980386013) (lf 16980386013)) (node (lf 16510730430) (lf 7010501419716539875348) (lf 16510730430) (lf 16510730430))) (node (node (lf 8412526037914533249156) (lf 126452897726548) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 8855473082258443518004) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 1022438072430329888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 96767089967126) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9597722763) (lf 3506545) (lf 8560172043696106668064) (lf 9597722763)) (node (lf 62125695688749) (lf 123151745204268) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 1080966172667183162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958119) (lf 7674638245168773726220) (lf 1958119) (lf 1958119))) (node (node (lf 810731505810817156) (lf 1026916379263352837) (lf 855785090578890808) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 837765192095285294) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270019068102) (lf 8412679181188222074958) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147479) (lf 828740403070435342) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128795) (lf 102263507550266) (lf 4228128795) (lf 4228128795)) (node (lf 104465954111648) (lf 1026919677798301748) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555735073) (lf 9298276032309361573990) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195157) (lf 7010609506107596963860) (lf 3195157) (lf 3195157))) (node (node (lf 3288670247) (lf 1080981567239487574) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 927853678659469366) (lf 13893198019) (lf 13893198019)) (node (lf 136904835916005) (lf 972881979761164350) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260743) (lf 882787996645490710) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548875) (lf 3457357) (lf 114359276273686) (lf 548875)) (node (lf 3825606697) (lf 1135024762768031830) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1035940071326974006) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 15235334214) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3473779) (lf 108862389141536) (lf 11476787339)) (node (lf 11879702697) (lf 138546787041324) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 8486466146488078221370) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040714415) (lf 846753702068322316) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838659603) (lf 1080959577006932014) (lf 120958627840056) (lf 5838659603)) (node (lf 16711622809) (lf 1008901980485500974) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 8855446074954330406990) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 8560136005003482988558) (lf 2040055) (lf 2040055))) (node (node (lf 4228128783) (lf 1008908577555300359) (lf 4228128783) (lf 4228128783)) (node (lf 13624713411) (lf 7600896326860307644468) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 1022418279878557708) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211543) (lf 846758100114833428) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 90170288537626) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1135032458745249797) (lf 3959791659) (lf 3959791659)) (node (lf 130306960662733) (lf 136347495596086) (lf 130306960662733) (lf 130306960662733)) (node (lf 909387) (lf 5460875833932270125068) (lf 909387) (lf 909387))) (node (node (lf 927820697673220230) (lf 3441021) (lf 7010591500505180471332) (lf 927820697673220230)) (node (lf 12550824083) (lf 1080976068271767596) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 9150666026733141884986) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 5534689832924518449166) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 1026919677798285317) (lf 7674737351848366751806) (lf 5972959257)) (node (lf 855787295844221082) (lf 7600977388355065577518) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930377) (lf 1080987063388209236) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641107641) (lf 114358739402766) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613844508686) (lf 113255335444485) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1026932878448541828) (lf 9298077846437966217268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 1022438071625023508) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 5903651740395191353366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3440993) (lf 8560262112390119358490) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 810743593928343596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 1135032458745249846) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194661) (lf 8559955859918876213260) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 112159112134700) (lf 101166210285606) (lf 10805715087)) (node (lf 134702322458773) (lf 1035945568885194796) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 8265105227498765598796) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 5903651735997144842254) (lf 2023651) (lf 2023651))) (node (node (lf 102264984453258) (lf 5637586949) (lf 8117504248913009967172) (lf 102264984453258)) (node (lf 16980091067) (lf 1026916379263664174) (lf 16980091067) (lf 16980091067)) (node (lf 53332555767885) (lf 9150593984532266614870) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664395965) (lf 6936669407425293664276) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8338730055520019054755) (lf 1135020364721520718) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 9150548929844295155764) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1022435873004388378) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 87970996813846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3359083) (lf 96767761055776) (lf 1384581)) (node (lf 97318524477583) (lf 1008905279020367916) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656526) (lf 927843783457488954) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 837765197262700590) (lf 104465416306736) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1135043453861691436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 9298194953222417596492) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 7010501416418004992014) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241624097) (lf 136348368306230) (lf 118761215164496) (lf 6241624097)) (node (lf 12819308721) (lf 8855473078959908634670) (lf 12819308721) (lf 12819308721)) (node (lf 6510338135) (lf 8855473106447699329120) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 56628003266595) (lf 136347495596039) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638012101) (lf 9298276004821570879540) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 1044959919126413348) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506491) (lf 7010609507207108591638) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 10067099670) (lf 1335429)) (node (lf 11879653543) (lf 1026943869403299936) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 113255335444534) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803241) (lf 13959454800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 8560262115688654241824) (lf 7453250302387237781643)) (node (lf 1080961229026295952) (lf 963872580610506796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 8412724206189379584058) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 882782499087351820) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963853893275631750) (lf 1135002771930857477) (lf 855787289602146364) (lf 963853893275631750)) (node (lf 34638710399003) (lf 1116988373153005614) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348761) (lf 9150621001731984375886) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023639) (lf 7674701296663068655630) (lf 2023639) (lf 2023639))) (node (node (lf 4228079639) (lf 1080966174076698682) (lf 4228079639) (lf 4228079639)) (node (lf 8338874188302428700867) (lf 8412553066105004310580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1044959917515800588) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473693) (lf 882786897133862932) (lf 3473693) (lf 3473693)))) (node (node (node (lf 565253) (lf 3424599) (lf 96767358402586) (lf 565253)) (node (lf 12550791339) (lf 1117019159478976517) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 1035945568885194806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 7010402336126691033100) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3383707) (lf 7969849213937586257956) (lf 1187857)) (node (lf 33538930286629) (lf 1026933971449659436) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 7896134317226884448332) (lf 1761491) (lf 1761491)) (node (lf 958515) (lf 666610816484802574) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 1080962875541815348) (lf 114361960628286) (lf 12416393367)) (node (lf 1548349) (lf 8412634127599762243630) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570648) (lf 1080989262411497556) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521802424) (lf 120955809267726) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 794657) (lf 1026933971449659397) (lf 794657) (lf 794657)) (node (lf 98530627489893313900199942) (lf 8855364995867386429492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 1022425977131155478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 7305604289999667413014) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204805) (lf 3375461) (lf 1044919782925385754) (lf 204805)) (node (lf 34637904994343) (lf 95663149137964) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 1117024657037197366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501029) (lf 6124994649384040972300) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 131950321729580) (lf 104464745218086) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1026943867054456876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 9298122895628379537484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 693632414249074702) (lf 1859763) (lf 1859763))) (node (node (lf 6241394715) (lf 123154228576310) (lf 120959433146436) (lf 6241394715)) (node (lf 1564735) (lf 8265105211006091182126) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 9150611998930776129622) (lf 6510321741) (lf 6510321741)) (node (lf 139104597278908) (lf 6789122476433113088020) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 88253503491431971867082756) (lf 123151745449991) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 8855446060660679245876) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 10335576090) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 6936723451720333836310) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646737) (lf 3539307) (lf 846764697184600096) (lf 1646737)) (node (lf 105015105872015) (lf 1116991671687872556) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 8855364999165921312826) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 720652912501719052) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 95663149137925) (lf 114361021104176) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 7600869301964008489006) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215052822) (lf 963883575726997582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114357) (lf 7010510423617259749390) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241624077) (lf 138547391594550) (lf 120960775323736) (lf 6241624077)) (node (lf 12685090977) (lf 9298239972726016966702) (lf 12685090977) (lf 12685090977)) (node (lf 53332690051161) (lf 9298240000213807661152) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 6936768486617095995412) (lf 3211529) (lf 3211529))) (node (node (lf 783718705347707014) (lf 1008923973335646294) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 963872580610506806) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1044959919260631078) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195205) (lf 7305766419586253045782) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 6493974574551758274586) (lf 1335431)) (node (lf 12416524453) (lf 1135030260460388448) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 1080977167783411766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 1044959922616074328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79174300680324) (lf 3473785) (lf 1044923081460269088) (lf 79174300680324)) (node (lf 3959873587) (lf 1080966172666970156) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 9298167921729048674362) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 108861046964236) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 837768495663366196) (lf 107764756545596) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 837765193840148526) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 9298276019115222040654) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164312) (lf 104463134605326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858203) (lf 927853682484691020) (lf 6375858203) (lf 6375858203)) (node (lf 97926090784102505085681668) (lf 7600977391653600460852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709823844512) (lf 15234875406) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408159) (lf 108861583835156) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1613957) (lf 3178841) (lf 103364428267546) (lf 1613957)) (node (lf 837765199679471754) (lf 1135033558861054054) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 1026943867054456886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958115) (lf 78074720927756) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 8926167047) (lf 118758262374436) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 117653516222508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 8855365009061525962828) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 6789077437138304417806) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 1116991672695062580) (lf 990896377935134782) (lf 14563877013)) (node (lf 4094124077) (lf 927837186387722286) (lf 4094124077) (lf 4094124077)) (node (lf 14832787611) (lf 1117019159478976596) (lf 14832787611) (lf 14832787611)) (node (lf 1024123) (lf 5903633724897170210836) (lf 1024123) (lf 1024123))) (node (node (lf 15100813457) (lf 1035941173053407310) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151171) (lf 1008905279020630068) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644037) (lf 10067140630) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408175) (lf 6493974572352735019030) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 6494001599448057430048) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1116988373152940076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 918836584202731578) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 7674521151578461880332) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 810743593928343557) (lf 120957419880486) (lf 14027202705)) (node (lf 31339772796951) (lf 1035953265466703916) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 9150593979034708475980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389599349) (lf 6789122473134578204686) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093861901) (lf 125353386082358) (lf 114362497499206) (lf 4093861901)) (node (lf 4228309039) (lf 9298122879135705120814) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 9298194958719975735382) (lf 8389369941) (lf 8389369941)) (node (lf 16510730430) (lf 720657310548230164) (lf 16510730430) (lf 16510730430))) (node (node (lf 125906229469349) (lf 125351037140999) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 8855464075059188760628) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 1022425977802244128) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211577) (lf 7010555464011580047382) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7379454317793767374980) (lf 3441009) (lf 7305793446681575456800) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 113254932594732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 1008908577555513402) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974511) (lf 6494001588452941152268) (lf 1974511) (lf 1974511))) (node (node (lf 83418980840614172431630340) (lf 963865986695086126) (lf 127555160834096) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 8855247898978539700270) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 1117005965339295822) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982748852) (lf 8560081961807954444302) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10478164998020239884300) (lf 927843783054671877) (lf 127558113624156) (lf 10478164998020239884300)) (node (lf 104466222612656) (lf 927840484519755828) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332689952801) (lf 9298276031209849946212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 7010591491709087449108) (lf 3326217) (lf 3326217))) (node (node (lf 1035923583015338118) (lf 1035945570965700694) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 1080966172666970166) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 15235219512) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162439) (lf 8560145016600784257046) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 8117288053041151606810) (lf 1597579)) (node (lf 15637881001) (lf 1080989263820882020) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 123151745450038) (lf 121509793849485) (lf 121509793849485)) (node (lf 893027) (lf 15235514460) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3219847) (lf 8560036937906308562980) (lf 1171471)) (node (lf 12550840499) (lf 112155823800364) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 9298185936127558189114) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 990868890144440332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 98964972666932) (lf 118759872987196) (lf 5972893719)) (node (lf 103916399583387) (lf 8486340039101441851438) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930391) (lf 1117010363385823316) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496542763149099064) (lf 107761669537806) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375858191) (lf 1035940073407561804) (lf 6375858191) (lf 6375858191)) (node (lf 125907840311491) (lf 8412634130898297126964) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1022418280415428628) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 990873288190951444) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3342681) (lf 104463939911706) (lf 581639)) (node (lf 33538393350157) (lf 1135039055815114757) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 1135030259721961526) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 6936642381429482881036) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 8925921324) (lf 96768163708966) (lf 3288604689)) (node (lf 103916265447573) (lf 136347495596076) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995625029) (lf 1035940071327039564) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 7305586271203111387150) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 102263641554998) (lf 127556100358206) (lf 1269787)) (node (lf 68723570810925) (lf 8855364992568851546158) (lf 68723570810925) (lf 68723570810925)) (node (lf 14765605018) (lf 1135043453861691476) (lf 14765605018) (lf 14765605018)) (node (lf 14020088513050675347516) (lf 8117243013746342936596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476967587) (lf 1117005965339246597) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 846761398985261082) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 7674566193072293806102) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384583) (lf 3424615) (lf 7674638256163890004000) (lf 1384583)) (node (lf 97318524510375) (lf 918833285130780716) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 8486421110491804434490) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177933) (lf 5903651734897633214476) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 95661135872007) (lf 8560118009296671146032) (lf 10403094675)) (node (lf 30239992635415) (lf 1117019159478976556) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721031) (lf 9150611993433217990732) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 7674566188674247294990) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911061) (lf 131950321729590) (lf 120959567364166) (lf 4093911061)) (node (lf 12819325103) (lf 9298167915131978907694) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 8486529217773582450784) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 7305649324896429572116) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682161262724) (lf 131948912214021) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 9150620987438333214772) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 124805307940896) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 6936804516513626652694) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3539313) (lf 107762877497376) (lf 10403029131)) (node (lf 62125695688745) (lf 125351036895276) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 1116994970223018042) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 96766418878476) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966046916740) (lf 1026916381478387758) (lf 104465953177656) (lf 98966046916740)) (node (lf 12416622761) (lf 918829986595913774) (lf 12416622761) (lf 12416622761)) (node (lf 972895731106496662) (lf 8486466157483194499150) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147447) (lf 8560117990604973473806) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612443) (lf 963872580610506757) (lf 6375612443) (lf 6375612443)) (node (lf 103366442483872) (lf 1035926877187260468) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332287299617) (lf 9298276037806919712880) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 7231970434992514236436) (lf 3227925) (lf 3227925))) (node (node (lf 3825541159) (lf 1080981567373705302) (lf 3825541159) (lf 3825541159)) (node (lf 1695947) (lf 112155823800374) (lf 1695947) (lf 1695947)) (node (lf 136905372803303) (lf 15235317828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 891795195900248086) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p31096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc241dc83b250f223440c47a1911a1e82942c0cb00ed4a0e144837ca5030a341458076a4ff089c19c8314a4fb12bc1c683baa4f71a0c1ff92798eba49de364853aa4d714fc29e863924d549962a89264a45f1a1491752758e1a19f43ab525f8e0a497a921d2430ead20be44a882e8ecb1d9449b8b928ecb49dc5de876517ce49d45e38a6f0e9215745e8852b066e142488f52778eca2f9c3308bd90cca2e943198bbd072a24cc29d84b5074e15548a752758eca2f9c5378665174a19745f1866117b218cc49984af0a762ef43a4855d072a2f4419b84792236445c1f183a8902b213440a421b827a086c06b80768fd31fb43f447658eca29ba938c7d3242b21ec4304765a4e222bc45092150ec949ce295850922e149c619c87df044e2e0c937c739052e0d4c188526d893e2282935c6c90eb91d9639c86450eca1d0a934d2210c85499e4528844a4cb06bc2c2480d915e2032903c5a1240d498e06480a6a4c318f43668540a4bf0424174525d875a172a92dc65d0e9946ae2a78659012646aa92cc3e700ed495e23685e10d4549568f580568fb322343ec525381423cc2420c869114a203a3eec8410fb949461af875aa49f175430b476b8ed61eaa926c65f0d45490e3658324a47f21ac31652338cee1d52747c55d249a18cc3a8493786b6490c7479233126e24cc91f8be7249e48548ba524f92663a3c9218a6f028a48cc2ad8ba50136024c751523f8aba0d1c91f924d0c820c92926c55d0e9e492e361853aa48f04248075243a48608d420285430da20d6c1965243a46624dc499922524860cb492383ff07f22ec45d2835914de026c57c80ad0126028471a52498e1e1d52923c9372466150c36484af096a2f1c3aa86830cfa2ec45ef83c3248b0eb48b052438c8208cc8be52258da20a9415392250a8548fe36882a5244e14ea91ac6e117791d863b088a2a3ef1dac450873ea3db08bc1ac83289d1f47b41a391ed246a157c5d28bbd23ee48cc8e1874d0d8a48fc5d28bbd17b20e545e881af126629bc04d80931d1d48fe11a814506553a3e7378e8f075248f60378073037147de5e881af23ee47b491986450cc219745378bd917c6024c1ca84790836200c3b088450b0948d68fb923322e947de5e8854b177947b65e88be723ee48fc5f3873717a248cc49a8931248648f484c923506e20dbc45190f522121d8442291eca48748cc1ad913ca48319dc3ad523f835e2f4291ec34f2479212e0508f128ecf1d9c425523da4762be41ab8b82a47708bc19286cb24731a143ae51ed840e16142c180c307aa04a402b91ed05f948de0728114a46b0cbc91a452f8a1213aa295c52b00e614ba91aca6f0cae1d0a8f9d1f30f6948ce919835b0eb548ce9188bc70d0615ac5d852318e1e140e1ad875889ff140c36484fe8b9f16842e7522f86be1d5a916c213041a16fa433c76b10ce18b2915c7450c5a22844578866a45310149125227811a050c912c403004d488e2f185cca443169c2d48026900f21ec403521f8ac219943a844178c9a11c41f88093082d4876348921b9146229443a52198c9a482434892178f6a22bc43952158aae2ef2909c5a30de219842df5211a0ea3e2c0ae8e8a8f7f09f434a4765867229ba222c5a10fc21f943b087650f6e2174435825d0b9e111431647698ed21efa907c5cd241b1ee442fc89510bd482e1148256a413089413e8256a40f0eb42e7520590c221ec41852038c561132900c229052e0c628ffc131021947f625384e8a3f712bc29d51f98a8a14ea8fbc549177947d62578504a3e722bc45051f190f61eea087c0ad0156006c035810ea3df0bec02b91ed8fb647ae4388772a3d30e141de42d3806a08340de81dc85930b2436282d2a3cf12bc29e40e181c6038436951e5853e0c928f1c0330dde04028f0c6cb0da213f2840c3cb07aa42028ecc5d507c2476283cc1bd03b541de83b83c9078e41e283bd081079e41da842c6630cbe185283ed1e1210a0f1c83e51e1879a0f4c83b51df8cfe0fdc32151d9808a47628eec045042201da07cc0df01f1476e1fc8642a3b307cc01283bea3af011c1f08076a3ab426c346908aa3a7169438686d2a3a3037c16080f8a39f0c6c0a340978062025a3cfc89f0f3d47361068045037a07ca132c2652397011410781f48fef22743fb51c98e0e47128e3c48f00ed06ae18c81ab0f2f1f844528796a38b1a141ae8756834f0d5405081a68ec7073419e8762a3871984378874ca3830c141838076a37f46f43a288a10ed61f7c44083110c521af28dec61f0c4a46ee35e83112373221444a87e2a36f037407f47638aaa0e5437280930b3e16cc4298763236b1ebc40291910c5610628d9c06b0a5946c6404862d0ece21b28d7c68708d546b620183bc893f22bc3ef4499893201bc24f51ab88de0fc420b51a98c8208cc11a917da2fa150a8d3c46f0b09464632c9190a34b0a7c16851a38a1216028d0c5a30b793d6e19e81cd01ea3d6a8cfc303059946761f2872aa33712bc8ccc3ff0a75465e1ff8542a32b1b8c32b833f0e7d464e45287e0a323024c124518f852a0c428c6c3150c4a1cfa8c5c1af0b0546261ff9187895e150a8c2c6d70caa1cfa8c1c38507b61bb41d25181812605ca8bfc547099d45f625a84b7004d45ee1c583c2889315941f883ad0891184e114822714ad184630880750c25) (ReplayFast.packedGroup 6 0x1a2e37d916d0d16044c8088e230dae2c1498a85070e2e225c43d88610b96139c8bc5315a61a2c12989d307261e044c09893030d1a440c38a9166a61f4c3c85f90e105ba3f72987d02d0d1a440c16e9006a60f436c88582dd202248dc089812d022a01ac982d31921353f6e0fa8619260a01ac7ed8d7b16de314498981e9246e04b408a801b014a434e814905b02f63bca7edcfdb16e2314c6be81e9217e40b686d868d21a53f6e0359307260604ec0989315189a17a47ed906502f206048168ef7261302140525307a61e4c2403585e9260e48dc096811523aa4c6600d80a5262f3ccc0bd9052a61707a42f490daa60b07d430c811326264c2c9829315189a17a487b5315a1be17a46ab81091fb9437e85e90df05ba3f6a989cd7b16de31449888d5aa617044c9858b711aba314c6be931183d204247ea530b82264c2c987cb1104fa2a1a986d01122e613848bc530ba60e4c265b5827d15c14c1e2f490db03d22d5c0849010a60b2dc46ae8c531afa3f3608481e91f993f4e0f48fd2a60743dc878871521c14c06234846707160efa1c6c3bf0b4e0e3436952fb9c9a3cdc0a88fa681df1b4c07792faa5ff18fc11a82330da612c42598026a5fb41c488d857f223d4bee31f863d011e48828d6c0cb08aa4bda229c45323594be636086c70e554bde04480a6a5eb1bb4303872aa5e7194c0e682428e6b1cd402384fea5e30fc4237844ca5df3c5c12890cea5db1bb48ce85bca5d31c2c28086c30e5d4a7600f840125391cd638584ff0a020e341de47338e661afc39a52e58b3a4a8e29392a2a58f04c4097872ea58719e47cfc3f708cd3a7e74f816102ca391274fcf9f02ba3a7a95acf13225a10fc89452679d8e38ac0a88eaaa03b3b747de818d2039407e80f8fc1031a3b828fbc679090e1a9a84ec30305910fbe8e483ee931b228445787df24dd10262a2854087df4ad401b92ad00660164007803500ce4ba420486ef06064aac16482910d9607bc197872d0bfe17841f7834f25bd250645f88bb06a2230a1f7c7370f56195c1f7822706221f7c3f288af10f62284430894111fe1b7c3a2855711e125064a08955143623362d088cc92831cdc2cf86df0e8a21a4466855713b52336338870325dd21a62ab894887df195c39b8031006e262c472893d131a167c36f822503d219c438185cd10b6217445788a5109e228443483ef0b5d1eae46688bf1176230c2d086710e0607a411492c288131eac96f43ef8e8a18b42a283ef081210dc4ba49298b121eee93388a28f574ad497492ed0e6e00dc9568059001e019c1a7894103de17fc3d588d91252245c496859f0c9e08a414b831103d21c0c33887e5088a21ec3dd891a8f570164033800f256a4ba4976894103de17fc1a78737006e4ab48fb86570f5623fc4c58a1b044a463c2d081e90e0619c43f2844510f626c43ddc7bb10c219e412b909d0b991eae95a92e925da25048fb8293069e1cdc0e687ab11ca089c18887df115e4b9447847aba56a4ba4976894123ee073400786570dc6016403381ef069e1cdc11292c7231e1f7c45786770f554b1e0e685ff006a4b1c4c651f7869e4ba48fb52ef83d21732969c1e925a54bb69488917067e230a975c9750aa625f23b5c76b0fbd25069748940a3ef1b8c39b8037255a22ec46188c9231e193c8fb52d58d8613cc3974941922a0d3c39b8037255a1b8c49e895511ba463c32787df115e22843a285590a8a250496a52e986b64b7a96cd20d04ad250696c8940a5cf167c42787c30b620adc2f082eb0e594b9636f864f0b3e1cdc42787c3114216cc15d84cb0e894b8e36f864f25c31cdc39f45ff8b4a17fa96fc7072571429680c8f468fa3042444a87d105cd1eae2cf884f0f5616c4121909d8bc209e43524fc9a14a3f2416e909ca5bb21ec3d852dba15a3e2415990faa5b300c401b849108714b5e0a88dbaa5ab15444a747418e6e1d028c7c229231d4b4e08483ad1fa117fe2ff87090ce94b4613c8256a59f3d64966ce7102a24092965c67909161a9a964c87b102540667308e6902a24062730c14902ba39828fbd1f70fbd4aae019803525554b0639c822906a20c4295ad1c92569215642a887b0f914ad6960806700b24ad42ff800f03e2244451b803512de4b1e0f490a0a58b214c44a87aea5834ad42ff8a37122219c42f08037255a28a42cf8033006a4b1449d86ef06060b24167896f065e0d14148870303d223544ca85cd044a1ce41a892c0a58b00dc9568a29039a2352961c5cd25834a5418852bf8c761a9a907d1f10fc946e68dc86bc84b719c438181e9241e096a3dac8af0f694af60fd8deea57719e424586a2a57319dc3ab52b5a56a4ade35f92328ceb19d42ee52b58e0e19dc39686a506ce1d5a959c54723454ac62b1919aa55f19ec14486a4a55b168c37686070b794aae18182cea55321ec42a52a789024a1e9438056a517015c94581cea54b214c44a88a68f0b22743c252a38a5201da441c8a511061af2950c4e313551df644f877ca53f0cd4548529d877e11aa94dc49700ed4a6644a87d0a52f1b9c442c895110a1af23e2c8a50f894a5690a87e4a40b1c0427492050b951de644f8778a52704ec0698076a5230ce419a88bca51f035403b528d835a0dfa507c81f09a5282e5058a0f00ed4a2e3cf876ea513464c3e751eb80ae47ac41e5287a50e)) (q (ReplayFast.packedGroup 6 0x1f1e44a87c69047225441147f5912a214a3f5c7eb0fe920fe3f5883e903b1fac40e47ff8fd61ffa3f7c89f0fdd002644e80088d7b222c35e488191121af2437c8870d7921b644086bc8c5b21bc316477790da18b202bc77700ad1dd63ba80568edf1dbc02b476d8eda015a885c6690b42488a188c73906210c6639c831886271ce418943178e720c5a39ec7370e791d1639b87448e871cdc3a151018e6e46122d8c59f0b6116ce2cf85b28ec719643b14453808e114a87bc04125ed43b602191fea1bf1bbc95550798082498a33ac5a50ce940b624392c29fb7197c8fb4fd3808e49f273ac68524a12d862d1922c9617011c8f44add808648da4b4c20d20f1258610991d881f300cc07c495d80fe025a0f7c04503dd07c602281f083e701140f941f7808a07da1dfc047077d0f0e02383c2877b011c1de43bb808e0eea1e0c0470781228e023917a83eb01140fa41db806a076a04dc0310135071e2d481c6871f169c1c740ff806603fa07dc03301f502a602080a8815b010405645df8b4a177a435c033236d04460218110822b010c08a41138086044a055c0410155029602080a4814f010405340998062026204ec031013903f601980fc821b010c0864101806604022dfc5a30b7d170e2d185c28bbb16942ee45db8b4a176a0ecc03503b1078601a81e083bb00d40ee41df806a077a1d1c03707450e8601b83a0874f00dc1d343a5806e0e921d4c0370751204e39b91948b83168c2e045c58b4617123afc041235917b632d92ac850b00dc8c1407b822631446248c31161a01ec31786330bda088462788130782305c3af83ad00da43b40fa828521a1204e6278b0d02264c0423083bf003e009405281f7018e204c1428fdd21ea06148334813a1b2416c0c28fd48bdb204c2f6875f0c6618bc17948618ace210628691708bdb01b42f6861921ed204e31782208fc3210431642f3a6020bcc23045ed80da17b211dc23f047639d203dc77100f51f7e3838c310e661cb428386c3184a14b425384e9106221ec409845107e230243d8c55b0a751dc66188c490d060f0460b856b248901ee110807a822f1954604407b80f631246188b0d18a2257c0898c4f022e1b5c03687710c22168c3af8e2326011dce2868f2a8ee31c0433885a11c4a43dc8088e231e66094486d85cd03ee216c01288af077e223c8b184e30e2d01ee110807a8ebf2c346188c490782305c055873f814217be1d68f2280131d7c00445bd81861a2a03dc07b1862257c62781170a6231242f28c430b46257c2de871521aa47340fb922d216e008437a80fd17020acc7ce45bda20a142c612407b844201ea13dc4a718490886383875480f7312458681e70b9208040f185e10ce2168462887371862257c4b0895d0226313c08b88610bca17bc036822104a209341278c430392075c5c08a83067e195c13d873f0b7a465408e81071152228402b887b115e1db43d8886b0fbe2274124862d231e1d7c03d8bf700120d6c1c083bf22551cfe7628db91c4516f6780910105e7029400f83be822f18647ed811703ea044c03b82f30b7a35e46278b6d1f9a35622dec61910c10bce08981f505e635e46278b6d26223562179c5ed022607d41798b0d050a431c38a853121a90a1662485ef1862082405785c904a2093c2de873f050a04940828fc6850b25844ae80570ee21dcc44688710f821f6c142473f818e3c8c98083c0850b1cdc14282f706fa465419f88a1115e1f7c8c785eb86b62fda2decfe51e02031c835818522110bce2f6811303ea186439f82f316ce17ac2f285c91fca36e45b0900305de0efc57b83850dea16f2179c03d041202bc0f482511456354c0848fe5200e3b14179871507ae031402b90091cba1dc42998add111a15b4049881909051cfe7ea90c70e2a435429981b720b6061486c45ed822607d430c85ed1af2313c5b68d5902123f4a2f6c1130e6e07d430c86d70bda31246188b0d0df6404486d8251049e3ccc986913f018e141c84d871702f2224482988a506fe0c6c45187e1065e46345fb468b87924a9a2f6c1f50c324c1a2f5c10916a5045e0fa868b161601ac08b873f161e312c4b28969205a43dc2f585ed03ea42fc87785c921da0efc00f8023014a045477c80b721bd40b6816828104fe0944885868d0bd647bc881510ba2da442c79991ef014a0f2400f83bf22c51cfe035873f246e04b408a802300360efc052930320ce40bc0bd8ef8a60740b48ea93170d1a455c79385c904a22da2585c68b03ea044c03b80af0e7e2c3c625896512d22c2c87b85eb0bda437e87090df1fb92c2e089873f12d2259462580af04fe2c2c34685eb2206401c86fc11d23dd2c2e0898c330a624c3239fc73f261e437a39fd02d261e442c16e90108d1707d4345806b0e7e4c0c09d813120ce3f740c081791df24c24817473f80d64c4c8168b0b0e7e48dc096930502292c2e2f4868d161638441288f271c47029404380890c851cfe03586492022388c283813b026e426c7d2873f161609440bc8f332612414a39fc6d70e6e1bec38b8891114a228c0af873e9c474c5413e930d14f51a2e0fa80770d16218629893028d174c4c816868b0bd22c2c13e8a808d17044c36b86490e6e1a2c61786fd261a141c29981b70e2e0dfc448832f114a228c39f468b82261a2c1288f33018e426c808818522f1) (ReplayFast.packedGroup 6 0xd3c257853b0a8615142ad855d027e30942f58c08a48b1cd4420807b23d230c4922925d027204bc09e9099201e45c42cd818109c63cc422c9160a3ff0284790518f87e247fa39ad18f0e6a4c6a98fc55722e9463e39a918f18611cd6420807b0e16147c39a84af2312140498ec0e5263304bc08647358e161cd4097810d0966008c1de484180f630ec9169319189e47a461888410a1a04f48b851e9a40a1c3c8f45319987648b498c931ba31a491298ccc3b245a1c2c8c691e98fbe305c58691e9262f028403580ab1e614c560db91c0a6271b642f28718a4a708bc1924b81855200740a34941839a2502156c085015901ee62485a124a601ec9028c310e020ffc8c681070d06309462786bf0d961b243ad850b094e1b6c928853b0a860d3c6288545027e1cdc08b88a71142208c4298885093e134c38d82ad01e22e04166831b17ee22245415311a136424438a906aa61f1794179c65105e501ee929807b00e24c3c92293010a42313c30c88a5914a45e2987cc1700d615ac61884af0a421c3c92485010c7204b429d859b0ab61272986c6570e89494e03d8c3b245a494c6189245231a313c286917102764c260d79098a2ff0e5428484a70dca45fa983c66123414c1608587850ed9494e61d807b00d6494a981c6f12341494e91687df240a2c340559253182d4c0638580710a4a172639985c90e5d01ee956807a822f15142ad81170e794bde332874aa5db021483c52e9810a029a973c6330e954b560728146a587141c3995245982e312461883c124894ab61ae92ab8d0a1d6a8c0c1af23014a9e2d7929d899e209c42b527f8a9a49f632a873ca43319942af874a8fbf1c3c8e2444988de112203dcb0d00f61f7c90c8c17245a30ec2428c090d064634083875b189e1b241a783ff0a76150c61285450aba04fc2f5c6db18a219542f5923f845248fa90cd22d187615ac61892490e1e18e490c522d8ace15a46189205182d1f7e3ef922d240a4972931c347238549766188c4f184a14c42859170a4a30ffc2ae853aa47f0cec3a29237a4da0c52916c07b161a305c915c0a11e62488e06580aaa43312bc29d85430b164612904c6650e9948163419248908330ec6278c310a6621028c1c0d503713d8e28880f5039a3d8a3efc7df00f646348c152018ece16028dfc76724c9468e2a491a2a30730ec58684a1182e035406580a1035e3b923efc07b161a312438391bf230630c4380870708da19c405083ad089e204442f85cb0bc21f7c8fbc6390ea901ee6248b0d0ce2168403d870f23ee1d543ac86390d06305c2b48c3b095e14ec2ad91bf0a8a15746128c09189e314436d865507e217ac8ffc73704520cec91551f780f61c3c8f4cb0d0eaa1a0c60b80a11e6202ac05680c70036021484c810d20a205e480751d99dca060c76251d18dd61cb28e7c21d0c2946fe387851f0eaa12cc9748683077a46f6011810ca30b14048adc0e50219442636d85110e2d12ce27f84fd096604324b1c54523f51726376861485e70e542d7427b8c9e1d1203dcc4900f60bcc8ad8c5104f6313c8ca85c90cc244222e4c07b05e6456c628827b232a17248bc42f39862258c2b58c170d064c041ff80c905e5456e03d9185232a45e42e4862f15061d6c1b1835b22460ce45fb45c99892313c2f28c43232a472c624915b21b21afc2e491a110c645828dbc50d0e2d46b61148318a32b087430c5185986246148c7c56b182e46363838106a30b01ec383915b98622c3462487550d060f0460b83ad01423c843b8c0c90155118e31c846280f730c44b1807b04f61dc42b38c3b0aba14c42c9477192c601ec13d8c4f18921dc433086112213310c2f291788ee3258c03d827b189e1dc429888a5a2121c548b84863870a0efa3b8c96300f609ec6248b0d0ce21dc41e08c170142218a3b8c96300f61dc413d91792602388430c806d1c451dc64b1877090c7312461883ad189e168444a8863102a11441f88c090abe1d2c61285310de2142c308915a84f730c437587070e5e1cb413d856b230509ee2f08c49161a141c618867104f622941d69183982e041e3418754820b041408380090ed945ee285871692831b9c97347ab92821eaa222c673088916f601f85bc8d1700fc34541ab8e7206aa730c737237d388e0208e22915f004c94e48a58b42481244fc27d2431188631091bc913b168c976425b8b42096a44ac70124b91126337844891271b2496a488d82be3982445c739231d222639c927e910f19b4904410f8086043a438c351240121b609a91d090b701fc8e743158e720c522d7c59f0b5d172e2d085ca83a300b40e841d3805a074a0e7c02d039d0e660178398872f00bc1cb439b805e0e6a04ac0290129042e01d810a81ef00ac07b41ed807a07b20f5c03d03d50e76017839c876300fc1d843af807e0eba1d9c03f076517362d085cc8f5b22943d64803914a200a410c8a5104121464528850909b22bc436482b915e216a40dc8af10551e5645787948fe721c43f947a990e21ea23d1c8710f451ff6438881a8ff721c43fe47f1911a1fc23d3c88d0f4d1e2644687888eff22343bf47ed911a1fea3eac7ed0fa91f363f687cc8f671fb43d9479b8fda1e6a3c9c7ed0f2520ce4268832904f21344134809909a20223ccc84d0f311e46426879090f721ec91f487990f621e2429c8951125))) (q (q (ReplayFast.packedGroup 6 0x4862a55d4870d1d52a60848fc2a48b19ac2d085e92489529e0978112a94b20ac45054a3915221e434754a186b64e7a912c543080a4892a4fc4af09f952761dc871109f9526e2f88716a93301fc19451df8b4a477aa4bc35b0ead52561ff8460a92751ac2d8549182123f9aa47d46b0e2d523638b889d0b95522e3e28890897b1f1c4298885057212f438d54898e32521e4298876a90b19dc924519d87520f9c8ce548384320782a40c3e7075151fe1a5874ea8fb089c188547b8cca4edaa3cc6c90f6151de36582caa8e70a7ca395475828651ce8d282cb026a03eaa38c85110e951be2f885aea8db1b5c3718af8a8d7214444854698aa20cec3a154678bc616baa32c6e3066a4b82a31c4af0da551862a4945f8dc21cf2a2ec8cd03d2516e43287d505d1515ea2b90eca8b3126425180cb08d5515e07380e928ab1c8c39086d2a8a7038434e54518222513e07480e70da5513603e80c5012d512e264944981b603daa23c62f0c7210ca21cc4390c6610c2a22c42d083e190aa21c2a504660caa34ec13301f516d609782110611108e2da842307451a6634e86990c8551063f7839d0b560782a1fc65b0c2d11a637a85c488c7118c234543d8afe45c2a1dc0710a6550e606b84a2a86f01ac29954358852128aa19c0d1094150c61f083c09f3f1a0c7cf542f8c5e18e421a542da85a14442868ab6a85b2afc2848acaa857139c80454298d1a45e2a13c5e30731509607290eca43b192490e542382124f9c80454218de61d4aa0fc01900ed50761d483a10a5a14c400c860b254521be90a886ea83716e41d2541981d61b4aa0bc20d03dd505626d852ca827037c07d541180fe0262a07c52b0c0e128aa06c38510c617f41d2540b8e1e1d5aa04c07d018a029a90ed21d0e79501e10b81daa4b300dc92c5405895e1402410c8211121500e426888ea8030a5c7304e0d87aa38329ffc6570dc24b829fec6cb0da214029fdc22904b14fe6327923e90c70f6c43153f786aa08a40d3879706294fd61a186570e854fce09b8100a7e304ec296806f03714fbe0498176a7db142407a93eb894e134a9f4c0cd01394f9e0968112a7cb031c05553e3818a02729f0c7c705714f7e31a832aa7bb0a4c9edc0f505714f662378ccaa7471424253852f0dd203d49d1481b8a12206c29753d786864c329eac4a727214c36370930ca7a70c9c19486cb27a318ec3ab53cf8a12160a9d7c651275d48ee1af923aa79b14342848d3aa7970394088481b8b06206c42153c985260b9a9e3c22526e94f16637846f18c14f0e31d832ca78319fc38883b90bb54efe0e686e70b614ef6149888491170cd444553bb8de61d329adc35b068e4d649ad874ca7731bec44253b78de60d2c3a653b586764b8a9d9c6250e894ec6327865715b14ebe1ca85b2a70f19549c352ff853e4bfc8f253ad8ec21d129d5c67d0bbd212e156884aa75307a492f462d81420fc412e87690c594e9e0848113201d4e5628f9394a6ab1d643ad86cb26a94cee33f933aa74b1bd48d053838dc6195c9c153a389a64e86410882ca73f1c1c3ac539d8cae1cf29cdc35b068a1d6c31d91e4a733028412d53978e124e329bdc35926f54e56385938ca6471b8c99153938e0e4e329c8c1090a1613aa9c7c7050dfe35629c6c6ef06061cba9c5c63b26714e2608483ad09e14e1e32b8aa6a70b1c0c0f488cd24e349c41725383867e1d129c0c5a10e0622129bfc29f064d4df611a8328a6f708bc99c537986821b8c3a04ff382123fca9bbc227067249ba9bac0a10ce609629b9c6d70dc234ea9b8c84d11414dbe14b925ea6db028433992f0906720cc275528d84f20bac946536b82121c14297c4a70a5d4da636b927ea33f1bbc8cf53678262044a9b2c35706a62c829b1d36317ca0ccc654536386820cec5c853618f9a1af29afc21103e94d76036807103714d6e317863524854d6635f86c526af1d5c9aac63b064949a60f490c8864705140a1832324d14d4e3b38898a6a301ac251534f82820c4a9a6c29f05994d2e096810ca693198c1d25347844e0c529a2c6870c854d0e25384cea50f0a7c369447fa50e11fa9a0c7610e794cfe32786df0e794cf604380ac80f74cd403d47b187f21ec20b9c79102e54cee1dc8460a31714348c55339868a479299bc38907414cd638693338cfa1d52929c35924a54cc62f083ab0bb54cbe2ab873ca65b03d415d532b83820762994c82711554c9e14a833526414c961c283baa403153493f846f240222aa990d2e124da0c4a97bc6510a121b942538547072a133c209922d900e20928f4c141247d45460508f00906720cc44045618ac24bda624c1791ff1305e10981ee80f701ec037922d182e12241ff8683020e1d6c23386c90a860d742f54c17a45a01ec0398c17189215ac61884af0a3a492438786392641312660b807b00e631248f48c31075a45841ef83c307b645c4011915101f630942648fa2a6470d043a2522d987648b403d807300de06e498453218a024c6e8ad8542a6070e5c3f58056a4a31984378874aa48b225438b889d9056223a420c60911391cd633093028bd7021405241178dd647441f6872e80f749146248735189e1bec420807b05d617ac618856b182e041c1ff86c9184a494429d850b0db6314438d811724bb1d8444845eb8e6a313c42092490fbe1c3c31c8b0d0eb2) (ReplayFast.packedGroup 6 0x45942a283f923f6546c9f88d1913a248f429f853b0d9212d48e28431168a01ac2f5810719e23f4c2b580a11d863ca42718f20898b34842a295190aae14ec36484af1a9213142b581071a15131669095192a2e155c2a295070a761b0c36886c9142e155466c84b5086204e4a9184af2a36352491e8f9b1e82131428584e31f1e35c47c9940d2a05548e2ab80f517a60b34a90c3650eb1547e4ae8434aa3b0a7c1a2919e886348f49ae81b91dda0354218551b825a044425b853a886310c49a4d349086954662ab855507f23362a8bc96327e134862a58d20aa2b04b48ad54678c8e519aa89c5a70b4601cc1d25511818e4ba2690c5511a41541e09980fb2826038c2a04d218a8a153c66283f92a0e0d3c1ad835d185232045a6873902820a5c43887e3253214ec99a84af1a724ea4690550f803e008c25a81470a81543623a9508aa0f153c66283f90a8a541c29d550b819a2572a84c0a11e4d541e2a78cc507f2151436484af1a424fc493d8cf90ace14fc9cf91c51a7e0ab45a6850d01423ca2922c7010a1649128b2c5590aae32f28accf2922ca10fc8ac5505812e10e2a81c6c90d861caaa80d255107a146aa0cc0ed283153fe33185bea9fb00bc1e79254a9f70f7c03b54f98b1a53de09d8534a9eb006c04b54f38baa07caa78c3e7074953be1f083bea9db10ac04c54eb819a0262a74c38507b60e82a73c3e50a5953963878eb2a9c7087c03b54e18c0e537e32d86a4a9bb0f7c1dd54db8432475aa6cc6830eb5534e1f485910a65534606f87faa86b003400a8076a837002c0098076a3c7478c07d530381c203ea95ec06b00de14d295dc3e901aa126a953c88310ba173a8f1d1e301c1493e01f8383260547ae33f85dc810702040418642a3bb16e41d151b387ce506a106c20d29a53c7e09893ca9ddb00c4066807688ab115422d8642872f0f1c1c183af072e1fbc3fc4eb38d061d7271cc6d725c1117e32d92ba88bb117422f864284c7098c13586429c2b020c04c4775847a025217bc7750fba0bda3fdc13701f507ee03791b283a707ec0dd81d280031fec92a8001075d37de1f18421074122364468e39029a38fa6f8c5b110a3214442e4def810a48826f5cdc70afe370a6cac0b31b29379e2f48d2c9bcb178c6724205840a4af46f34db5818a01f40524d37826e14d2512c12b01ba03ea102c20504023792506c0b90182362a160c42b074d077616081dc93e727cc6f881fd1bdd27ce10482011bd527b66d2857f1b45279e099810082e305c44ebc7910fcd258669885e31a6d24d606f80fe92572f5c2f28bdc83bb168c2d481dc924322dc6af85f11acd22de2f285e91ac121ae24f87c2907f006c04c47f39c4a386c38a8df68f0719441ca92a68f03168c2d383a48ea7386c708857f1bc51c9621085d987c60e8a2ddc135020116d62d185a500c2017c30a43b581a250d20eec21703b90e6e7028e1509c636d2163c5a30b4a0b1603980710c290b0e1f586a1025f035c250404b8de21d4a001c03b00063b12024d1eb0a2d00161ef8530800704bc01f8f23058613dc79583b5058a3acc0018f1f050a0e142eb86f50b6e16ec7994003858a3acc1da803f1e460b0c27b8f2b1e62136c097803d1de6132445b8003124200141cd85ab05a63bb42d682b31e663c0439285b4800b010c2ba85731dca3c9c09680d500ee47741068f0105663bb2001c4c909b60014001804900960aac37980f713da1e043c187f3107e0e5c28b84070a9a15b42b18f2e858b0ed401f8f23058613dc795812f007a3bcc43582c7058a1bbc37a8eed1e02175c78f85d91e66084c92745d98e2a16b451245d7870a0e921dac03f1e460b0c27b8f2b1e62136c097803d1de601d41da83e107ba0f6c8e681f31e663c9c78f8eed004215cc2d6839b09923acc435869d0dea166c506439b800a0124025851707361fcc41e42c3858601cc08942c38bb23cac01f8f23007a3bcc4b08f33022a04bc01f8f230046008406e83bf1d66175c2dd86f5074a3c7c26489e713ae1c542d68f0105863bb22ddc12f007a3bcc2da8f010e2a279c49a84c905663c7c77685bb0749175e01f8f23007a3bcc2eb86bf0dde0a1437694d11e3e3bb426485ad13ad176601f8f23007a3bcc4b08f33025e04c41ef81110a62037437782850e4e1bb47598f1f1e020b4c77682b30b5a24aa097c03d1de600fc7918d97025e04c427b83df0222008ca2785d9077d13eea27810c89f30ffc233412f807a3bcc01f8f231b2e04bc27c84fb0da6513c0e2933503e601c4086412f807a3bcc01f8f23025e17646cb944f022904be795803d1de600fc79188631e3e04bc8e689611dda170c79985ad13ae27cc2858a24825f2584a6c812f0e655366088896100421ccca6bc21103e5535606e812b0221534e0de81d8a9a3077416982190bb9533e15282330649305e2ef8c170bb553362e282192341532e23c8475164d53260a2937ca8df1b64a3754978e0e525aa63c0d501ae0deaa62c0c70bd5530e1fc855b0a7d48963689224a9830d6c92051c1a38201dc3078732a97f043427f54bd8cee525a9ddc34927751aae94086a98d5618bc35454bb8cbe124435148958b422252a5cc6eb24b552de0968110a96b1cf492e8716a9671c3c3ac54b18b961c5c1d5850709f952be1dc93c1293a14142ef90ed042600840f754ad8dd6)) (q (ReplayFast.packedGroup 6 0x21e442456158a8e144436d95e90be24a7495486b1112e1c5aae2c037006a1712ad5d5ab2b89584e38784fca53b1b6c1ca929d2bd14a9e1d692a6aba3129cae853b98b424ee2b08d17b2c1f581c26755c7886a571c21b55d5a45218f43694e61852e1b847305229854248a235cc6e10e6e129caea46298c521ae41884e61894e398289dc68d2275583628f870b2809582e039849c873316b41cc56098dda562a800c5e32001581e2f083912341463e32a8673231d39863828e60ac0b1c5c25d946eac07011402385deab7b19a4ade54018dfe5002b00c109034112f637f8293097957fe04f84f8910f07a444345cd8cd217a437d85ccabfb1c3ca4f55fb805e00a420d55f9805600bc26b55f78bd21bec38c55d58b42575241fc06b107d57d607080feabe70ffc29f55f1904e1f2aaf7c471082557b6a0c8146abd7133c440c82711010e7e012839f2b1545ee36d917aab4b1b6cad255e9872a51baaf3c14b1119579624f881e904311a41c88820abc704fc29f55e18d0e1182410c6db0b7e0b3c2f080f1104145ee37e917aabbf01ccaeec0710c35208641084d49edf3dbcad88e3eabb7191c2f8868eabb311c434754718cd617c4323839508e251bca38868eabaf0eac22555d58e022212ae9c67d0e1a1772ae8c50b09a5573e9079374897b1b6c25e55cd87ca0e82ae5c8730f6a4feaae2c4692b8a16faae4c01f0046051aae3c48f074957161f383a099c3192c3238ce0a77b12141fb8434a3b7197c8ed506d8dfe4ef2834c0930cb2091a7dec3f108313e167c28e8502ba41b27ddc65910f53b7676e819b1f793b6676c8fbb033641ba7f1c16902d641b27e0c43d0b793b867708fc10336424a782ced71fd63bf60c48eb89daf06140c08f049d6f3adc8348fb903363b5a75bcefd1fc6062475b55c39c9a05a4755cf371eae066c7554e4d9cde38ac0cd8e4cab8304d4a0955bf83d2564aadec5e90d2148962f4825aa35308bc194432ba352489419555bb9afe35d42f28d7aab7317c46be55b78d92150aadac5a10e0607a4aa055b3909a213aad8c0cf013956be1f283a4ab5b19b434855ab83aa009aad4d58b2b2a0e821c3c3870741569e02b881d08f90f6e2df85c307b60e1433183a0ab4b1bf4285871a81fb04dc07e55a380ea14c2ad0c6390a85567e4158872ab3b53a48d083e1299920864108716a1bb142c86e507984e641e413b559ba3c243b428255998c3216faacbc3a1299b533430c91a0ab2b562c03a83e703b216faac9c6fb0cd217a42e6889d0e3156463268246a48b1b6c922558fa3525636912832cab171714a6681d89b7f48542e74d899b12501c6df54739d1240dca03c07f0135085e14f821701be4694a0382cc842f0a7ca3981db00e2085c07d82ccab1308a414b81e905ca095cac3d1f10fa551de35f9476ab0b178434840ad855a02b4043832aab0705ec784412ba94e044c09582cc86470fe432f8322ab03193c36f85b0a4531b4415192290a8555fe1ff8322aafb1014013557b896a100c29d51c78926471aabcc98d25c155de33c8466a5b307a496c9560aaeb197495c86bf0e9955ce3838756a4e307a493895718bca2332ab7c3e1077555b625787b0aad71d443a794998c5e1afc3ab5489a9121a42040c09b010252626f8c6470bc637c4ab05569867e089413e88132acf4bcc3d988aca537125494d55658e0607a49389560aac75194936888aaac3178c466555f852a0ccc9a7547d852a0cc4a3e555d85d60dda6f3c5f11bcd556e17786ff0e3118b6339862c820b00ec08252a78b424a9aa0ec3e52839503e1f6940e892f00dc24b524f878e493a000c03f00014e8e2a593a2a7231c149c851818a9e46021c6c047071955660359412a6871b849a1545d8e0651729eac70527a94c060399300913f19b444f55518cfa5542947c043251d1dd605d8774aa1f15448b2544b8806543a08fc11f28954c4e37d9312a6db15a49b6442387d6108a22bc3e108ad534e09d94d2a3bb0f9c8ee54f3842653ca95dc591257551be323946e912b19bc44a53d78aae4f5aaabc21503b54e1e3249386a76319249d848718e7221c2436c03310d954e60629538aaab04cca0940038072000a2ebc3db0bad554e1f28780a64b0f6c992445387ba114a585c3db161525a601a8968aaa31c3460b4efd8302061477e54178546505aaa7c7072465552eaa58d231572195c32c8d2b197a55363789218a4870d6c921554b8ca62ae2aa4c25d0c561142aa3c3ed0a6955166288ca906a22dbaaa1c21d0c35550644187cf05c954fe1ea80c30ed954f6068809caa770fa4298553980fa502434380a4a74b1a1c2f5420183b24e940ed41d1840216b40dd81d0aa6f1bb42df541f8c66119a24bc491092e507c1d05535819e2572a99c0c90bd554c60688429282154be344849caa5b1c2c282408d811a022c32146a181ae0874350828eaa57035425144578ba2115c1de54178542009a0dec1bd282d54a632f8642aa4f21ac15c5525a2fa548e0a18026a51f04b4947551b852e0ba49448310aa331c3c95c55178cbe0fdc816950384c6032471153438aa64d0a209c3f1082550de90d8694a81b4c8c14993709f371b0c364872e912713fc385889309f93e4e1ee83bc9f1f1a14690c7550d8e190a50bc06f286d131634186850cfa2cf2025c661009510c669084c51a56) (ReplayFast.packedGroup 6 0x51d2888d6832ccd423e57896571751411e5e78ad11eb635827f9d2152d050e7e2cf9371267d050e1538143064d076633195c503b20e7c02f8026905320a49914f03827206e274dc0a11e0537f6389852b15ba3fcc6a448b7867e588a414d3e1114d1f0e1a1835724d11e765af8b5915e21f0c2cf82ef06821e723e1cb5f267e2d62186c7c32c5249d461c86fb2a3252cc61584a70a160c3437886612386494490c93b7065e151453e8c0310522dea186c7c32c5252cc615850b094e1c4c2959241187649d461c85e90df61684a8c87390db630dc3089133061a2134441884f10ba57a444a8c031826157c93d430d861a0a5488e834b16f5223e28586db111d1f0eb149519116e19849db91c329660cbc14b86db1bfa0bbc07a82b90f86127c1a9955e9bfb0a5c37f83531bf9357e6b38d45208e2f3a414c22701ea20a245bd4b32d72546414b86ff24821ce4b14871326c2151445b834b24ea184474d8d411796357c823c0f50b42283a74dc5f12d7522deb1493610abe151438994b30a56546414b86ff24821ce48888d4124ea142c3088d5f0b4222dc507911d02be05a40a9908f1d3653ac8235111a9665ae4a8c85f124ea0d4c38992410c2214aca8c91112266142c19b8ac2a53b129c285929ca6c352cca8c82970dfe1ce4b1486db2ad60cbc1a596bd1a822f2c93a84a705de03d46af82b90b424d82b5ed6b92a32490438985f124ea1844b5dc353227d55aeab59628ad734904a8c871324ea52cc3088d670a56351445b850b06a644cab5bc3f90abe492c90456b5828221c2b59cd6119aa4c3c6b356b1ad621f8a6fec7130a561ce436d8bbf14ce129c28582271bf95ac63e393daad5f07a43f1929905c95a4e2579692abe30fe42af924b243155d60108146aa3358a436d8bf10dfe49d46489519192617a4a598c830a164ab43ad8b1b0c5e23349db92152cfe225c177871caa3358a45f886db0cba4ae4aba9519276e1afc1978c832cfe591c253850b05de0a4c2a280f52be15a860989546ad270fe42af853aad132fc432e93b7171a0a4c17786ff0db607a493882e5191e1f3c8e187c5065e4f6ab17c4af2d124622b14d6292c5e1b6ca598353187e30ac37e924118765a4cb30568f83920922b46c8a9114e4854429968cac5f58bc64b524d890e4932b17d4b32482324c93a962e9b7f36fc418568dabee0b642e6566b895e150cb5091e6ac531c4cb4694b30a5659aca59968f29660a5cb1456ada3261d849d98310ad570024a9f56a9ad4635bc6b58b5f2d4f17a4b52c871252a2332b51c2972cc6228424f833b06255a861fc8562ad3f155cb4ec33b1cc15a36a59968cad374f5c54856998cb61a8ab17c64919061b6c648962f0bd249ec8bd854526834d0444851bb8cb646eab4bc3eb093558a6389852b2d1658a489a569583d218b2b35d66b18555a4e45488a7242a214cb48927518715a4636d85e90cd245ec2e5871718560eac28395fcad1f1c4c6a4852b2cd55a36389852b2cd6320ab02c6db0be25812b45c227067256649368310a91f17c4a47946ea77724d407f82a7064d0d261a491e50c6a4eea7ddc739044e0fc47dd530f8db64c3ab44c71107725274b43d4250a094836906825cad0b084c0fa568383d21732b40c82709a559fe9ad8b8cacfb2d645e583552abd46c636d84a7236159ee2d286111c494bce323827d277e4b1696292f2acf3557c5df54eb80fe53aab08c2950575223e426881f111e5842b3bc0f5052a21560e693bf10aa0aea7c1c50b1f052266548876318b521ae14a8227039a0c5c43582ba9053024c36d84d3104a20a441392dd0f2622648c8906902ee072413c81ad0b7e0df42f082eb0e39581e28584a70db6208c42984d52c0e45ea507c6db094e142c4268a0eaceb19743a85673862e59c624f884eacdf502c31c91faa37717ec3524dfd9bfa46eaaf8c4d32be20ae2b36c0f52cd959862ab9660acdb229c41184d2acd7142c89a557daaf655f429d47418e7a1d0432b834114cd59a691b8740accf1b6c5e68d4301ea5742b32c5f11abd0a7637a829d059d598e39e96610c92324ab30c33b0e81597e2a2965d87f247ea998c6fd0a16129c417885309d24cc48bd559986724ffaacac6db2b4a57dc6a141d983b25654acc565b86aa558ab2cc0c7014d595e13e93749a17336468584711add5936b268b9cacab154c93e5653a3f618e49245651a23e449438a90faac9f18e48c3564d979e11c45d4564ba90a30eab24d53d2b621a9aaf6c70f0da5101638791fb23ce18f420295ecac8f19743a55645a4da2222ad5d5c52b550af615e86d2a2cb45942aa8cd8ac8700d401982d0ac831a14a05563f87721c4433f8c168f3b12f4453429d83ae07540f8429b853a0a6c004879d039d5206a4083a907c61a8ab1ecfa122de13248a7563b96b617c45ac56399e1206248385637a23e445c2648f88ac6b0f8427f56338d861412258c50109fe12c41de5517aa2e3f6a910c14502864882b18c08d2bd958be6418c6b248a3242b16c50b223d58ae84a8fa102ba3a82b14c50b1585589e435955ea7ef05049fb5625a2463c240cd8fecac4702847845621896e051ab0fc31f0c853fce2858ff28ceb1c3433a561d890e0fdc219561b992e4cfc647561982d2397aaeed54707da57722edc67d0bb546c637e940322f5104e8d88412ac2f)))) (q (q (q (ReplayFast.packedGroup 6 0x764040835b17e20d745838229187e0d3c36d8983867659840a09236929f155c8f4489f85de4f223e1d64f249118a632d86f52b550a661148337012609f4188876b2b210a062f481e9113d076614081d924c60a040ec86610de21bfc040834f0e260d749db91c324a24864197836306c2151435a82990c521f0c39c829704520c443f287e3242a208c99a91111abd1f0e389852b171a2a446498c8305de09f486e462983b20a0433093b701020d748e1832f0e261bc490c86b5053249442a28363069e19dc4c189872376168431495e52ccd1ad638784af2492521499a86392b3a461c1a4d6872bf90766040835b03b10ae6084900883b31bfc040834f0db61c4c1ae82b903b21ce41a492492cd64cd431c813f23f61514b5441d98db6325c58d8c930aae598c45492152d06324433e870d2492041c0ec8c6a869314ac35a87c3069235223e1c1410aae5a8a15cc08106ba0a041a787130cee492429586b50f861ce411482b90a16386482342b98db6352419d82b924dd1f0e33b92490b46325c64187c327aa253c41647c38cee4924641856b0f861d5463585630d9246624a7c7612d351f0e2b5951718d51ad63e18b5e85731fa44569660850302041ad82b90502199432e862f0dfe02041a786db0e260d74924852b0d6a0a644a78c8f1a821ce41a4c141094e142c0848349208d1ad6040835d069e1bcc1a5874f0a8a1ad46478b59159e33446a0873902820cdc0498d89208d1ad6040834f0b3e1ad45788739208e331c6a281412bd259c44384af19926316c94e8c828d6b167c37f86db163658ec5968b4f0e720a5c17984a72b650ae6040835b05021b6c15c93b70d6a0a644a78c8f17960a5c8dc967c929f02041a786db0b3e253c39c8297208e2efc92493350c72461c8fd813f0abe21c43f292a9242a5accab895e919a5253e37f8081069e59fc177829324e2253a14cc081069e1b6c58d8af1052e0a6235ac6ff0db61c4c33b92490a56260c2cf86b70d6a323c5ac8d410282142c0848349869237124c1c081069e1b6c4c189870e720a5c8238bbf977e46e4b3c498781020d3cb44894e930702041a786db16362bc45a787392abe129c83687e285730d74040429985de03d44c3428181020a641ad86db01020d3c4c1828105de0a4c07a82b9192e261e19995272abd0ae607a829305de1b6c2ab834105721f1c45396629307020436d835d0dfe0d3c33b924924f2155c3e18983191e5a746a049838aae193c8f4864f0b3e155c39b8b8d1906129ca0647c38aae2c6cb4e8b4e853302041558e6106b60a06040835d0dfe1b6c92588910502359464b8b5f1ade167c0a08739052e21c43f287e32552581444242818db6492c4488081069e155c91d88a925520a040a096a285031bfc36d8983130e323c58d8c930be251bc33687c3243a1c5cac08393053209fc13e82810a2a4a2a730c08106b602041ae8677249249e42ab808106ba0d3c36d9341067605047308d4127f22d3a9a0c08106ba323c58d9341114e5a6a9a0c85f2ae2253a93cc081069e359464b8b5f1a92167c39c9046a497464c3b0923b192e5ad45af523b8aae5984b0d51e582824c82122c22504fa09128dcc2ef06665ac244cc899191d4596925874aa2a30ab4798511d85de423e07a83330571411e11482970dfe1b6c25388850fc621c4188815b02a6283a7add6210a753a1614b831890a355c4428930e9bfb19e4a8b4db185de45426b3c3ff2b6e041a66cc0e7022925464a8831098730ce49bb8951a4da1d124a7d3351921226e36d8395291d21b609f88708f87192439b86db0e7a0e7c45488a72552214cb024349852e04fc56e88711b6246e2186c7c7056d0766389852b19062c6c285814382120284804810f1e5502060ec830d0f8630fc436855f068e050c1a48b7b01fe03d46018a7d01020cf40498e3e90db0c340ec87c3187e0d1ca67894f12a253240a1957b004d1f0e0ec85570f862dec07a93791152229c90a882310a649d43a08c3918561becb48870f257230ea3e1c1d9061a1c4c1a291e514fa18ec1a1940b0a5658b461547418db657420ecc30d26b61d040ec834517a60bbc36d8293065e03d415c87cd11365694a598d488e830c340ec927529820d1419786db0e8222a44538e75242a21b43e386db0f8521b65e68bcf2d062bc23a0c5570e811f0e17793dc8f3b16840f483572a810dd631783748ebb192439e4375a85e10dc1f184a0842f0d5c2d0969483b3085c186935b03b245942b180812cde0dd4436875c86eb2b5466c8bd301260cf474241d9861a4f4c186935b10da07641ba875d9bfa085c36d85570e8222a445391f110a649d43ae82ef15e2299c5e78bcd06ae221a0ecc30d10da37f40a194c9042e4eeca67935b0e265394b37940b0a8a18ec33e83250d8a07640ef90470f861bfc36d87370e821e7445488a723e2214c6b382ef14ce08941ab908e9acf57dcb32871890db48ec18647c395aa2f4c7ad8d648ebb5694aca8d44842f0c348f2863b053e0c9c9bd935b2816085c1bac86d16bd085e18691e50c76502c6fe8641053e0c9c9bd94cf0db649d493c875d0a8a1afc88e821703ae0dd49a682eb0f8619249a095948f870c34a67937b03ee37f45688b5b0f86359a6fed4c1061921b6186935b06ae37f21bac0df2aaa21b407d8375226701ac147511d853e) (ReplayFast.packedGroup 6 0x242d6845f0a164cd42608be08b5b06fc2ae8e1c89a7076429585111c3107560df800903aa142c70c81410212373c78f8db683ab16840ea845fa66a355a0eac59f0696470c6fc8337158906fe00486db0dfe1c4c14b8739110621344168891103e117c0ec852b0a22442438d84cf05de06fc5d683910bc21bfc14b87391aca1cd45e08ce10bca16b45e18675216d06fe14b86db0e721bfc22f81d9110600244168bad0db61ce4426881f0a22133c1c884d301e2220c448871b05d644242f087130a5620440ea8d5b0cee2dac70d916f1aa2158c2d691db0cbe42dc0df86a50516076a0eac6db0e72213440f8511099e0e4444188912212178444287af24f207546a8832f0dea2b345b285c3044e198c0e49191199d2046389852b0de60d2ca3d930724b60b3488f86cb066e041c931445f852e1b6c39c86ff110622444428811251646c4ad285e105de283c52c888f17b64cd45f085e917ca19dc32d845f29764abc3518bb3174e2bec23683f101420eb4337844a911f1ce414b86ff0db6220c8d888912b4a0bbc52c85e1111e2f747308af31aeb0d448234bdd99d64cd45ea4a598bc2142c36d85ab1876179499a8bdd1aea2e82507c739052e1bfc36d88832516283c07888912b4a0bac9c888850fc60d4c0a092ad14b14e46379834b276e0b3431786cb0ea94d0610a837ea5171b6c004928b0e720a5c36d86ff110a1f8c9a7832f1d1d4a2e39c86ff052e22143f1814110e24ab45ab4ff386963a3a33ac2d30ce935d633b94ba96d7196c5b54d658dfe0a5c39c8bc905de1c6c4488e191105075636d92791aa21bd4441884d16ca224440f862f0e361c5c26982eb0bc217a407882c91aae075c0ea870d0bba47140f74ceb8bd217945eb4bdd97aa49e45ee4ce1978a49e45e04bad8ace4e425d1c66527f12dae37a8b658a221b6c441928a911f1bc4330888e95eb228424f833b269d210e379947e8d6b1b6c19d83532801162601f803b09d914561a9831889570a5c1a981790631002600484a98a8a594a116d341267d002600481e586761b6ca104009a90a4cd40f2870f238a12bc37f800903b259ac288813f045a12a433485e92212225c90a85cb07560d22254c5110e1e471437f8b6b06a219b443881af0fca1f8c3f391f110a61d9c884858908da11d43468d1127f61a0caff422d852e0c2c5b795451af608a40f488710ce206bc3f287e30fce47c494c876704ba0ba40cd858280131c3c8e287552ada52cc3178639069e461c09f822d001212a4b538d6515f512a66b28be080131c3c8e2956d0eaa18bc11692050c72461c15680030616572409f94b3069e1b6c37f8713052e12a42f486b519c218441d39153005e002438b8b651fe6225a254cce716d60a64570422da9660d3c3898ceb16de35ec4288d651aea1ad45f241e58e1e471437f94b32d2648149249335069e18bc31c8667276e47ec8c3855d055a076424c851109820794116889d15da532c32592e6845b2e8457a8bad08f254220f2caf7175e2f745d18229108500262f486690b421c3c25786db0dfe0a5c39c85070a2a57f428083ab0206172c42e886510be464c44187d510ee0c6425584a905d21a3c348822d045600240f2953ea90f1984ae254818be24de235ac6f50d692d965b78b6511362cd261cc657187117ee2fd85c0a8eb05049a789d793ae4602a35c76b23214c3e2f2930f28d644229a0c5e526814cee25783ff233652742c5933aa84359844509403893e4d3a1d4c3a9071d4fe61a5942088270fc420952018ad248029f0c64727bb17c48f4948726f14f26035849ca78f0cec99052e78cd217a497353bb8c924c829a7c29706a64d3a260c6db0dfe0bbc260948b0e354de633584750d1d4dde33093b6a4af144445388ab10a61d9c88492570b0148360f4920d2ae1210e0f4846f10851f861f887e0a6e319f42ee85db03c60eac12e9361889e4d3640a87bca683497488451e1a67e5294ab848438ad202842c0825d0f6a210a44ec6ff0bd25a0c44e910889f71c3c369850523c204c427d52e7a9564422960c5e910dd4a7614b92c0a5172134448881f2c1e442293cc59f280647a2937c2290621498e5568ac9158a51c4550524d8cd611d4aed43b98e220ee2925c4790c961a5291dc639086d0c3636c829705de0734a3e8331061a1f8a91bc6dd2ab547a636c949aa37712942a151b988f22e5a52cc297063221c41138a5890db464c436511d866e0ccc536511583b2349a888c5e911290ee61dc8504a1bb158c8cc506d8cf24932730c65d255d371629e853f0d864b9a6c4c48b0b313596b1384c18db60a5c88e44bf898212fc7c84d5f8c6618e4352417382e61f9a6a4c33315f53506ae483bc99a701b403583088577156c3d88cc70b2e1b0c36882ba998f165ca9d8598991f1dac123486f8b4221bc4664c3b8b3e0e54af54bbf84fa4f1a4c3c7110a010aee18081370599020636d8081069e07645df832f130e0d1c1a58bf114fa2deca3e80f5052a1f8c3f387c70f220aec0e68c370de249442a292191806024c0a08174977f261c0ec8081069e4d6c1ae8bf1160e470cb5b8229186e300c0a08bbf187657a4427849f062a0cdc53e4bbf83b2261cb5b8c03238630dc1ca935b17e21c4c344865d0cee592c9db94810a5630ac5bd850b06664452578c33d159f089413e9068930f)) (q (ReplayFast.packedGroup 6 0x19242f494b49783326c0048c428b9b19242e694a50e790c8e1918562975b1bcc37a8bad2736327a5d6c6f30dea34cc3778d770012311a4b0cde712c12e9e2f485e31aed086e376821a963f11bc1f892f6843719dc383821a90932e9c6438c7b178232442848bad17b62f046488ba7190e2a546528c7b295a1c1c62f810718da2f0c42492c926da471458f4bc1952a12e46524ba7952a329425c92050e1e2a5465296932466317c24c8ba6975b2a546528bc10972324254acbad19222a545e0c5690ace2f7254acbc1175a32446a88c6d08ea328433b8a952492321a54acce118f62eb464885490dc236ac4228761152935465d68c9118f648140838c870e0e49ca5e0cbad192206bc63d8bad192215242c288450ec22f020d1c103034533865d681af19212fd63418460975b2e8c6438bad18be2fd42b58c6d0f62328e364810697eb2e8c6438bad18be1ec425b8115248e2fd25d1cbad17452f766a88c6c975b31ec38d88a925922f746518bad240a31b25d6c3f1095e521492487df2ca632843338b1f175a11c405095d72c25328e6438ca318da15ac9568b1f262e3382651cc8717ba31ec1ff8db71ace041c8c686c9194614ec5fa8add0a160424804858b200d36de2368bdd18f6321c38d88a10f2a36dc6b386830eb604fc27c834f013e58045fa4db787fe06b46b386830b3657246bac46119330f7c1df4bdd98f61c6c4558767114e208c2a986e1192235d464384a71786159c8d18509099e31b423c83951942326433c8bdd0cb6328c37e92569aeb324463d871b11561d9c2a9873b035e32446db8d7518d936de20392b09b57159c9e74d758ad2469a6b2c085028d086e32d860729c24bd442086a304361cb26a8d205190d338664393a717e92f961f594e297c33cc40c0900e97bb0e441ca85ed19312f6e2959170978711bc2b292b2978315243708a95a73a2a525d6d4850b1655b462f8ba799421c3c08387550fbe31b431c8b1f014211c48c382ad1e4d2e8eab68c5e96d70fe48c34b65a3be097e10781c304be07ba59ad2c908a12bee089810d0e16513a570d0f11ee613248754a59826603e2507c0930cb246d2448d6810f95223e2f281e91cf52086117934490235604952933e81e3197c07847cd8b4659ea1ccc3d307311ebe0ae8fe28f2f122cabb47358dca4eba38dc6e12ca91af632f961c85e71b9417946b78ca64efa35ac65d276d19d6371940c8c434b249b645db88e2104a260ce9f21263d5c0b58e6e897f4a7494a9682897b0a5cb57929c8973157425c874b22ca1afc8fb44b98c5e18cc93b875488bf18e429d43138eb21d6c35f862f0e990aee11495cf1115076638685da834f06bc0a0856910e21e5c0d341bf8ad2069a078c4910d4d002637f82970e7200240df80f103b20aec18982ef08be15542ab8ba688bf06fc07881d90e720a5c37f800905760c4c1779335094e151436d9251255a155437f82970e722e7c5d0845f15d90c4e28584a70db61c4c25e42bb83b206fc00482bb0aae155466742bb801206fc07881d905760bbc2a286db0dfe0c2c928833328960e9c99a8dc5126a12fc189859f0b42352a15dc5551735076615d81d90a9606fa15dc0f100121b6c37f8713052e1ce415d84a70a1612e417784bdab4a22444418df51c3204f4ad18308897306fc2ab82bb01e21ce43d89335255a1b0c36492190eb22f8457d834f0b42411a15dc1bf0aae03c40df80090db61bfc15d82ef066603d426094c3097224d46d58313852e1ce435e87cd27b50aee5e4856103af1b0c3d840f1837e1514004873901e2155c2aa933510864ab46678ce7166a16846ba40f1837e155c0df80f10a960762078c3f9037e15145d180090db61bfc14b87390616530ca2593350f6204fc36184a50d9212dc91987550eb218bc342834f028e002c009807f2b8e0aec28581d7065e0c4c31087e301e24e0457042bb8dfe0a5c39c8d5716ae4b046ad41d78cc61ec436894c307f21c4c15d84bd036a06dc0eb91c72a3d12f637a88212b820b42078c2270a9602043d894c30da204fc18b87e50fc64b7442996072b4a03c40b582eb2d1e0b3a22fc5e510dd079603993c8837f07940df43db837a0f6a0dfc1bf094e002422f81d90a2212f433a87130012117c29581d90a2245bc25e81bf094e157c35a86770cba13045cd8a652c92024c74e46b58e26002422f852b03b214448b781bf097a1bfc2af84a709822e6c5e284790c96459c97384990b5a2f0a33ac4c1179112f622f81d90a221c4c004852b037e129c37f8e1b097a19d499a92ad0d6a355c5ab8d5b03d219dc8ed90d5038607da35ad335255a355c44e8b568ceb06fc25380090dfe1c4c22f852b03b2144425e8ccf0cea19dc28886ff266a4ab43aa8d5716ae1afc98781e91aa2435432d8b6103e919d666785110e2614ac6ad84790c96459c97384991aae16b63868106897b129c379834b276e470c92d911f0cca0cdc5648ac511362a8222fc1bf094e1adc004873908be16b45e482ef06664ab425e8b570fc64a722d6c1bf094a157429d86330c721d2c269c6bf0ea9117e00481bf094e12947f99335255a1ec46ab8b57199e0d44114885103d219c46a8845f0fca47c490a82572d06233413c8d5b0bc219dca6f445fa53a0cdc56641bf8d6a06fa0eac33b2af106fe0048713037e134c0ea81bf0b42) (ReplayFast.packedGroup 6 0x21f432786d50d8614ec2a18545027e48fa43ec6f318521bcc6368c8118be2d341a881a3045202b435f810719f219cc050920d266634e23f0c59f0ca21f8497847d98dfa0eb433787d88f471bf48db471f8cd61e8a2d8c3e10779161e37d86710b9506c6323937908ea21dc43e87f510a61d9c2d785b10e3e161c1c98203036206cc17b4dbf835e152c8bd93531b5508b637d8549045935f60a0831699db1beca5847a78cbe124418cc3f906310bce3d382f299cb229c38d4ce1a3e2482a648d25d1c712f7633e84d282874ae46568cbb06ba2ffc0a18b28969731644a7c009180120ce2f8866d04fa4872407c6c30d7e2f721dccbef17d64f04a4e933b2d420ee23f6c3950e364ca49a147d98bca52323e0d5e90f4f4a9438d47a38be257623cbc67908c11e56656936919e11ace28880808beb3184ab68c888be70ffc3cb4585866e2a1a2c1c64f28c1112e28493ea862b0d5418a43198ab610ba0d1d2b703450a0e1ca86510a8e0a0a171c4a70a12133a141c46f082508e63d187da83db36fc27841d58c2245e20d1c6ef03462ccc0ea8d0903ae08e20eac1a3015a112c32786ef0d7e075467b8d1303da0a0c6708c7085071bbc056864f19ee07b436a81410a924cfc4558767035e36ac6819641281649d433386b283db1b541a7835b06ba31c44a78b4083ab112c35f81ed1d661bbc056864f0daa0d6c1ae8c7f1696309c11481d483db02b42cf86ef0daa07b41418d59094e159c28482e306b6329c407807a85c71afc75942838dde02b4225864f0daa53941a7835b06ba329c4a78b6c83db1afc0f68eb28457129c284880e83db0d741ad834f08961524056933f11561d9c45492150dde07b45918bf92ac221240d7962f1b56322a0f6c0ad089608e41fb864f0dde1b5436181ed161e150c14b813f278d07b6056844b0c9e33b20d1c1ed0dde08ac65382390d861ec49bd8d6d16da15a40d780a10dde34ec22582390d861ec46b68549015a1afc99f88a111561e543b38dab0b0635642838b6b0a0204fc0d1422b83da02b4225864f04721bbc3618c6d18fe1ec464a856908ea51848df88aa83db339422582390dde1b5436181ed00f61ec46b68ae30a9230e20f6cce51066112c11c86ef0d8607b462f8c9083db19ac056864f0b3e1bbc15586d50d7e15a42a484751006518445488a7114222ac43c9299093e1d9c34a93790b0a17d42f185f3036606c40f691c5161d07b6964873706a60a5c61c82830f821f643f687a705fa07b418c887b02f60fcc1d8844e83db0a5c1a9862b045611340f6818105c5339641986ef18be2d2a419c44b04721bbc3618ce51afa20cc3d88d289afb112c0568d3f8c9e0d54676c6d5129d33961aa80ad0896193c37786d5129e34ea648c7b116b920ce23a866b0ad202b437a86ef0d7e02841aa8229106617849b889609067193c9bc88750ec251a2401c47528c21eec8d1444b847202b42cf86ef0de61b5436186bf1a7e35fc3d88d7110063acc68b856908964decb208cab1aba129c2848c53101f1ce414b81090e0a20ca225c6ef0de61afc3628b71089632ac1a2935688971bbc37986bf1d66345c361844b18a5200e37786f30d861ec46b883f91a7e02b41ad835d19562dc4629844b1a2e46642a28543027e06bc43887e50fce48543b395611b5635f4b178d5c88971ec40d38d70835704240d542398dde1bcc35f8239089647145b8444b8de61bbc11c8d7f0cda1bcc3778d3f015a33b41ca86471666345c238844b101e200c2aa95ee88971bcc37780a107e21b0c35f844d089615ac1d58d5d2c2614143aa8639284a150a599c6bf020d08e637786d50d861afc11c8cc316663acc1ff91990a86151409f927d1142127c8e28b4b06b631fc4388c2696671bbc66180ad0b3e1b5435f8cf7166632449cd8c7e992315648c74bad81ae1272599d1c516951cd637986c321b908e62ab86bf020e373c05686f50dde1b543618755266a18e433386850c22150c1568bad0472339459985e3192108e632787370b3e0e5423895ef0826201440387f511521cd417987450bc608e456f4bad8d7e1d641a780ad0c9e1bbc36a8b41129e2eb26e7c0ad0c9e1bbc35f8ce90aa60e546e788a9100e041c68983f10832024c5714dcf8aa64cfc0564bad820e1d641ad8c7096c70d544a746b3a67e228424f88a910f248543278b411a1e48fc114833b0bc60c5c34886b3049e442a4c1d1930ec24ecc18a424da7ae0504b2240ad8dde1bd41268c450dea093437786bf015a47145b140ad8dde093437a80ad193a08a41a88d31175a1b544c140ad8dea09343778bad0d8a1afc9bd834516c60d5c1ad8eb31b9e34340568e9a9b9f0d0c56d424d98da0932610c66d01422efc23a9360849b093437a8c5f168e31e41148c21256e34bc5d686490daa07526dbc35d2571093699a824c9aef1924a304c7b87f2150a5eec67f295d1a7e34f8642978300ac01784d8888707a41a190cc849b1afc3aa86f50dde19dc30886670c721afc0838c7b175a1b54361939b178247e45ee86490e7a22a490a87370b421bec2f491790b9a48740f4824d182a21ec22185ca9aa3160c2c0812501820bda699c35b19c34f4499c4ca1a4ba1c6a648c0a11e65321e2a182ad1e6531ee62f86f51612002458e8c6d86b60d149ac4c5f86ba1afc91c4bdd988200244244bc38df6))) (q (q (ReplayFast.packedGroup 6 0x342483c8c3d15ba0eb40f981091fde00941e143b99ad207dc934439f815a2f421c9cd63299e0b5c5698bd103be0cfc0e690aa85e719bc90342d7987a0d5c9568b5c85371ba4996427f8cee490a116c5590caa4c8a0eccd670d060c6c3ad41d78dc234a20d8c3531879068e056803500660b3a0a1c70d0cfa07641ed85dc815b09fc35f80ad0cfa068c0a186c303ae1ec4040829b036102b60d886c303ae1ec40d18143010202b437986d50d7e0aac116810705ad08b62b3822c83af2f7459981d68537159c14d42d79a2217946df41d78346050c0d8850b0dfa02b437986d50d7e48cc16b889b0fda075a16bc6bf2466068c0a181b10a161bcc36a8cb5197232dc2ab8bc284ff068c0a181b10a16129c37e80ad0daa1b0c35f82ab04fe0b5c04087d90fda15ac179882f10a613a438b91e9075617840ec92330f62338a179c0ad028609fc36a864f114e4cba16bc565045909fe95b86d5015a068c0a181b10a161f6421d86f30d861afc16b808105e651c43d8827e85e7142c99981d685af1b5405681a3028606c4285843b0dfa1bcc35f856527c2075c33e829ba662211c2a581af1b5509fe3798bdd19cd092e3d68246845b129c37e850b0e6e193c2c18549073e22a445388ab2552208c41788530ece0a6c5e0858909d645ecad285f905ae35420ebcd7b0fb234520d8c1a3015a050c26280810362160c45388530daa1acc1c986ff0e2e17848f4800911524b248f8822d03ae09fc12586bf1a665214424867d03b217741ab83ab03c6203c1798c6e872702b40d18143098a02040d88583115221e4116864f03ae1bbc361839318da2a54a4283b9290201ea1c9c27f06aa02b40d18143098a02040d8822d0c9e075c13f86d5072604fca428b6b00f61f0439a41b18346050c262808103ae02b437982ab0daa161c00485db183600244b689710362521462842838b3e0a0a2edd20503ad161e37986bf0b0e34cc5fd45878346050c0eb86f30b0e31b4a4286f48b0f068c37f8143098a1acc040827f015a1afc323889d27ba34cc0eb827f04961bcc639880f194913160eb827f0286068c05686f30d861afca428d33266a1d641a785870dea1314004884905022a6a2c3c1430b0e02b469f827e8b0f02b40d1814304fe075ca4286bf1a664cd42c387c10eaa18e43618ba30bb61ec45f445db92c647822c3c07b0012212442885f485e719cc05085692a91075e95b8143034631b40eb82f31861075e2c3827f0286068c05686d503ae02042a48833151e002453d41d78346050c05685870f82075c5a545878de6068c0a18c6d0b0d13163368647240a167c5fd8c1b0e7208a43d89653181a15141ca85da84ff050c0d186bf04fe4ae462f9485160a00241ad8b1884ff13140a181a30d7e09fc5a98c31245e0bce0048c8884ff050c0d180ad0d7e0bcc04091c50bee08b413f8b6690f7002403d42f38286068c05686f30d861f7c5b7933516ce179417987b116611cd65ee8c068b0f161c61a46f598a2002465444c5898a17de0a181a30de61afc8e28b11001231b4592458780123232262c0ad0346050c3e085f10c8e13142fb80810b0e160a2fbc14303461b0c35f91c50f622bfc69980091625131605681a302861f0426286c30d7e041c8e285f6898b068c05685f102861afc0408583045a229c262885322121bfc0839249182117de3d88b268727152491f429b872617dc2d7427f8cfa49220d8c5690a2217c40d8414390f61cd40d1887d05362ccc37a8737015a1bbc36086bf04fe19dc6db8c0f160649242b482290ce602842958c1d0fc214340a18f2b267a476a13fc73504fe309243dc73518da2fb239acc6d04fe0a6c0d186f50dde1cd463e8677249214ac43d8c748e6b1b54056887d1666317c3278735166e08a4abc833915551cd613f829b18be1cd40d38b488e6b0a6c0d18c5f0dea1bbc33b92490a561cd45a1887b8a1a508c3cac1af21211cd636a80ad10fa0a6c35f92b9069e0a5c3278229067615444a8471f8bca22522c3d21b26f109fe62f827e853731b437a8c7710fa02b432786d51572089c19c9579183d09fe43e81a3015a17c437a864f0e6e167c155871f0b0e19ac39a88a911424aa443c849f28de56049bc8691005e273c5a2827d04fe08a443d83f307ea0cec14d8d7c8e6b21f49da80ac8b0f21f40d180ad0be21bd43278587080e1cd46788b370f2a11e433694a28e6b1bd439a458790fa068c05686c30b0e32b45948bdd197e46642a291e117fd161e37a88890b0e33c2444c3f90e3e1b0c35f8eb32332150c2a288888b0f0fe438f887d034602b42f886d50d861afc29d85430a8a4cfc45488a725524854429946f0f460e5c4448eb324ea2cdc2c38cf2911302b443e933f1142127c09f834f11120cec527929d14f11c7e43e81a3015a17c437a864f18da1b5463b8b170cda1c7c348827d15191c7e2f8887710ea214c3b087a324fe4cfc63a965f18ad1bd635f923310fa068c35f91c50dea2d240838b3718da2c5c056864f0daa1b0c3d88b290eb21c7c1a7833b028215644c188748deb1afc08380ad10fa193c63686d50d861bd463383550f6232b4643c1410ab248fa614d26d25c51bd635f86f5069e1d6237ac0a10d7e041c8e28c6d034602b437a86ef0d8630a463e85f10eaa4cd431c8611190d075699a81d498531afc3aa8639015a) (ReplayFast.packedGroup 6 0x1a346f94983886a0e9a4b8c72f07da473a4b1c0e51bdd228e95e888987d21282443c22525e521f6056964325fd211e423902502b239c2423c14f02ca39923ecc7d91eb2059472447d982c21f62407c3e925091f660b58e708fab42548b7857f22d11f0607a81cd1ec91cd687790b5047a3a62379c62f283d1bbe19e893a8afb15f42bd91668ceb1784a7f460f8caa1b5c2f494a324f91836306860f00ed19be24284628bf33c9c22391568bef1b5c5e145f5a2d6458421f8f308bbb15ac8b044ad8e1e12bc25641b187fe06c22e7c67d0e1a580a2c4c3df07d211822c1c34104ad143e01a94da89e30d1c74744ad8086011c2824477937a26ec013447380e244ca14ec6cb2b35050e37685fd0285079e23b81e71926159c2b48c89240a31ba0f3c47708e60a74637856b19121c3c2579335249218e48c395c903ce0ef403983df23090a7634183ff18fa4cd48c68d67020e131442481a5053a1afc3d8807b2b9231849568b2110a2326cace95970912118214ecca30c8a31f434184b919521cdc8cc87b10a8a31849568107266a46349248b2100f61b2c37c8849034a322456e885103d216842858109094e326c33a8b91152e501c04983431ca63964727836129a20a7223bc35b08e711cca59927508ee10ec2b4856b13fa27fc6a98d452b1e4aac3ac875b273e0ab45a9807b0d7e1b2431781a503d20d5c05087b11dde332c68e81f510a22d846a6447788ee53642b38d0088ef11dc68386832ae601ec88a81a488ef53644de89bb1a02563c9568759167e01ec56e86c906ae04243d89407156239540498cb688e711cc2b594d918dd11cea598c8888a3137c271900e87eb011ca7d41a5820a06946534173866e024c0b9858287e7497cac3825c8693461c31c940a83570a5c0d541e78e1e12bc1a44105820a2db4955810506ba2db2082c22906aa0fd43f291f1020a492490293350cce344c6bc80a104ba07a4627410587ea1f8c41792990fca4b248f8835504520b9451e8a3b1ab211440838d130ce602849ba825d03c604146bc867d0bbe0eac0f3938f189d079e1728d590ace1f8c41783f2820b07f405086730e020eb40f3810488a31c346278d7903d20b5a1fac3f51af21c340838d1305ca069c62743f58b12313a1f9c2e51a764f348fe41058ad2113c228847308ee0fd41f9810509e213bc256850f2d551626338835504520b940f48871027e359c68980a104ba1ee43de9299102a0b5c9b68d5916d633a22c1c337268d0b9617281a0882b516c2e7420d8ce20832172c2e50aba35fc2ad8ce90caa4dcc2a281a5194e0cec3a288a1093e4d3c62741a586b606921cfc0a11d710b9617283ff1a2618e43aa9653266a1b246ac8d79114614f462783ad15ba0e2e2b581091ffd0b96abd853b23f614fc3648d59020e1d5499a8d130d0a35e41e183ad16da344c156856b23fd0b5e1a9936e83b302942f5937c83af05ec78941b18d0611aa0d2d2751af24ab43ad875916da18e433386830d921be43878c4f1a2635640f484e910ba21948c987610ed21f540d28ca726b64e6c6bf8be315c647e49c141a586a20a5c905929d05ca09e4197955c8343076464a81b1034a06845ae839f1ada075c6b881d9192a2b4c16b8bd128f6335c1c5829885af06940d08b5d073e35b456981d71ae2076464a8295053257c466b41a583b2325419b8ad28343160c0ec8c95028210543f192990fca4b7434282d70f32492461e8d47052e1c1408482e705d616240d281a10ad6027c99a8d0909f20ffc6b391af2b92176e1ee83be8b13075c6b881ad06ba47141be86bf15a609e490c906919ad160e0ec8c95044e2b4a20ac1d9082a32521cfc1d71ae2076464a865d073e10540eb8d710cba0e7c0ec8c950fca4ab45ae82290b050e7e0eb8d7103b232541978333073e1d322c3c35d2505160e90a81d71ae219dc32e858704f21a942f085828b0f076464a93351ad219c41068c3c8b074cd461e88cd1ad1075e569865703b23254113833b187a075cabc44eb8212546a274c70105e5139605684af0e1e57548c344c58d921d5220dc703097910569a78c3c862b08a418a43b98836188c20a43938b4a168c30b42d787261f9c0ec8c9515a6089c19b82d706210e4e0ec8c9507170a5c61e42578c924b8211ac5df0bba0e2cab7420d86a24a740f4920f04ad076650a8a1315a60b5c0ec820d23da510c5ae8c3d06b64d6c1938d71053e0e4c5e88235067e0ee21edc21903b508d6a21832706521b1436582a70c6a18ec11a958b182e0e14013420d86b60d145e883471ae22b4c40988a7253222a490a86e30e6e076416b820d0d961be4196822f16ba1c3c3868c3d1a8e35a414981e90ce2173c9c084e505d108361a28bd1068e35c45698813115208345ae91f105ae2b4ca5e92751ada30f44438d68841b076450a8a13045e56320ecc35b2982076410683db17a24d6c6b88b5d1ada0b5c56994e52cde34242a28bbf23e64e0a0eccc3d15a608349ad8d71068635b45ae827d05ae351c56e81091fce3f5ca9981d91d76028468443db95a64d6c6b8834305ae4ce41a2863b281630f456e94911a8d08369bd96411a8e1a1411782d715a62f4419e8c3d15ba04247f383db04ea09cca26820d1a8e0b5c5698c3d15ba042472a8fd7047a3f2a1edd6411a8e1a14117814505ae0a1c93a81d91ad2)) (q (ReplayFast.packedGroup 6 0x1bb45994bb38dca194cb3b4b5d88f2452a5a5c8d5012a2322599c035006e198c2e24ae38c8e1a42490c0330062248480c8f51006600c4af34a3d8296052472447eb835e1faa50ac2ef05260ada506c03b260927ce018803713db3a948a9840d22d926f62f48a1a8e331b5c15a82b30e31260e2cf9296924300cc01890a490ab19243a1481d832a06347e148039dc6064475a47eb8ace52a23c1c6490f051e9671f8f5102963d1a3d0c70f28091e0e2b288028f0325bc00489948ef7262c04a89948e63193c32b88c88e4b00d401b86450b8a4ec235bc96f12760bbc522457f8cae2d722a0c6e50f0513f61de850488ff00d401b866308fd120e35b8331258911feae285c10dda18621cccca122f507463598bc2812b1bc4a434007817608f40e887a50f421fac3bd8399000e0252215c38300ae1ffca0a83ae87474fcc056930285831c0c43742398aba0202102cc7b0ac507760ee9149087e450a0eec44708824502093c1270a0904d609981b8824f11642d285a71f2502be1c183ae80fb37fcaa98dff0b46169ca78807d015e1cc2077c0c9047102be05785a30b52555c57189f2815f2b8c102407d8e6203bc03e80af026a504c6e38179144a36ca057c07d1bfe21542d185a71b4a0e9c21589831b1901f603e8dff0b46169c05783a71bfe215439280ef0afe10ac4c18d8a815f03bc03e857f0e6237fc42a87250b46169c4f682c1026a26f40a58d8a80fb37fc2d185a7074637fc42a872501de01f442a8dff0e4a2ccc3988921142a13f405780ef024e0bac2a0847f03ba364402b881d0296120c6d095c11b81120e3928483026a504c6e844838876368c6cc8483087e1a346c992ed1b3911fe23f8dfe8a8321546ff85a30b4e260c1608d9089fb02bc077812705d637fc39285a30b4e1e041d38073085628340ee8057103a11f46c5814b02ba26f20eec02b005a00a40ee8d80815f2b8c2a0407d815e13f4506807d29d928565a58dfe9243248450a8d8e924337fc23f88548e6337fc42a85a30b4e248439882c11b1d1cc66ff885512421b1c360873101de1c942d185a7074e10ac6c68d8b1b0e1c542bf855b034124864908a1581de37fc0ae814b1b5228546e6492181de37fc490815d0296367c50a8dbc9243248407786c70d821cc46ff8855130628f46d2878100e6504c0a58dc6947b37fc38a81a10b46169c2ad83a6937b368ca098dc2924303bc6ff88550e4a24844f6898382ba03ba490c0ef1bfe2154392878100e6504c0a58dea90ab37fc603885483bb36140ee8d8690ab37fc2d185a70c62215431e898290ab37fc42a878100de03bc4ae89211b9205246d34921829e05846cc485590aa504c9304855aa2637fa3f9c6e710a9175e1ea847d1076145a2a0c03f007a37b227ec0c11b29137e0408bb68747101c1d342e5866e2dca077c0ef1bfe137c1d195530d8e18dc31e86cd0b46175c27e84611c0e384470d8e21087a0b921d1cd97289a0e8a273c9bd1c490e8e318863d07450bee17d81a089bf301c6ff43a3886a0e8a1cdc4a709ad04a65c38bb306722982077cdff0c7a1b341cd80ef09ce04a223fc5a30b4e0b02094cdbb0072027c36386370c7a168c2d386c11b0600a451e81590162055caa98ddd1baa376c3928b4b0b7642046ec84651bae0e9ca788dd30e6210fc2038de102521c5423f40ef873637fc2d185a70a824984aa987251696137c07794f112421fcc6fd81571b211fce36386c10b760dc439787f3034a2f7671289bd1c2103be6ff809f006e1b1c36686cf0d822f7407780610f012f769f38b4b2aa61b1c36684fc9697168c2eb44df9bfe49843928dc3013e370421f8b4b0f010b9626f857305c92d2e6e0863d1bfe1c9431b84652aa6371c36386cd00de01cc5a584fd1b96137c1724b4b8ada06e2490c6370c621a8a2a0cdff073618f436684e7874610ac2a043a38b46169c1d3439b874618f4366853b013e37fc31b863d0b4a1c942338b0b07362484705843f1c090e6e6ff95530b4a2c2c36686c709fa1d4c1cd872505ca384471085731c350b966ff87252aa6151467d8b4b05c90e6e273839a85cb341417283431559139e27384df09c236ba273ce0309ce36ca3a9c12d27950b9631b85a30c62169467e8cff1a0a193c36f874511524aa42d785e10bc6179435192f905c90e8e5ee809f1bfe1b1c31b863d0d9a16946ef8d9b0746119c6ec8b0b0882375caa98ddb0ea613f426f859b19f50e8e2d185a707c61c941d18ddd084a2f8a603c3e30f012f8e0b58d828bcf04ec0dc447f8b4616946878d0d0bc6179c23f4bdd9bfe285606f878101f701cc07d49218882111c70047a987be285217dc5a30b4a248213bc63104ed07ae08e82dd03d60bec3d487da84ef1b043a54275818e06e211cc2690bd5073e17c8239039d07ae0ff82dd03d507ce13b81f304e92f462f285e303492e8e2f0872c96db1a4490d825692e31b1c2d185a50d8225c439641f38b4a16a410781f296c30c6c6b24b5d844e25425a5c5a30b4e1b042b083a696672ccc1ec83d71c112cce7068e168e4b168c2d3872495c716942d494d68b770afc2dd4ad38d6e59c4a3e4ab1a836025a51eca3d02ba052c6cc4a958e8a4974989471999221c6251ed2d71b3528ee3fb83ae942b16942d384f7077d284e6f48df3047a36424e7c5a30b4a01bc0368614937b) (q (ReplayFast.packedGroup 6 0x1a4203849d00ce4cd44da86970e6a270430c85e913e51cd600780370e0e33f4b04469784a2160c4da80951376018c0348407093a019c30a89b10bc627ca2c1c06300d202541288407093a4ab4018803500ce160c4838471051e1cd445d45838d2e160c1a780a100c601a404a8251080e127400592ad015200c4008803724ea0ef40ee840d1c6a10f471845838b06025434b8007148219543779563131e02840058063255a0944054835b006200dc785840d1c5d1a5e04a806300d20944203849d00164ab405495088b07018c034809504a2101c24e800b255a02a401a84710b060284774458380663e6437782b322061bbc15a911b00620dbc74c815d211512f63718582856f1b8c3ae4251a55a0adc128918d12150ade12884bd0d2e1bbc003827d056e463452242b7a31a192434182b72cb6264a15bd49711a5094625e869704a2001c9568c91122109463a086ef0d2e4ab4032800d04a20d6ca7288bb022223dc19f8813114e1f1c37786dd0e264ab4032803100ce0c2446e829305de042415b823d1ca1094625e800b255a018c05287410d2e09f41ad87130dde4ab4032800f00ce07bc18488bf05de0d5c128477b8c92596a3a0c00d0016051c6b347258c921ade1a89562897b1adc04a918d034a001c52092ad120e1a5c21d86ef00ca018c005800f00ce02940f7895f06120a4c17786ff04a20d6c4c78335111612f43f187d11819094677d825121851ade04a92ad120e0d5c4af46978dde025495686b70d2e1c94483835b12be263c19a89bd0b5a28b2392d18d0d6e192434b834f0dde1b8c95687250e820d6c46e88e505260cd48f247418c920d3c37195630cda4ab4007806706b607bc49e82ef0dfe56fca4488490bc2574a392c34f255a242cab1835b13251a5e01a80371d661afc3838069012a019c38686190b860044a7283bf0d6e1c9437786e30d0649ec1ff854508c21cf423688a9114e21e44298697034a257c50f8cd7246d1a5e95686950d2e19b44c2890a8d6f1d04003918d0d6d1d0600380951482001c95689110cda1a0c3ad834f06b625bc4ca8741266a28da3a0c7032b111bbe37792ad11b2018c005800f00ce041c054891b266a07c449680a1122a07a477946ef812a24bc95688d9001e019c034870d0e0e07c449689330c324c2c48a45fb8e0e041c0348011266a0ef4032800d0a3e52fa261d25d246d0256a608095000e0d3204ad54f006a001c9568065001a003c03380951266234c522833f187a07bc18489670526130c51181cd021a3f22261c007148a1cdc956890b006600d401b865b0bf617044f28a310bc21c0c0f4886f2196130c7b4409580ca019c04a8309122a22f4003893b0686019c956800f03de019400690fb219a0b740868fec812b019c032830900d2521429880950e820bbc3774741806625244a68be31f051bbe0068065022200cc7ba8fdf01ea252408489cc812b001c1a086ef11a9001e3bd8033006a001c84e80630ef6001ca5c92ad00ce0a3c3a088d9117a325467340078e8212e4032803300d2245c0038925126614d4674891e800f245c0038c5f012a1cec019806700d21ad430d88d31696278466b8fa4922f001c48b877b182e02b4b2186cb276e18bc3ab803500660b241b4806700d2025435a861b13c2018c25c947b09464ab414780650a6a04140af8a0a922f001c3a084b900ca00c40348925126614d448f851102d23a72003c7410ef600cc01a8007059224cc9ad8cfb122d001e3bd8037222e00c47448035215a12e404a92ad00c6003c0338069189e1ad4a3d861b03de0a3c2519125219a438c88d840d000d313e032806706111d063bd8065006a019c1558cff0e82313c85682b3061243ea627ccff0556313a3a0ccff05561dec032803300ce1d047c44cff8e0e1dec375874d19fb18bc3aa4ce78ef600c401a8ad3a1c639fc12090a28ef70d2c3bd4a0b806600dc8ea906520c23d3482e84c912c12786956800f00ce07bcae949bd84520832082c98f020a257c00489e0930b335c4de477b865e12e49568063006600c4006800b001e019c9ad8ce70dd61c1c9cf834f06c20d8c1b280a5028e1cb40f785e10ef623644928cfd122d1dee032800d021a002c9568063014a12e439d8033006200d4505877b130a230c0d781cd24ce4bec0c690129417019c956800f03de002c03180a5097202540328033006201a456988ff141633f60d7814124ce405c128901495a70a5439c92ad15a64cd43d54ce789720194034853526b61cec019803519ce1dec4c2897d1326245c7b188c299cf339c4998cfb923e002448a4ce7a6b600340058141028e339a674c5111f39339e0198031006a409c7a58e6505660574818836f2049338e9568229044e22ea0eec1dd1e363c7421e8f1899af17c42f28a2c994f197433b86a4994b19e4245949499430cdc0e6946b28f93256497827d1179324613e88d498f705448174c6d806a00dcae285c30c8a5612633c0ad2349313e03280670e83313c184874098bf00cc01880351eca09047244c4f806600d415782b11ec91d06019803521520ad47bd462981ea1d0202cc059001a002c0088628987b1b5c37189328bf7196c2fd4c25806600d4197909d2521305e0198035015a0d148d245fb806a00dc2fd4c0da55a003c4dd89fd2c7e28b2603c34511852f8e07a89149787) (ReplayFast.packedGroup 6 0x16401b86df0c9e01949568033006a0b24197800b11ca24f44c9800d0e8a22a490a957100c74cd4424400d80ca01642ab897c8017004401a803305920cbc02c803719c6002c00881a30d9600d401982c9065e019c956800f03de001c02c80370dbe16ac034834f06aa237448592b9120e186cae992e32d1a240a005cc290621001e008830321be1b2c0038689006e16ac056806700d2018c3964007812a4ab4005890719c6001a005c011015a0c0c86f86cb0e5a4cd401b85ab00ce01a430a80950452001e00383ef0c6600d4008803306060b2419790df0da20a4404a8059006e1b7c3278065001a002c96f834f028e10244a8409580ce4ab4007801103de016401b86df0c9e01940568033006a01a4472893d0e0e0c0c39682c90bc20cbc04a898f0bfe02a44249085119a25d442e85592759025601b85ab00ce01a43448063a66a185201bc065002202b495680630062003c01a803700ce0254472898b08d22ccc2e1865b03de24f44ba88c3051e263c13e8105132617f4424809303d239da082c065255a025447280370022262c461803508d2196c4c7827d0cda02b42e185e11666016436b92eb243902560f88059002200d401b8105012a11a4464833912aa4a743f287e910f222b41238a230152287c336827d08fd091e71c8058812b07c402c8011015a02544648b33117e231c12388d306764a749369100848f004445f8297006a00dc05685c30bc2019402c8737255a30942fe87aa812b04140f8822900b2004419c825121be0a4404a866d04fa11fc43a91930ec21eb418b874302b2091a23fc01121be1b2c18180ad17461a4204ac059067207c42c18351253a5a2c3f488ad25c202544ea425180b20ce40f892ad001e019c0f7825110ea11fc2c18351253a1fa445692e10dae0254511458392aa196c4af447f802202b4344866d04fa1a4463685e11446574c4c2425180b2464c3b0929d25c21b5c4b341f1a55a22ec671805906724ab446e898d00b24ab4acc88f0820b01640088035006e19142348730812b00d401b8011015a170c2f084690cb6016435786d724de06943f285fd242a257c4668a2c80cb305c00840598022305c0038095134a4ab44888995045225bc082929d0fca4b7446a9069000e23549568911132a25bc082929d0fca485404a801104fa290402c8a2900ca1c343838a372ae22912032c00711aa001c4ca8065001a043400592ad00c6029404a89a5122200c413e8a41257207c41b281470126050472f8e4b030238a20f8c105002200cc006800b006a0b241b48147124104160038995066e2352054c00707dd02560038011015a2ccc04a8a410cbe305c4ca83ef12de291400489ea812b001c95689111922001c514868900ce01a404a861b000e4ab4488866d0022003c0338c17132a07bc4b7822906a2574c96c8a36812b1a24956806300ce0a3c003870714521a240338069012a4ccc30a4095800e25bc03392ad001e07bc48895d3146e178c0f490bc80231bbc00392ad006600d4082801124ea02540f8847f01522444481864904a2242c37d8fa50e3242ea0f8c035006e170ca4c85c0815302540078067255a004493a81f10b0602a204ac01124ea0254007803700ce01a430a86192ae618bcb044583a27e095486d447f802249d40828095130a094451885e314450946008939e815300440058063255a09440548f15001e019c956801124ea07c4005806304a202a43778033006a3bc47758eb1049e0ad41598ef71e0e0db477f4011800e0d6c008847f148a1e044f5447f8b06019c0328011061211fc1ad800b00c64ab412880a90dde17ec4bc8db1132517ee08286490b0611fc35b86ee8b07019c032801106121bbc23f8293001a04341ad834f020a002c03192ad04a202a40038911121651b4472864905de0cd49908f01031a3f92008c6ef08fe0a4c032800d021a0d6c1a781050016018c95682510152025400380690bf61284008891111da23ec47286e30c9211d419a900726420634793401186b604142c186ef000e00444d2877b12e90046008806300d2094404a85fb094200c401b944724910046034825108fe0194006810d06b60d3c08292ad001e00441dd95510d2d17ee23f8065001a04341ad834f020a4cd42fd869704a201a400883bd0b060254956806711da23a448188f717860eb408488ff0c2a400234bc25100d200441de86ef0526160c00386971092276c4cf8a3713ee1ce444584a717861c143f1898314351a5e0058063255a094405480070d2e271c50380a1075a042475f469783d21c0c33686ef0526094439b86e30e4a25e44be8981094e4a9a23fc35b020a1bbc00392ad12de23743bd893c820b0254082869712bd041604a847f020a287c2f089e119ae4e7c0d24697a55a0254483847f0bc2278451681e90e06001c5208105143e193c39b800f00160034128801108ee1bbc1a7835b131e08a4222888a88ff02540038a41020a287c32785831342003c005800d04a2004423b806700d211fc99a83bd0c2a28b434b956d13f91a5e37786e3006600c401a8895075a217474a8f9521661d8415a816b0e8911fe04a8105143e0944031806909421a5a082c583012a26840338069178611fc93a835b02091a5e01b80310b0602544d084390a8a001c52086ef10220734467458384a2160c04a89bb00c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20842ad884f10560c1c24785928923155c1cd43078b5612443d383071f361ec23d3c011116222e4ab088b2892312442ce81b7036a216c00c83a50f4d0c1e1838305102222ec2ce47a38c9e2084427855b1056004447787a313be55844a347a3892255b44e58593092222d429485270d561eb42f08fdb112a269a2d9c64f10421fd445385b28f270cec18a45b393324f5c46242238972290c32788210fea229c42c87b304462342225c02d00560cd4b0842238972290c014802d102624c411183430491088e113822513224dec484404b82821002008c223146a00a4017802b09722844025832f002228bca568707133a041c2a789b308de0ee44058793035e05da008c223146a12e4508844b133a153c2d989d9005e00ac35980108b67088c51a84b91422153c025832f005a00bc4118a0f1195112e1118a350896553450c444b844628d425c8a11005a00bc01586d90f4628ac33b924913b227d42a5844b104a4aa42d986531195012e1118a35097228444638a2f009628ac32e867723861d34b5b92491432276435f899d13ea041c58f89b2918f088c51a84b914221baca5687070e9a470c4ce81070c5e28644d9924913b22c7c4fa404b844628d425c8a11005e00ac3d18a190de2012c9048545133a276432584790d6657ec91680108f47088c51a84b9142200a401786d928de17c442b87f52552202443b8897249a1e8c4d989f523365a4c2a2899d08f20ee2111c8cb0cae0d0c01488c725c222a44558791114e208c4038223136600ac464824502ea267409f83f913b246ecafc48c38ad63cc2122c029005e3ef2111c9d90446267432a88c3005200b401786e10aae1d14454880725ba106431588ce8447088c32b88ca8447276437088c9048a28ac33c802f00fa476c11188c3005200b43a288a925ba233e12488ca9193155c4ec4821805a00bc36f85b2848b230c122899d0c9200a4017802b0ab21d0c45388ab10461e440ba813f232e276425286e109ad091612288490c92232c014802d0672089c12492dd11524ffc4ec42459196091445488c70686095a122c8c725ba4aa41fb8649005e01f401685b31432198c4108901119600a40168244918f1b844ec48c38686232a407c1f503ee01d401283bc800f001c40748bf800e258a306c0070c19139600384e487eb001c1fa421b800e086a355c0070d550c8e00383228657001c19548bd800e55f245dc007238d223e00392289117001cabf487d800e4a6a437c007251d21ae003941690d3001ca92485b800e4702419c0072839204600393148fe7001c97247d1800e4a8a3d6c00725011eae00392268f03001c8be4027800e009a03bc00700ed1deea0d81468e8307f410390c488570f1c215473595160cec55a423d9d1208f4856427b8dbe09ea398c59f0dce0a4c44144b5896a12bc1e1471da3b206640c38fc683570d4c0d5422b8ace08aa38cc569184103e606f80f88def0d5c9d44231827608c2377c227194107ae0ff81ea8d7b0a7c43e429d8da20a7235bc6d710651ab63708b6288ff194c3f942738a9611fa045c08b04e5120e11384828b9b04b40dc42358c7208d22e0c6d70b99106e1a8841a8b4f1ba42e044018662169a0f8c0cb03e102be1e380ae806b100401a4697815a4a1a165c0ad05950b4605682d0859b02b4166467b815a1bda337c70d26e1197e3728c3a86eb18e41ba461b8e0649c2095c0ad025517fe26d94228bf707eca0745c3866e51d22e0c295211d16be37493da8b4f1b9c4354497892a125a2cac02f249d160e00383ed043a4a4a07cc13301f24dec0a344d9867a2e3a268c4d120ea42640cf8ee489a3134489e81871e6113460c581891e2d12ee19d9668890f1d848c9829528ca1894188447f8dd24fb218ac141062911a68058f2f03024252232d00b031a3cba21fc17b1d8110262a38395228d0fbe1d68ffe8747011c02184af2a590e4e7ff843f20090c5e023804121123b8c21f9082859f1ec4a61956d264a3f4c1ee83df0872542c2ca4273800e08cca914251a0da121c1fb86790b4e169403e94ef07221194a2686bc848f001c8368fdb043a121c33c83f7205a1184a8b80c907c2475c36086cd0d8e0e4c29292c70a01029e05682ce810f1d7c05580a70942126c043867b2a51090e0038be4846348f429941f188b2029a0d1c0e510b50416037806d0c3102a636b86e32469025601580291c75023e09b83a280d3001c910946280cf198c9de944d0cdd019637e850d23d10166326822504fa090a01bcf8902ba3a2201ac2310146023a019c47908e231aa018ce8d2b6243a2008c4d90d5a1342007c22f04e50036056836705920b3410a81c103b5002e1138c8f2539001e008800b0522068c056964306da0d8403392ad001e07bc00380370b560194018803500d249d430b800d052e23944c98c07109217940f4888f213e08f485e400d80b221a401b80070022259c0058291034602b4b21836124ea2564175832f00b21b7c3278a948017003402c833b001a002c175803700b24b8c45388a110a6127c0199313266a4ab4481929d12b100ce00392ad12164a744b3400d801a00cc02c933f006d00ce032893d000e264c37f92ad11ca002c1758067001e07bc02c80370dbe193c2cf87371152229c954921510a62214ab888492ba617842d7871d097625f2005c011000e) (ReplayFast.packedGroup 6 0xf6c10c8615004203ea395c6cb05420f6c8e841db8e361fec047813700421c2c0ed84d700ea1634296471b860651dc164808f27191c6644c8c768d8b3a1c7c3815d20dd1af60e2833d17ad1ac619b81c48c8701bc03a828e8c5b1bac3a6834f0c5e55ca313cf310332403a303c033278a324a019c03318b611d462a45fda05e411434690528bdf031c78142a98e160aa220cc5770aea459a154d6350e5508362f78a7506a20aa20dfd18d037d07060e085c4837f06fc1068cb12a9e33549ad8c5b2392089ca3e8b2d0fca09f48f89374841b553c0df82ab0dd6181c14a8331044e51f43f2849f25ba106465b864d23921c1c593894104fa016465981c9242617f465a820d17f910660df82ab0c0e1064aa791c91662069c6044419aa9e126420c86eb052a0cc4a3e849f0c9a1c2c4a084750cd647243138b2f238615a40d794b306ca422220cc4750cd651f43f1882f2392189c5958aff0aca1c1420c8b288c4f1934a3e87e510f21efa303d54f0c0e4d6c63091c90e0e2c4c3138c590bba2fa4112866b0e3202841d583ad07e621240f193aa8c4f4724589954f18c21bac38c83ab095e13ee924863709f5181e9ad8c54837f2a8c0df85efa6b62a220dfc295066606fa154d1c9149906fe8c68a9d2392293493787e70f3205040d781be80a317840284237803e009411b40238046009415445ed80ea01c429645dd97d20a4c5c245cb97120a4c5f645b3852629ca2a9caeb03d22dca128c26d0ebe190a123c24704a237f2297d0ab21f20acc7be44bf8542076a165c4af2bd9071653f933515ae4ab4529867103d2071456d8707273e46343aa834f06b62abc31c8a93014208a414b825d07e61edc562919310e204fc8c341c5838a530454980091575071638992ad14a64cd456b81e915b218442f4968321b648549af81f712d2225c0e2923714d24e6c1658a93065e12fa26ec6fd10be214c9dc85cb09ba1c5a26bc1db05fe4d0226ac74f0ea21b149ef44978cca3a24a9e911a8923024c07a85551c85123e0399350890f086410f80a689070b2c15081ee89030cd4243444b868a1af220cc1090a5d0e2e1bb821505950c6638485fd060f1bb439642f3867a2e42167c34706962e42122c65d0d4d088e13e848281fb1604b0b868e81c309f4ad6405386b64e2ca4b404d9cba3a742718e96802301fc0a34001802212e4000804d00a6289c376918d23921c1c4e2890f01c24e4c395872f12721784175896d06ae0b3a070c5070a3e27a45028701075a15ac8fe8831242a0bca029c04d0002088c1228011005e01f4015918d23921c1c02986ed0e561cb428385270a3e0c0c9af83c101c20c1c47a894b06ae07a407e835b1ed50c1e0158307134e23bc4a383ad03d23db2183c7010e6e1684017802b0dc2129c26a881f109a0c1c4a1829312310c1e01583ad1f2d014e8e4918d0e6e0c644d788fd13a627c437084a70e020eb42b5805327261ccc49382eb12a60a4c3ce4245844600442f08245063227c418389d28633472447e93952966249c4a9835b0e4a2622183c6e1231a26bc38083ad112a15ac029885d27261f14493939f08960d6c4c442458c121bb4008802f00fa463412283c10e0e47248c686ed0bc219249cf835b060e4d9c18c88f511d6236c1d6838a8633192418c8419075a25dc35689a6883325fc35689ca863300bc03e808f005a00bc0158f5f0b723e3207ec94b12461c944bf40e181c203f2183d39f06b60d3c38391c9231a4e4c39782eb06d2165c2cd854524460c641838943059e246218cc02b11b6235c47186e305260cd44144307814217bc4a58923059f0a4c9c242458e0e46341834223805e01f48c691c90e0e088c12286ed0c12181c4dc890501420b3c183c51f09624b1c57d42cfa31a26e40088029078227ec1d6856b04423a4ca9c8f2084471c1c1118245a4662872111c7072392463400886ed0e561cb429485270a3e4d9c182935f0782088c2f6865b0cee125c35142239372241403d92d313f5019e2f085ca809f147c0274053805e00ac283851f13e2129c8fe93a109a901461758732809b00440268a010972290c39b85a1240a1f7ca4294b3137e259448481a5069e0d6c0f48649132208a4316956d1345013600884b91486278c02689bf075a26fc0288823114e1c6c4d1855b059e1772028c6e1005e00ac248404d8972290c0008a21009a268c242866309b6156c18c886300cd01364f186e1091e208c6724001802212e41118651009a290c36f882110ae209c000848f13c5000632884b91486208442b88271012213c41586df0ada00a401789e30aa610641dc82450c4e0002027c70b293d01361118011060e16cc328882110ae20243fa88a7104e213c41586df0ada00a401787a308320ee412286270002272c9ca822d12390006026804f00a60144017802b1782135c28d86b1107a1ff400084810bc6172a3d1c5450aa6272c28f870b23f6527c22985928b6716cc008448f805e00ac24745b38ca2208442b8809109e20ac36f802d231a472438385b3128623ac6f89233137116ce12284e90aa623bc0f48946891f154c1cd43078972123a111c0110972088c183848fa392123c48742f385e607a44b6448f805a553c4f48a3f12da1b946f84307805e00ac32786df1042215c41391c90b661e8c183850709aa12943d843078c9e)) (q (ReplayFast.packedGroup 6 0x21249cf836306ca07d4083824a8803002c1a380fb0696125c5c584a7082e1c1c8e885e10dd61cbc2838b8f08de100224bc4170e0e4744375872f022e03ecaa78497058b12e429693350589125e375921900160d1c20b870723a20d2c375872f27e6045c8e480fb2a9e12e40fd81070156181c2968131027617ec07a847f9e7a3d4c0c08eac88df15542a044498aba371220bc00b06c24e7a209c4a70e0a4e22204c3ad110620b48fe429986a20a62125ca5d17162e445758b870aa61934112827d09d2415c7b3885d02ba092a200d21917090e36081901f02f206047664023871a008c1df43f18b4219cc11387390cb20fc47dd87770fca2054a3e929d08922de2167c2950b6508365ba8297170906fe13e89bc82eb032403b41739eb23d2c0bc8f4281f752cc0ba80fb0e16002c1a583472a9e1bac1a7836306c20d94397851f041a05cc5318ab92abe472490287e5149e18845554173aa9e002c1a380fb02ea0d8c1b2870b0dd60d84397851f041a0d3c0df854f028206bc0b941bfaa9e002c1a380fb02ea0d8c1b2870b0dd60d84397851f041a0d2c0df8bb6841b101c5468c7718fa11e40d791c9240a2c5c24c827d20bd06fe113800b065e05d41a7947d0fca4b748c881c90dde1c2c37583610e5e147c08b840701f60d2c1a38d230b4619842e2946300460e820bac70b00161bac2008175295a06fa0bbc0c701920df20bac0fb00160d2ca568b9881f7002c1a58347065e52b40ba820d02ee2e149028b97239203ec5764177841a05d4a5681770e16002c1a5954f0dd6169c8ce8413072a0b3c0499189280e3a42167c3950ada12645ae856d09320e5403e82cf175e024c39c822708de0a0c74684090cce026c3a48082882705d42a3820d295a05dc005834b068e553c5c79205044e1ce45eb84790cb215b424c8bab082e19ac1f888011c1e219a106c00b065e05d42a5820d052a05dc113839b81ea05c2106c70b00160d2c375820d02ea169ca56817700160d1caa7839b0126104a1cdc0f50b4e52b40bb870b00160d2c1a3832f18ba177423f85e123a21e9c1cd441381ea1d8c64d84791c9254f47cc439b8f8231720bad4ad0e16002c1a583470dd605d424b8b8d073622620bac70b00161bac0ba84018a3e1cbc1b7855d0b2d05d6005834b02ea52b45ce855502ee136432682270e721c2c197954f0dd6169c5e5859f0dca0e5403e946305221004b179189179a04fcb39946688032e745d4964d0cd6104a0bac0f5295a05dc37581750a8a15543a5925119a218ccaf1840082eb03d414a8177044e52b4005832f028235f43f3879102ea024c0dfc1bf069e52ca26cd4ad02ee1c2c005834b068e553c3758bcf19aa1d8c6b0839b8b46198442084d8842701141098076841b4fcc2dd872e82e306bc0a081711af905de24b817701ea169c38586eb24320714005834b0dd64674106839500fa0e6a24bc70b00161bac24b45a78e16002c1a583470dd6168c330884124321362160c2930581083610681be89b3518c0e0c0232b520e840e041778e16002c1a586eb02ee299c24bc51f0e5e0d84a59417780160d2c1a38a5d065e47249028a4714c203ee2b48031835e4fda005d54f0dd61d3c3a69209238618c407d855d001607143ce803114ce298c536839508f205dc385919d2bea3e448a591172a7a05a474841778dd61d3c2ae800b0f3a470c0e280fb0062298caa78a6d14ce15145328509094e15042f1933514d500c60bb8031001629e49ad8a8d23921c1c0838a4f034e2aaa0bbc49701ea1bac3a7855d00161e748e181c5072a00c407d874d0c6248249ad84d906661c1c0bb44d9951e2c7c38381071515125e07a86eb0e9e1574005879d238607141ca80fb0e9a18c4904870b233a0e6eafa8f908063470c00581c50dd61d3c2ae879d01f61d34318854524122ae41ca803126b61c62018cab901ea0714373859f0e720a54199803102ef4674afa8f7e80631be4385839b1585002e375874f0aba18b48e1920900164d6c01881bf02ee1bbc38c4177aa9e18b4005935b00621bac3a7855d241206fc375874d0dde024c19e8763092e31f2018d35b0dd603ec9048031170a03ec37592090e9e15745ce91c90e0e2bb40838b75034e2e5a018c17726b6002c375874f0aba03ec8e192092a9e024c018833709b100c65c68b8923921c1c23c839515d64674083827d093200c224bc479092d13660a0947282ef03ecaa786eb0e9e1574005817726b62e442e1807a82ef2f3c3b18d2680174d6c375874f01f618b42a291c32412553c0058bd719361af466e8d2f044e51f404980f50fca1f8c3f392dd0f8e1e4483485a7251a05da005c6eb0e9e157407d862d0e9a19148e19209001606fc26c87bf08f247245ac400b973e2e3c358809323922bcc5be827d00151efe375874f0aba03ec3a6863123864824aa784d923921efa26cc62d0dd61d3c2ae9209037e03ec3a68631238609f43e284d918f2024c07a87072bea3dba3e2c62d0dd61d3c2ae9209037e0a5414c47bf963a2d1c19880f50e0e041cafa84991f010e6e253888107351ece0f09483060a1cca3d3c30503c11e8e1138e848f3b03ec31686eb241206fc52f47998cda19ac3348b3c8e5705a40b18f568e3750f48b541db96b611c459d40fb86061bac3a6863123861d3caa7871b0e560b340ed93970e66) (ReplayFast.packedGroup 6 0x426a468c85702ba1fd2316c8410a821b9c346862c919f059c7c448cb82da41c2464c2dd20051f663ec962a804f0a94013424b86ae092a463c07f063a051a316c62d2115231660980a1160d22668358fc705ba416a14dc0190fa1053e44c829b1f42053c7a548bb8d1a3cca45cc14902be40da45ac11902463f9242cc10928b902d605f80b4907b0a6c41e885891330a6c0a4816120990a6e14d902482e705cc44c92cc916705440a98e8891633d240b48e62913305cc0a4889182ba3992446d0111fba1a3480348878d1a44fa441c62f2475220617082dd21fd219e7fc8fd505b23f92158c2b121fd1196232904c90b7448482681571d4109a6134877090b344840a6904c887f21042fe81790b4e10fc3469010909f213c8128fc7031e41d242bce7f1d4a1a3474c484f909e40fc0c18fb4909f05f46244417882e0df23fac7f51ee514ce24785328feb3e943468f988f3b17f43ce87f502fa1a3489742bf815a0afc396484da2d243cc34691768dd74074375817b02f23af235ed0f31ee6132c875440b8802102c35e48098016158a35eced103023ed2205c17b081510fe35e902e871b20241c6843f203d1816302807690834754833483d82c2059c0a78f468ff71a0c1fe8e23014a18cc00f858919321fea415ce23014a18cc00f8d748feb1fd481e81791fed20a682081851f5d0fee21c83e50872007c1fd9348904b43dc2a147438e86105a31fc6310c7a10ba21bc6310c7a10da25fc2cd097e0b220f9c63f03e5208643582cc903f3f1484b819120451e961e487a529fa060478c481d8d0635d201cc03b00710e1e1f28386901701d4405481380de01ac298481187da1864405c0710a6120261c68fb090073de40ae8e80900339f40ae8f7088df22242194417827a0c22207c46f081e105cb0c8f448e8701d4a1d421d8e3a18ac32489290e8505d610e81748ffb396c0ae8f3e8ff71a0ca2c8bf48feb05f40c18fb28fd7572c34a47e79ec241540ae8e728f5f1fac3f387af1c7605bc7aa47eb8fd6058c0af81671c851fae7c2816102ca38fa3d7c16d0f5e39b23f3ce690f5e3d422fdc5f10bd2336a08dc11b0bf51f4e098945087830f7c1e047c58c8e1b64a4991e88f8330fc23a8c1a8f7f3f7c87c82e121811e9e3448ceb0be22f5238ecba72b7235ca014c02b005e00a472040c181821c7201cc03f00711e961e483cf1ff517ee2fd8f37023a3d3a3cec79d02fa05e47eb479da056060c7d447778d12593423a91b88e970efc5fa40c1817e030238ec0c1018602ec735471b805600b40148e3c8e33178c2f88c4a8ddf1bbc0bc817f20191bbe7d98185209d0ff623183df07f91abe3578ede83fb081c0fe90588dd73b2c0c08fac87fb1a0c233846307fa0efa01ec03b0079046e090811a807b00fc01e8fd08dcf419c77c81811fb91af683381791fb91ac638e8f1720ea06047fc441988321c6a315c62b034117ee091812102323ee20bac04102e90f5e1eb916d079a455a1ebc3d70792458a060c5fb0172030473e45fb9cce02f482f40b18bf63b540588e668b3f008c2cf46af9f7e066c844462d9e4e0604803411b824a046c79c462b8bd25992310ced51f6e066c83145fb817202cc71645bb8c921b5c5b645b9832243d22d9c11d1e85169e822908b02f2401a2cfcea91e8a060479a41db8d12532c0ed8b2c8aab10948ee423f9cae08fc7f445538be2178c56f403980723afa05ac0b5017638aa2a5c0db0215150680881811e6513660c481811e810b1606582c4899f0f1417b44cd8dda4682252c13b29cd0e2e17f838a856b0ac415a90a6892f56c404b8663010507be10781ee88df103c0b1888c882f054c0ab8e3a881f40643d240238802008c205c17902fe3b0a200c4010046200a200cec71f4e066c81043f387e61004750840b1d211006206840f229d0fce8a58e99082245a211ec5f5088210f4791423b95a608ec11e43f198f639fa125c1e90ad60eb412543e18c220f8458594cc858b0f8c25142bda12a05bc738429ba12a05547ac4243827203541214299815a0af2125c0a10ce6497c1f987d30c562cd2003c041000d07762dc89688383513ca5b4117827614b207dca97157a06940048a82806301ec17781a4804705ec40e400b8dd6553c005832f068e0d2c07d841723921c1c39791d1022e141c9f9824b273e0d3c1b2936700620b142d1866124a20c643058545004607d490c84b9020e07040fd85fb01561b4c2528537266e17140e481dd0532100414d8ae916ee296c5ba8b7b07e22dfa14dc29501ea224414d440182823adc86982dd1f690a66266817283bb077420084cf0d5e1ba45308b9716ee2ebc14c8aee8803209496e840100f629dc5fe8b0115e22dda200d403103d0b16375954f01f61c1c20b872f23a2045c1624031806208820dfc5c3157900c620b86eb0e0e1cbc9cf80fb26ce002c1b2824b23a217848e4832f2a9e19f434181bf097200c20dfcab71a3a30745a181bf1a3500c60188b030fd62d12018c031253a1f9490a88cd1a4a069c6794031983e303c2b380308497105c38391d10bc21bac39791c901f6002c1a58347065e553c1258c7d171231d45468b17110e09f463c85a30632182c3ac884923922c5c1b1945717da07d47e6424b882e1c1c8e8800b06961bac39793f3239203ec1a3832f2a9e125c20083190c16))) (q (q (ReplayFast.packedGroup 6 0x1afc67e426daaaa023c364853c84c30fb408dd4cd0c21044611086370e0e023c000403d86060dfa01cc801208900069b3803d0236044401c842d083e09846da80012a6a102a088c11b007a4cd4344826d231a0444a2683fc84db00f401c80cf2822000411dc20d081505861f691948237000414d811b08fe00f401c8001041a54d41c6859f02c2100208dc29b007a00e400086890476046ca9e85988237041c363933502364ab41ba4261a55609847c7423b8d1208ec21740c5831206147624039800200f43448307007210a499a868906425024a9c80c51b6a041ca6c826d0d8e5114a088811087d0c8699a8689102218b201cc307092600e422f80390d06124c1f4803d060e00041c49335289a0f5a01cc49307d200f4183800107124cd434483c12812127437384071022109420e8541059e11bc2688209017e0c8423d831b0071124e1838001085d1216a26862c88ff10bc22fc4850a5510be2cc852a885310a408843d7915e02621e4c8410fea05844264321871a167c01184010dd6048441484cb0b290c1e8c6803d0e0e50241108637273e0004344829b07920c1c316872328320044190853728a90f2621487fc860f463401e94090002102a14dc2210c7200f49cf835b0a7e00e603f8f5a800300041b5939f04620dac3ac86c90eb618e446e4001807a542c3448001266a2044a6982310b1a0c1a000c29b044218e43178689007a463422f80cd027606e42c68527085e000404b8ab1003e182cad74001853604ec01e80cd03721a248c6845f044218e42c6939f0e0e0da4317842f266a1c4c000840707824ab46da8038853700f41108639019a04eca0881b90b1a14fa01cc0390a4e15b43fa872d07ae22d403c86ed07920e940fc829a847b08f42fc85f488f711ec4678f5888f70584465446f9e5e402c0cd917488bf0fa42c89432879308f4ad380b7816e030c77c4389942e03442cc43078fea21340aa85fc807b0e24183803d0ab614aa1c4c307007a1f6409d94d311aa14c2183d367007a0c1c08386c90d120e24088919887134cd401e92ad060e041c363868307fa204c4154375942e1fea183c30706ea08343bd86b086eb0c1c09d80d306ea16340dc4375860e0dac1344307a66a4ab401e86890a56204c40880ab060e0dd4088862c86eb331cb058598860f00f42958689266a2044a69858d05fb215c3fa816b10990b3e7e3909903363b92150cef921ea067c87342698eb21d6c364845e84770fa45d6420d84d24aac3b841fd8aa607120e9c2511c4505d6377881e82370fa429940bd817602f48774117816a1d6201bc03720e104461f4858b0a650366468884081834b3c51e88911e9502d63ad86cb278500f60888303007901e6803916b03363c9a01ec221022202b401e87070c6e1f4c8e486890e5a0fb403c837f08e605d4310407984421c1c08880ad0e5a00f41f682cd0da218e446e8116807b1c1c11086370222463434480d9016a0c0c11d80a70da21ec438382210c6e0444344918d273e02b43e980d9016a472499a83030476029c15081f705461b44106811b0e5a0d8c029800b07ca101c15583c10e2617b40fd888906ea185405582050b56051c03c803d03a61aba01ec0c1007a1c6c08d8eb7059e08f417e87db24aa11ec1e481fd182508ee14c8389060d074e389823b0fce200c3a082fd0fae1de43cf877503a639e21e9ce5d02ba3d0a06cd39f06c60362167c20303fe42820fec8c921a1036608880ad044218dc8c6939f23921c1c344800b0606014c1b2872d26ce0fb423782ad283257240a395cd0026124c29483d30ffa036403b81f901b200a408880ad26ce4cd48c683c1007202c408d87070e5a0fb415587131d6e07f417e87db24aa1e94167847e8927158c3ec446fa73e4d9c1b2817282234634237939f06ce1a241108111016a0f9431c862f23921c1c249812f084255ecae383070dda1a842df449388de1a241108111239250bc2ad85ed03f60a3a237c689231a088408880b507ca0834237837f027a14b49cf835b094a124c2ad942e894b0f9409e852d060a50d4a0d8147298511be9cf835b00160d32183d5af23660c1a05ac6390c5e220c219858b08dd02c605a80b088df07ec444420d8c7218bc10681fb094a11ba106c58d0b2250ba088d39f02223c7c10680ef06d61dee1b186218c42570c76c46218c42058c0af84d91c4d188676b8efd0d8913060b1815f1c9108369cf8111231a08848e487070d1208341ad82ad09821ff441985270a52036431b86210e4e0c14a0c877a8c43002c1a6837e83fb00e438988410c4241dc394821303fa3adc44c811b23dd20ce40484c08ffb162c24c44c1841a1f621e9c4c107a63b840c287fc87a70f4c0c4818502c23a9a1e9ce4d02d63aaa1e6c3d3079a4512106d39f0222088431b862f23924634383933502764aec47183ed0e46045ca0c858d06b60d940db957b028e20cc00e95a907b60832471c2210c724e7c38383690e5a1b0c9f888dd8b1a14ea469c121024a3dea400cf27032a45aa25bcfb5030a4142088c8d31002163429482210c72150c25b811102e523668268fa102a23a82469c8091003088431c853e859f0574469423b9002417a106c8d904760fcc167820c91b30fcc11d8aa1153a29d4552824b1499235e782907091ab0f9421c48d39cae060471945418a82) (ReplayFast.packedGroup 6 0x193c0e240bf803a55d201fd3e91d41001e003803f0d120db41b8836312e202fc2d185a50d12378c3e68e110c5615dc71040bf8d1225c41f486c70d9a14d40988121024e07ca03ec3d31f8d00fe05f803f00fa001c344800b0242466c3a4868707fe098c27c40bf807e001c1b8834b27e602fc01f800b257a1a2400381210e9207f410ed0f704c502fe05f87d882ef09ac3b840f385b63dea05fd535029d00fe07992b1000e03cc03e80bf06da0d8c0bb83f7231254cc04282870d0e098c230866309ea0fd401f85250cf507f6003837106c61342090c64308e614d2079c0bf000e4bb4b3540bf800e0d8c1b886b10262456cb3540958c9250dc42a407d80fa001c34483e9025e0dc48cd8689287204bc1fb8427018a116ca81407da84a1a2400383e9231204ba034c1951db5001e00380950d1201a45ee83e900fa0ed42d185a50b52002c1a581df1c4a284c0fe409580fa001c363806917ba0fa404a84e70b4616943608545065e141cb3580bf1c4a048410e80f31bc504866dc81851c4102fe3448bdd07d20ed4aa986370c7a136c3d4855328b211ac203841f1be638946f18dad1c0e048405f409584ee34da034c689000e554c36086310b4a098416383ed139e16d403b86c70d9e002c04a94d1090e01a41a640958d12001caa986c10c62169404a826080e34bbc12782531de5001e03880070276551c3859520854306740cf8ec484eb0fc47b9420982e608240c781931d89082676881991f6905ce78b8ff9031a40fa038c17304ea185403e8173000e0fb434495472bba01c409886190e220a842b1842504110a8613a800702e6551c09e837d06361a241f680710c321c4409895dd0cc612bc1fc962f0a0a228c2e884330b6e58c213ac00702e6551c0988306841312bc3a38749041217120b9c0070e4610bc003870b0e4605cc13a8299a89a102a13ac07f007d05ce062870b000e1c8c2998173010a00fa104d46305324caa04ac00b2cd500fea0c8147063a518a003c07d007e1a241f48007257a14d4098813d114653e406283e90946109c22d81d306f900fe01f85f5000e4af44ae845e807f00fc0038a25257a179c06c405782a217f201fc0070712223495e85e7030a2102003c525000e460c04a8007007e0e24292805706ca0a8202bc057032a456c2fe40f386de1cb204ac88d000e00fc1c480950163066c77c40958336015e45d8f26807f149413a40078a4a1c2c291807d09b60afc27b82cf101209dc3448841076a101c2108007016241f404a8f592136419c84c908720fe3b941048447007e03cc1cb40079082001c0fc868907fa10ec04a8e711eb2419c843907f072e02ec0798382807f00fc3b780570fde1ffc17d4383807e10aa167c07d057e1c2c167847f23a2158a167c6890a4601f416783b5057e13dc385827709b6101c213842107920e0c1e680bf21ea06240c58ef90762439a1e6d1790312062c79983b1227d02fe1e680be870711fc46940bf841202fc01f80290eda1dbc3fb87ef05f60e0a1e4d1610312062c791912b07630ff4065845b03a50e0e748815d1f210bee1c1942707610b3e15f852522b6117a15fc07d0e161a2418382cf057e2102167c3070e1601f4344860f057f2024062842707fa116c042845503e20c7c28286c32c6109de15f93f280fb1a2416782fb17ba273c03e83910c7e09dc70f92612822534421887d885f70b3c03e83910d120fa421482fb0bea10dca9542fb8d12387c6f187cd05f615c471042cf8792121416783ed29ed0b3e2fd83c9059e185695e895c859f12141e49547026e053a062c0c5059d17ee24283c92a8e04dc3ec45f5819a179a279ca250fb103160628be0890b0f2495e85fb0bce1214279965d282214f2242c5f5090a17ea307c389030a22322fdc5f507924af42f38857109a059442045f587921a248cd88a287930f242fa8723085d0f261e485f50e520df40058525086206e406385f9a272402c0cc8f2e8beb10a442683c900161c2c218837d108212bc393830308fe1b4c3ce831d0be9117e42085fd02fe0e221e4c3650e1612bc04783c90e46515c2fc845f0fb117e6205944d0fb10f261b28429079117d6a0c8b808bdb1b5c90e400d86c60032011c13f0045038632680e08b3f19249bc4595823251220f9c63703e5152e08c854a8b131b2404744e5895a13922a9c041117d14de339866e8a6704dc8f141d18db607420e7c203039d1296334860e8853148c34484a523361264a198428894b466c252452986360df2252c5230d1250cc20f84a4896f416c7ea81811de51296385808f0fb1124e443912e88ff1c9c217445f8da65064463442f8a4a2bea1cbd087072e41fa214d553086d109699b94e90a09107e1f4841d81aa1282200c6bf2c650ff6065888887af0f7c1de438d87da1c842984389a2d650a487a43759f4605ac751426d8bf609b210ad12d22764392088c21502210786a9a87ae812f020c04b4111897e0782000c001026e04448c686830a620ffc2c44307860e40947e3819121310c8606585ea860f12dc0bc817f201d052e42390951d42052c826426d9bca337a088c00129aa09b408894d104750446136811100025554295858d06d649aa136c111000204dca9d8689266a204413694d129aa10fa136c111000204dc3449335102254ec5ee852b0b1a09b214dc74f0ea2)) (q (ReplayFast.packedGroup 6 0x526327814881a3156c244859b255a05743e181e524661b2406841e5a4460794089840a891b0d6c08b415d8b36122495692230ab60574a42871a8913166c244848d0e43359ca6c9205266a4ab41ad85eb004a0efc0d840d181a20c1a38ec5eb01890096ae480248e372b7406240d1944a0342138d22304e209420aec1e502b91c5e072915b26324c02068c0c10a86034470a415d82ba456c0624699864203120aec0cb25d101f60ae807d033a4842294c52906fd18de31b86988afb18dc2be46f58c6e587a04bc637012d074e31b81d2892f18dc24b42518c6e09420e0c63703810b2e31b82ca810f18dc04345898c6e1622047c637011d1bbe31b9502811b18dc04646978c6e1a5a041c6370105115631b84548dd718dca0c445d8c6e1172373c63723c51b6e31b944e8da718dca2946cf8c6e388a366c6370da51b1e03580cb02260312362cb1516822c040048b368d8307a425b425984fa096235dc3532d3d1ae66bd8b6f0496356a357c10501b1100e19d83431531009600f802508061e022fdc5fb03491a9e1ff95e080cf19a403341ed8d7607b22d9d4070b651a8e655833715cd0ec656e86b085ab1b5c3ae88a710a61cdc33485e905aa170216fc5e3188d08761d88eaa81931dc431b80c90439080631a820083af322454b884918de0b7c63e417da4ea0d24a728d4080d305f40eb86a300d2406a351c17f03123b220ebc1d720e516ce9f1840b022620fc08a42df85be4c32095ccd90255148e17585b28a2b0a5c28a42a98a460aa226bc56726d5077e26b81de83db1c040f641e183c220f2209c56b08250aa626e82a88d3f0cec0f3457f867215fa31bc6c70c6e1d521fec6b307f91a3e33b866e8ba7174c3084621a7ce08222cfc6d70b3d15f634d869e8837219c16d816e87ef19dc2be43b5a6ca01ea0c3c3f7083505f61da818702fa3b4204ed3e9013a56c4669837c898318840a7428f81a60a3a0b2cb0f160a1434583407380e60ef20b1c16302c9053686788811ff105260a484c1029a3d6233dc07300ea0c2233ad50b02d919be354943f0d4d197e95e85e68ca7001c000440f86d60d8c20740cd819a3c0a31fc7510e9a53e426e45b3916a16ca274c02b005e3e420b7c2e1218d05b6274865f02de05b4724415b8ca618fc0ad816d1e95197e744816b1f11194e81b8f8902aa4482327d531006d18ae31587bf1fce0b7486444c19172054c8124037806e130473881691eb105360a68f4a8c7f3e84826815322410d0608e834089372a1454c8a57137a2b7a038c07121ce42fc12a8ef880db01b424d463d8c6a4afa318c3cb07a24512316c8b102a6055c723462b8f7e0b6c16c8fce8c43040407f806b29e9137635f86c30a010d0616d8a0c84d713741a0826a8c0b29745318a6f0012296a124c3d508fa20ec12446038c06181230ac333067a29ca15ac2b51eba0abc7bb460f969a2c440048b248bf71bd469e451b96422d240048b0c89bf137c0d0424987aa146a067c92b0349025e0678096839b073432982488beb1f0462845d188ea2ff22ddc5bb195e11e468045bb88ea4f621fbc50907ed167e2f4875d2436167a2dbc49318b109ae19d826a8af711e404991672a7a3a722a9c57b0aa513761a084dd17290d0619e833306822a6a2dac9e711b116a6a0882fb1026166a22fc5e908bd16960e486748b4735741778c348afb196c353457b86820d0c53245718d421cca2a9cbc9067a2b32299c22704522952292c5f10f8913de285889a89db289406044e99d4244840b48fa089cf1c74add44dd86660cdc5384493929e32ea242c6d70e2d0b7e25383ad0e0222a44539215105e1ae444a84e905be178496184ec8903156423884a488ff1b84997447bab3e56f222fd6832b3e038216ad5f705aa137221bd59f0d1d10ce88f8fed09c2448a028c0512b6910be97192e10cae0712216c5e90b75003e342800e863b1c1414b888482933e248388149206d05967448165224108ce11986c4854b11ec18e912084671cac737815f1c89071e11982a5038d10ae31986390d4510a605682cd0d961cb2212c2050a79107e24990e6812f10b404b40578fea015c42b441b99de144468143f799ee143467743c987920fda20cc07300d612821fecc7f0a1a31d21fbccbb0a2233321fac3f50a2214245e343f5976a14345de41d9a35207621e6c3f508320f321fac41921210fc61f8904887d30fa482843f1a23e054c7ce43e99f46054c89143d388c24e9423141d787a605f40eb43d3a076061c76743cda13215cc84543c98a1a142466143b5a04a3b940c99074830744f40c1900e8763136475743979e263fd40c090728707223c166436d828e021446b42bd8c0e593419a8d0a82cb05948384167857a059c19f929e857b2f4c5c6833914cd059e56a8331192d058e15e816302ce3a8218ec47b212a057c7d042f3a23a0bcc54b431b86860cec54b42fb81a2504213bc76128c209dc531848115190b3e560833719010b1e9c686cb233d0afe1f183dd071d09de19c833f1711048632b812084d70d0c52e4263894e197a130c2610fa9094e129909522de15d48ba42618afa42442bc908a84a7094c84c857b22e1094e2b785712121093e31986390d4d05767d18ea302ba42620a8d0511d4605447d140878196021a0fec3ed07d21aa20f9c2ef0835049e2bf89510243) (q (ReplayFast.packedGroup 6 0x359c56e841285d32c6c58c85670a1a2f6a14dd485041f04c41b3836306ba0d6c1b58279266a0994424829b041d0ade068859685371c0c14d81e916462c8436b85e90c9219a490e86910a8a21dc2cb885306bd0a6e82d90d902fe062481480ab1de5083e13c820f0536481415b8b21191207a42b390d8856f19243348001079a094c23686c70a8a1a54209887502561d8439e82b70dae2e4a14dc279041e0a6c2b49308841f324c0d0820f16350a6e58a8c7118de083e324829a837b083c0de429b88f65a0a098c35b02621c34424870f0df21afc1b3836306ba0dac1a7829b051a496c54d8cab164a323411281e90ce2042418887b92532227c5ca812b08250a6e1ad81310e1a2124132836706c60d741b5834f05360ba48e1861102ea2f442558c9a82eb05d4055854085d309e46558b2519521b042f4809f04b50a6e098870f06ba11cc089413186c60d741ad8279069e48cc0839335109204c48e18cab164a32a463980a1244904c61ad93350eaa18e43178107069e0dac1ae8363008a0ba4919827909be0a6c3a686c3263604c40688419079a0dfe1bf81a089bf21245928c7309ce4e62255c5e90bc63272230c36306d620f42078097812e56c2225cadd10790ba61ad82e900c50dfe040825885d30d8c1ae835b06d6171c1bf8b251646470c58e85e524661844174854086ff171c132835d06d61b04174c1070ee105e60bc9028808b0d741ad836b0086010402285cf05d2212447386c1127d0ba61b3836306ba0dac1a7837f05d2112c005833b12e5112e2e782e912b60104021805f00c225ac22589732386185c4ab85e50a81112e19c88c085d3173c230844b05d2243400488f2889728cc00489dc85d308a414b870303d219c418887b90f6e4a648c982e9235a0114020844a88c30a5c2e780450082002c19d8a3912261c0c0f4867104520c443dc87b72532464c17491ad089712ac0c68ed286ff010c1b583630082235a1afc50709090c461bc837f069e4b42162c46b058a118212cc25918ee4d6c12bcab904b231dc12b94c11a4d095e1888b4504fa34ac1a18257176e096463b835b044a12f4ab488a91a464b7443c906900b2038465e81c90bc2198c2df95370d7e3acc29942579a56096463b805303421b5c1af8d2704ae112c299435f84b2530463b431184b231dc1af831123924d6c69594c11a4e137c60f431184b24dec63b425984b24ab45a2425984b2068460f85711a4e0d4c55c8281266a349212ccc1f06a60a5c2b88d270b522edc9c991c9000248145a28cf1045219b405085b706221f948f88259157116de005833b1a5516ce0009392859702b416545718b6616dc60f8ab9028230e42a296530ae234622dbc9d10dae1b7c0d0821b1a4516ce69585a90d6a2eda2d4c5a91a4e19dc9248c1f1a320d4c99a8d25183e042455c833128fa100c3f18b452532472424481a08b53552c2d4800b239234ac5a295630b5247241aa8b448b5316a41a98c1e8b53307c0d092ad168a0a5417793351a4a17a49c24571852e4ab499a8b451a4a21c494486f68897112c0d08081183e34640d0835b010249ec93a854505aa3492299c8a9242a06840408cf106b60684040844b24ea34648888d24889706840408c1f034202041ad89d10e1e112c9ad8d2b09bf137c0d086d70a66497425e45338342020426f82ef24ea57dc6924493a3860712216c6690859105e2498417199d124e2998c590ae2124c66645718ae24e4c000954f199515c62998c5917360cd43718aa10cae089cabc8c008a6714cca608cca8a6714cc324835b29b249d46578cc90cd652846668c010ae20bbc9cd8b9a8ae317a437d95bf2b265224595800f83c609e400745338dae1b8c6668053173513ae14a82271af913363b384b38ad24992241c3c922e1105e0058ccd26b616da201c2290e0207a4275417b82f63caa1fbc4030d4506f60de8482876b0d6ca6c42338dae52d2044c4f908c619fc64c407d86360344044855b10264d9c209936726f60d642d993f300f902ae1bc80ef06fd022616880d10636162c2ad881326ce151499a8001255a06949b9801f0816008ca6885a90112235c34f82328113146c1da807b065e022432a8cc119965a7c63040898e8a48fc4538c8918fa079c41793d4803f02ac052801f01122072168c31b01a2202c16883f710264d9c209c71d060d0fde144937b06b2105a168c0d1063600942c592ad08260cbc409858b26ce19dc91993350eb61b2c64c84b1194a02ac20581dfa9a202fc16882cd03be0d9c1fb4413a55a202c40993670cee4cd43ad8c99194a02ac46b836303fa1a3a1bec49f0f250dee370966d04590c6ea508126841b44f483a81851ff1049e99a812683af09345644127aa9e0344093851f26ce46349cf820d00020d8c18d88d6824f156caa780d10e760094ae6851f0a8a4e1c09386ed08260dec1a7835d231a0884000862f00f613342e287290392075c2998297062225443f286e125ba2af48c88cc086f70dec1be83030699104e197803d0961049eaa7938701a2147c39d85450e0e46349cf91c500020d3c03d8127065e00f49b1412789661d14453882f024e21246378c7d08263222093c533052e049a259c6e10dbe34ba258c73b04d50b0625983dd1f2646f425840518526014416044898dfe227a0f2c57106fd05765ba80091749) (ReplayFast.packedGroup 6 0xd741ad836b012a049c3b881610e1e1f0c0978165895e0dac15b851d284a009427e416182c20adc03e80010b3201ec24a87ad026e07820b0c7711856304c46288c2812b01141b3836306d60254093c6831ace0ffc055846708d6035e06b83dd0e4102562b6933506ba0dac3b88095024e0f340b0870f290a1064160416186d60d8c09580c4824f15b4295835d0ee20dac0b0409586ba1dc4032800d06ce0d8c1ad836b069e025409381618f86509406241278ada14aa04ac7710ada4cd413c8253079a1514161809500f6521409382950dc60cd42bf96510935049e0938b82812b11b42a2879906760252093cb79024e1dca097c8c506763c22094c27927261cbc39986d50bc20b0c0948b0718260aec5bd412984c24bf42a28335243a19b4574412795d202845bb4065808a0d8c1ae836b00ca04c4a428c3516220a3433b8221266a314c6268127187e14342b3812906be306a094c43b01420eb43b88f2907823c82093d335189a30d458882b7003e1dc460d83c10e7d007e245801f0be50196006804506ce0d741b58279069e01ec032800b162208a43368707020e306c05093750f7a1da440a887f05d230fc2fa8569089a188c34985e10e5a14dc37682df1899019603d804506ce0d8c1b580650972314c99a82b7189a00040b085e90a421f0c8ad8174824b4814094406586fe01ec006836706c60d741b58279069e019431286450c3a188c3258647024a48140938b11183617d42b480a126ea4d342264127a3861d442af8c04824b01ec1a7836b06ba0d8c1b3800d00ca191c0008125238604bc6228c15161230b43b880a10ee5049603d800106d6314c0938c3480cb01ec13c8065024a4814000812f18a6218461a412fa40a00048e18c45185a049e2868794824b01ec09291c3182a2c2433980a108ea1faa092c07b1622306c2fa82290cda4dd490b869480cb01ec13c81251622314c114866d0be21a4443b887310a61ed40329375186a481460d412580f61ce40928b0f045219b40939205183215a405087e12d6e302a093c07b024a2c3c3368279024e1a4434a924b0bc21c6423a8c0b2ba630643328b64824f2c3c114827910e61ed49fd9375013e04bc60c41258b5601ec2f8812711b6237c0b38b0502ca000437e911f22e6424488285252a8604940d982af0406133a0b3c5f10b564814580856903a9049e2f882790cda1a4443b887310be214c3da82790cda4fec04f806504524dd40938c11025f1a0c1af80d709f1049e33685f10db21c3c90296b7095e2ff499a8ced2c2a308a006c04506ce0d8c1ae835b06d609e41a7800d15fa049c5f8812f17f6002c8e18bf917e604c45fb866d0c8e17c4348887710e6214c3da880d00ca2fbc9028beb0ad2028423a920326e904c695b925a825f049c57e8279025e0a341458a73044a195c098854502ce2fe436b873d115247c49ba8beb240a0d7a0b3ca730436059c5f98b7327060cfcab3416784361c1c1324131824e29cc5f8816706864482097cbf115fa09e45fb866d025e2fe409881678a922fb2098c5ed0bd2018a097c70717ee2fc457e81070ee22fac2b480a108ea454479387c3081610640894127824e2fdc09782e917f104be5fb84b917f64cd415b88490a0e000425485f68253000415b41278cee049c5fd84d324b5049e146828b046e2fe457e8a73044a52145f7867704f20b446c48beb0ce602842b593750f721ef4093885f102a0cfc5b981bd02f221241d688950e3e113c2f08bf308da5a62093cafd17d602843b88f08801b01141b3836306ba0d6c1b5834f0262002c11a800d08e6096c094918d024e1dc4097851f0536044c6448b21152e2e446378109067e0e7a097c1e50b3904a6321918d0ee204bc18882910252292c548950d151504a6188812902ce49243e1867d0e2e235a094c64906320cfc094827715d61edc5df4319a23641c42bb912286232c8454b8b91116e31ba148c70704f20a4212dc23506ba04c40058707008a0d9c1ad836b04f232a41748c970622481464680010e5e1ccc37685e104b63202188c13100160d6c1b5835d008a08d46548b2505d2325c3218771025e543463942e9856e0a6e28f80008523000439787330daa1bb42f082910bc209e46408b1704ae19b490e854504c2041c161429180020a4458c8c8d190619b41744291894e096c64b8b1b171a1cdc028806284b7135c418882d10f21d846bb8b25193e19b4571400d82620d9c38380ad0e5a4e4c11a800b008a0d741ad836b0d4200349ca80011952049c2cc400d82620d9c38380ad0e5a4e4c11a835d08e617841b1835b06d609e41a7829b059a003414883191092096c0008b2110b2322212dc00b240a096c4668b2516362c8458b86e10cd20ba62a4921c84b7217443287610ed2096c5928b1b164235dc58b425b83d2096a14dc7070dcd096e338825b062208940508a8a84cb02b49c984bf0e5a04dc30642378fa203440f287f2846b553c098420f95ba1182098c35b0262018a0bcc70d0cee574c2ef82350c020eec11b857c8263083c146804506ba0dac098948508264d9c15b41318b8e0994098836306ba0d6c0bc8b2308862a620bcc29b0b8e09941b3836306ba0d6c1b582e903d219c482d90c705de11ec11283110f72217c466871521aa4d9c25b8fd501de05e223dca8f14ba04240958fd486bf))))) (q (q (q (ReplayFast.packedGroup 6 0x272400c80170026005402284770c9625ec0c489a92d3e1ab49568b0083cb005400987b129861b24281814683c3078404cc09900ba018429a83a30a59026604c855b00c2017400983f900b6006402f81e52a0a0e943318ab10869079602080430b22031204cc1e500ba016c0dc85910b1a086c0098099003201841d083f2844b0dd48ba421b80860104062805d00b6011c02081b90b22118c11e8996842f19e41ff846a841f011c02190831f86423418b92a083cb010402180c4808b53040f2820f248248cc364954f0cee173c00a801300be0184a608045028e19bc2c7853c841f017402d81b90082010c2058015002653040a341e58082005400981470086102a0f0c0470086077e8b8845122c1072e023804322523fd4271913083671cdc112821681bb047406e418986a625120bcc5cf095a27e2075c4ed060d009e0758027028d05de76e8189030a3af20bac8630589059e056886b0d99059638181e90829058629f853d0c721312054c0a917ce058425c81a082c305940548be70eca2ef43a8832f2be205845d24165926e2e4c0b2833714dd05960548be70abe15745de8ba5034205860b08bd9126e2e4c39c933517be4ab457c82290ce20c5414187e31762208c902917f178d05860548be724a205842af8ba482c329bc49b8b9301522f9c928855d0342170c5c140a9926e2e4c956933515f22e0c5ef822906aa19c414b81e901522ec4050824b04ba2f1c3db886d0f8502a649b8b9302ca4ab457c83550eca05846b3812f0152069409f85450c9248fa0b2c165255a2be20b2c165034a19240d08937172651a41be88a082cb068449b8b930cee49245c18bc70ace4ab457c8141126e2e4c1148353052e06ac8d680a10fc62ec494c81070dee1c345ef416187fe17cc33c86ef2595054e83d8f1d03023ff2041c19703223f9a01ac083006904960638134821b4d2c9f3870f0db5040e8e4837e81f304b4512810d05460b3206ec1ff05ba2832051c42b0f2d00be0b09067005e3f7487a819b033a3be4873944d014639fc7b9816906ca438a05ec70b0e5e0a14449402f825a00bc0dc80bd06ca439ca8a902f018e064c77c40bda1c6545481780b702a63dca05bc0dd0d3900be0178fdd024a02dc8798155205e05d401795151fb902de05b90f10b1a05d205bc02f1fba010c28380d121ea02dca268ef9017a065481740bda9d655b43a940b7805e3f74021850701a202dca8a8274816f059c017c02f02e902c6ae4808929b900be01785b9205d00be01795551ee500be0bb802f21d605942b6858d21ea43c405890f52aaa3dcc877944d298a544473f843b017a02dc20394e90d4d02de1ea84e101b60464015803b08fa569c12488190f12042c178819d21c20da4873402f872255540178ae10b1a1af2017d5551ee604640b290ef01f215b40bc802f289a39fc05e816b21e6163487a810321e100be0b290ef2aaa3dcc08c817901f20f3c017803b0ada02dc23e95a71032205c0fc877f0fe216541ce82ab0396510485141798876544477c844121e905de879816b2a1639fa07cc407081a03e20b2c58f21ea43cc0b280a31ee503e6a758e7e8147066c0c88ef9205e5314a8880a301f105960cd816b02ca3be20bac16120cd059e5128fdc82c305847ee818521e90596a268e7e82c343d40c4817f1df240bc0729319010a06b42948146824b28947b9410389c2175a077c3931d85025633685e9086e5a0a032c1b7036a01da011cfd30a79003600f800b0e0e00340328297008a0d741b581070206008caa7822105d2058433e86b91a29008e081801f0e0e041c077800b00ca00341b3836306ba0dac13c834f012a4cd411086390cce05940b3802311ae352409288711a221f940f48ce082cb1ccc7cd85e10586150c1e6813f16be5a946b54127905e135a092c2292b9e21c204ac01f0e0e4e4c0568095024d040e1b5836301de003419d810281af1c342ef401f803e0dfc0778125008a007c06b835b06ba0d8c006806500e6059424c836b079a03140b3d367284a1f0a0b2d6b706fe0594004860f034e33e20b2cd17034e2dc206bc68301ad03be1ae80ef1ace1dc2092c35d051a0dac20994850cee2894107401f80e601141b3836306ba0d6c1b584b9266a0adc092816126ce17ec146828b003e48cc3b886cb0816235c0b28137059a09aa0b2d2330d960adc25c835b10fa077c1354161a66a01141ad870f240a0582092c36b008a0adc99a835b024a05940004103ac72448a039c073001a01941b3836306ba0dac081854506762bd442a41658e1e05860b287c282070cec081412f8d0613148cc4103aca6040c0b0813f015604ba0b0cd670475040eb2981150226006c03580a502c101ce1b1836b024e28940399653089501ce006806500e6049c2a28103015230e2081c35b096218142a28a25020600340328297069e1b8cb5687cf0912069433b9485012e2b74207412786ce0d8c1ae836b024e359c05580c4824f1dc40624073801a01141b3836306ba0d6c1b581270ee20cec46b8a2502560b3492487c305460a7433e915b2b9201ca06bc1b101ae13e20b0d0712b0604be81b8add11ad04a628d81a4812b1b6c876406580ca0034022836706c60d741b5834f266a0254383954f0442463403d817705d204a400087c30e2e031204ad33500ca0034022836706c6) (ReplayFast.packedGroup 6 0x152c176811e80ab02dc88f80ab1fda05fc7c480db023201541ea83d107b20f2c121911b222e449488c8015031243ec0e1810b0f161e1c3ee877d04ca4b6c2ca851305f109968ee8555084205b20e1c0ab1fda0b740e190cc84c3448c1b4824a81730da488940b7817202dc055817f0b1a5894a26816c84b702acb1240b78156096c05b425d82fe513401b425b8156179c063962484af02ac7f69511298a116c891825104970674889417f81563fb40bf81ff206d09262c791828407064481b417faaaa02e605580b79fda41c40c29122816702e40598e88815702dc83891232c7205fc81b931d015502de05b912304923c240ca820284933e24a2688b30405082e22c91188407545481b41dda1f6080c0ee90ac83ff064489140b38166513478441dda1f607fc10590cd03ba4492121c3cb07a244641c2911684771c24388853083870e1422b842329e617540e184531a4108de77a819b21c908d687e819b1df508b61bf92050f86553c257870f266a528401287170a0a0aa41de41ed849604242b583ad03d9088e056810c8303397471b81811ce107862c780d080e7159c63a40638a9e12e41bf401f83c2007c58d8063044601cc59286b5164208d458c850d000251ec525857b1625088e00f8b1b046a159c58c407380e6007c58d855103c208d48c58b1880e7007c58d855103c21b5c42287610445018e00f8b1b046a2c642b381e115d61bf457e810927462c5a00fc063164208d41168b25163207843898677248201cc00f8b171626142c3f68399163a1784a6f4063845a2c9458b81e1046a2c6428585570bee018a116c22d015a078411a8b190dfa1ad49bb856116422c5c58e84f7162508b61168aeb046a2c640f08b17094e142c11b823b164a0dec589856b0f62328c58a4237962e2bac2a28557164a57c411b8448845b08ec592822d1626156c98f8b16845b08d458c933515fa2124084822d0a8a04bcabd8161162a0f0c56e83ee845b4cd44248aeb15fa0a4c0f082ef046a2c6411d8b2502121bf416a8b2124820d3c17387cf0ec208b2039c677248201cc078423b95d615746e295f1162e08de49a9407162612445254235846a2c9411b84b9163508dea428b21162e0784288856d046a2c9457e92050dfe2c549f08569163a470c3299170846b1c3c0838b150e1e0784a428b210dae4cd4424823509521d7211ac1e1290a2c842f4866b0dae22a4453921510a612bc6764223a73a292a0f0cb23009f553c590804f1632463458a8b1703c22c6c0058783164907860278b19231a2c542b5954f16421c1c3aa84b9266a18e45928849075a078425a916083c32c6458a8849075a15ac3d8853b1626078423880250b1e0f0c8aa404f809e481458a404faa9e2c8421d822316360a6c027960d0f864cd498e8733004a16c2111cb172a9e2c8423a800b164a35dc0a2c4cd1155016e0a2805a83a7129c2d08701081105ee3d380a88147032c0e9407d80d61a249568b2900fa105c9028cad0142028c12c849908ea3c9c3b890ef04fa2a7a051c0a309723312051d2ad165201f420b9205195a01ac39b864929660d3c1ad8c5717fe08a499a8cbf0e4a07a43818b99088a139409f851480fb01ac0bd8cc500fa09642b3864909b600049568b2917fe0d5c0518c572ac62e649c98482814701ac9568b2909b601f412c817b198a088c656868317fe0d6c0519275197e55cc16a8cc284471a2421d80a108ea126410d407d80fa4ab4594806b231a536499a8cc3069e0d6c65f8bff18ae17a4084829728b901f60bd8cc500d6136c00092ad165232b4050856b044601f49f28f3080fb01f42ce4223995a15ac956922b1651086e79393e5021e0ab42d3417b82f612e412c417b89b6002c0358001079205962b391708147543c662406b843632fc9568b290ce23304035948517fe32ec1ab810902f60d6c62b829704960594a2e8cad0756178424580a282f74904660406b9982553c0359485198101ae12c8cc1197614ac1e48bff021217fc8049091022a044ca538add003601ac2c39049014a05ea10dccc10e1a48ca040c08104ad083e2f88222804f18ec31a80cb0d9d004e009802682cf004c0b341e580260ada032c01300c90096009802480fb004c03e40d1802603420f0c0130635072e00983828313004c12141798026180a0a4c0131041022e009808a81df004c2c1409980261aaa03bc01306450186009832a80bf004c45e405d8026222a02dc01310d1011e0098eec808b004c92c404380261f42020c0130f5500660098780802f004c03b401582920a92009c013008e01040d84013808e010c04c84ff008a017402d8061002a06e42508013002e0f344f740178ad6159c4d6401380b601840228015094201740dc80470086026427f820f035e27bc00989ac802b006400b81e080270264023801500260104021915901de138c0848f21014206340cc90410396051c1ac88e08033005c030804500b6079424e80470086026427f8015002601044cd89ab13fe03bc2388f25014206340cc88f920864ad41ac8146802f0184022805b03ca12740238043013213fc02f85cf0972005c20b89ab13fe05e450484710ab21294501939f0e0e166c1b485c8802f12e42b589c9031207944cb85590b9e26dc00c8017002600540228477128a0b54a5089c2831307942b589970972)) (q (ReplayFast.packedGroup 6 0x5214621412183c2311c0ea8c432a9e311436b81210bc20874236821103ba2112090c1e1188e0484105850d0dfa1544119421184160754621954f188a143410881e1188e15442c0421d83aa310c08c86a88423159c10541e1801631140ea8c430416159c33b850d0ada136c0d781310eb60d940f0420b986e082c25c8c4684170754621820b2a9e3112105c6d703aa310c33b87550d921ec460286550eb60d3c1ae835b1612321c5f94203800207920eac689266a3104101939f296653646228c2d182a17a42b581d484074ab4584800d005e09f40e241ff866e00ea0f8d413059907be2ae809083c314ac84641dd8ec207141a1842e8117022c08c863d04fd076610c8016839b0c0417f801681170a7c1ad94bd04fe4dfc04b838b298e1b243208301002e0afc04541bd810a07c427f415f823e057c0b48e4c822358f421c8110831328940a74139aaf60eea01fc139007d05fe34b802502cd0566344841882ab01240174101888210f478640b382b20554724403f86d24e7c01f40998fea215c0b4803a80af0ea4020403f861202649ae805706de00fc90f93e881330dbc01d8a5926ba0dbc1b4950b26aa05fa02bc30519a60dbc1b4803b04d602cc0ec8208807f0dbc024800b0cf60c24669935d0422087c90f81010076026401f805700c20bca01fd1c30492127426a874f007e1afc8f54099acea092404c403f84d601240d682f30c22015c3168249007e09b20bfc26b0aba05b20bdd511010a58848cc4175834a079c452416f914a0e240d2414d80763a0c0b48f7a819f05ec067406f8bd60ab4190806f0e95047e75584d91d4e061410e40818102068208cc00d248104461f9807c821708d47f040f7ab9a0e841f1859281e715642ab807c8177030c05d8e9881cb0d1401d4091880e210c01f81ad012200fc0d687d9007e06b40a5884312690246a0384c080c7089c069876b039900fe01f800b00c500fe01f909501ca024442185b481cb42544218a59007e0244072834702d90396421909514b200fc048816d212a00fc04884b906ca494420395c9074e02fc91e80f30d8614ec02f83ff01ca54442fc40f3880e591ca9583f2807f101c01f909481df18c48a683c722b9039e1a680f681b71ce418e408d86ae100a02dc6dd14290106020805a806b023401a4023abe6008a069c33109d502e62c581e0812f0ddc1bc804986e20dac9aa80d3017204d41b8837306d6036c1b88049012e18541728a5a81bb037419d858481bb29cc1a18bfa812f02e40698135012d029620d814c812f0dc41b9836b014a025c0598049029a097c194950b01b902cea8a811881572eec0048b90812f025c14480a501720dc4069836b037248f405980e701561c4caef91950d02012424b80dc81cf0dc48e1800b2a8502ae1b880ab01ce03da059c0d30172179c04b8287014a0dc41b9836b0e6605d405991c301570fdc05540b3822212fc08f4097814a03cc05c837101a60dcc1b580b32386002c0dc923d26ba179c096817f015a0dfc04b95df02ea062405482b10c55025e005837123860dcc1b596750222042c05481750c0a197434d80970c7e3a2c1fa910d048242ba059c0a506e60dac87f8371007609ac052837106e60dac0de80f90165039e1b88373085203bc16340a586e2034c1b9836b03ba07bc0ff803b02de54549a5801b01ce029419390c720623c041878255003d05be1b5837303ba07bc0ff816f1fc907fe93a91ca83df07741b981ef1fca0b84863826703323c020eec1dd015603cc0f782db03fe542c0b48e5c83ff07740f782db06e60dac4338267041107be3ef93e683bb0b6416d837106d6070ca6781ef27a654547ea41c386a60d5c00f40f381e602e406985cc81e70dac0798f8a8313470c00582d3023d03ce7a1837301e502e60c480b906e23a3c07b418986d60dc49aa417f86e2496c14740b381663fe20bad0ff226a1c5489f411f821602a208cc327054e4d2a085c2b50a5d03de135803a81bb3a2c0b48f8a817306d41b8837306d602e4a0980db859a1b2c3ac40b986d602de3ac875b0d925682059c2dd219d02be30487328107020c7f59035031e443a041c083206606747d540ab86e200ea02ad44d00a9009e22d8251004e115202ac8d900aa052a043c3ed0425015606395f321ee541a01dc03b009202cc838404984b6513401d8e890176438c0558fed22460dac125403b84b601242b680b7223e448c2b9911b00760f141e5820b010d00ee05b911f0092448c2b9911b019615bc890857520e202ac219856d1fda05fc7c48119005600ec02a963707c610846fb80b9010e53a41c0876d087628ec88c4055816e447c02491230ae6446c3af856f224215d483880ab086615b47f680dd0876116422d911909fe01541d983af015e171c1c09117084205d42ec81ff0cb6095c81b4055816e02ac219911f1fda05fc7c480db023200ac01d87f90fee1df441b80f70a32015487d82f50ed903760558fed2a22080a05cc3e303f2077409c8016809302dc055843301563fb402480551e12235c0cc80b880ab097405582611fd9012602a80b7223e02ac7f6817f1f12036c08c802b007643ec06e90cd02160124a808341098e1acc889912101a2448cb128191018e09bc2f59036821743ec05b911f01563fb40bf8f890232077488b96370a2e20dc41c87850efa) (ReplayFast.packedGroup 6 0x17fc56e80d1031102ce6bb8127114d022e1a2808a8137488c9f2859c80ab0154232406d81663d2c0b58e6480a7002c54380530aae29e2029c05314fa026c0318a7b1cea4cd454094c1150601b453c805d294229dc9228a84813729cc04d8a8300162a1c32492ad14f21ab4524409b80160374539805314fa2a1c33b809b02321b5c0788a750caa1d14450849f0f264ab4524405381821c3c02992331505014e060920500a503060058a7b01822a0c54380530ace1a0c1108a850dae15448c587bb0eb9030604d800b14f62a1c0608a750a9a4da445587670ace462a060c0c1048e29da060ca7b0a1a1c4c2b6856517b5014e0058a7708ea2a1c0a2800b150e19240608a5b0aa251a439e8a730dae014c54240c1801612f454340ab801610c2013c02704e1028e95a81011e1e111c893406f820e1c34037409baa9e2a12010cd0319de31a40048c108033008400d86eb003101b6036820280bb041c36494d90d06465c02e812f298a02e4379406381361f0c03187a0813748c428e84af004a1c3c08393350f860ef4a12840109f5024606395111049023e04781832131023e0ce818b1f8d01b6036862f249101b6047806d2c1a1a24ab684af012253ac051898709ba140427f809b01725554a74959d0ba602acaaa89ed12c20304346815481833e648a584c922cd02ae03e826d22e63e942649152814712a4047809100da16348cd951108dd026eabd919b095e261c27f8f930b250246047956d03ca534404880b905f61f62048c06d2ada02449f180c48123024404785990a7215740f294d100da58340628085095e58bc01b809b08ba0edc27a831f02ce039a04dc6890d4e0f4ca9986ae8123023c2cc85390aba0794290851d00da5834a688689095e00dc06280c9010a4ba415680d9020a1a0411d86f502fe039a047c06d2c1a55b4257919723ce150c05c86330122034428e8387011e10fc064840a811f1a2404782990181023e9f9808f015a1c4408d4091895e150c319868923ce465c036960d0b1a261c26e84ff07c202e40248389111a06442fe406d80c61f0a030c06106ca045a031d515284a0792018c0ad0809001e003852a803b035431b83ff2d2d002e00e803109724cd4031840700160dfc2d5935b004a01b4308809b00f501b632e806c80e74ab4037d2050d060ffc6b3802500de012e27c85db036100c600e806326b6012c0399335255a00c400f884910a22e242e582ef0386186a018d35b0016018c048855d004a4cd41bf85ab080e012c00480310e9201b4308809b037d01b699a800b0cee521408c9241194e0914a7783eb0146185c10b806c80630a5c02580090016018c048855d00e64ab499a837f0b564d6c1898131069e184404d80ab006234d430d81288137101c02585f108f245b40d7848f2306426a039c063012215742a2935b0096002c1a586b5276e18bc1bf92490a5604ac03980090b8650b415c8ab680e74ab400f83fd00e631f46448b1f10a231bc2d6884880e71944b0a85f10cda11e403980fc803b018c9ad804b001600741a59377276e124c090862f1fe60dfc924852b0b860ff40b28c84803b12e404d801d0241026e25c801d0972026c956933526b6012c63c8bb91a5a034c5a3409b80164ab499a837f26b6012c00e81210012212400f8b8f113a070c177829319364e1408c85e1194d0076005935b004a4cd403184070cc21bc48e195a9003a008405f809b01fe03041b2923d2482565a031d35b00c657c406740d3866607ca067c0cf0096034c62e8b85238649441978545151217745f482ef00fa16bc3e487cb23e2209c3148417290a48143ef8c6118aa007c0e18bbe81a7033c069832f009601f4004815d24a215145ba8a75052a03d411381710471057602580090241034e8e18b9f066600ea067c34b26ee51ec24981ff18b9018e9ad8063009657c406786b5276e318431785f10972316c924807d1b7e105a067d5f1170a012c2ee8be9266a4ab40e182ef1092186c00f40a9814231ba031d5f100c602a41a5804b00fa00240ff8a74815316ac025800b266a4ab405480cf16ea2bb45d081412d4902a60548a7500f6083c57f40a986a60bbc14a830d154e2a94ab28a4c80c757c432e81190cee1a942f086b50096002c098807d065e00240ae8bb314e9012eaf8806309e2018c025800b03de318a031c0630016034c054833d0342012c0e28c7f18c6077401280f50ec606bc9f78c9d0f1e1e3433086f12b52201c41180bf235609cc6389189191507161a3803a81a7002c0d0804b0d6a4ddc9db8843034a18bc2a2935b18fe318c64e809308f21b941ca83b9100a208c17192491915018e005804b26b62a62025c00b0096034c2a2855d0342018c8e19377065e02a455f829501ea05c4956861281a7002c0488aa880c7012c0058aa900961ce4005854f038a2afc542829700c650b4565870504c5018e39c92490fbe4814333861305062aca025c04b00160cdc048806326ee02a42ae814101a6275c0d04063809602442a28093066e089c00581e101520a542ae81a107360cdc0318d3083c30cdc0f0404b844e002c03e83370416337c02581e10151012e07a804a8417002c9bb9251015215142ae829501ea05c40d041e1869600ea031c0630151077663f854718c507563ac926b0d92081201ac687006904860908c2d03aa))) (q (q (ReplayFast.packedGroup 6 0x163488381331f42048c015859122d245d4293856d1f82457c09c944b004605ec044400580c604cc052858d0b2215b40248017027614c400283ed07ca2134017917522d2441c7d0915f09d2081c04e40a580da06dc2c6859100c604cca2580a502f6022405880c3282203dc07983f3047a033a061c7b101da051c00883fa814b530c0a7406d80c601b204ec1231f8101b62c68133013a08942c680490b2204cc04e806d2af60c2c06180a50081030e35482fd03cd02960db813b07da084c0328219038d027604e8365036e2574a268058813b1634099867502b5005e04e858d036e0da41b7803f05fe073400b851d07ca04cc0529339299e080463340a582b605b400894eb01da1ec204ec0a5013a08c205acb5316ce2cfc0e98b48814b0da4a59409d860600fa04dc7c3266a1c5a04ad4790ea9024e1ad800e811f1ccc3d980af03b1022e047820c80e701cc76681971e2101ce0cf8195207101c699a802c80d3167c424406781a614fa02ece7519162b2c08b8c3306a6093468f400fa55609a4a5994d9001e163403384d0801f536402e9275296602e40688759273e016400795c90786012405f823d03ee01c4362405d81364f94068402d805a03fa02dc699060d014e1ad800e805b01ec07a80fd01920362007c0b500b60bac02992ad29b21c34383870f0d920c2c56e82ad00d201240da92410eb618e429d858d0492003cb42802d02ea05bc0ce888c801f1c1c034804900a61c3c00794d900b60bac05a92ad15ba0ab492080a500e201ec082805d160501a6a6c80b5255a0ab438783b080b702d495686cb29b21c3c56e82ad0d62016c192836f21fe3c040cc8fe480b718ec3ad40598c4201a2029c70706fe003c029805902c9014e029800f0e0e14342848c2680b31c3c383852a80a712340b9834506b61c3c56e805900b64ab4029405ba4821c1c387874319a619eca6c84a10799014e0b9870f15ba01641ad870d00a614a202cc35b0e1a4d741b78e750269014e8e580a4801f003c38786cb06b653645568a7b255a294405083571e2e04f4156832c801f4ab4007870d0e0e1c3c0298c2b0342350c5a7835705020162029c70f00a651e420b4059a9823512029c40706b61c1ca6c939b013a530438687070e1e05740298c33024230bc5828c3104fa10b2029c09300a63a2c1ab811d16a22d542408b3880a7196407f8b531a0206cc6a9400f801e1c34383870f0df21b2ca60805900a62b2c5638ac90dae19242f4805b14a2494c9bd832f14ca130c970405b8bd21924b41809503d248542e088970af2121202cc00f29821c3438786bf0aa24fd41a188a925ba21e4039805b1aa64ab45a88acf0d6e016407084170b4a352a02dc073001e15449fa88a910f215b438792ad00b617a40e880e11685016e956800f00e61544a6093f511561e4445387c7115248541a1835b0e1e1b2c35f8c3116a655c44668d4d0bc2022c0e4805b01ca2f12045c5bf0c6a198c1968417027e4602039c00f0aa21c1ca6093f51152485496e83430e1a1c3c35f8c331aaa069403992ad16a901ce56788cd00b2558420b85e1039253fc6a7400f8e0e1c3c08b835b018601cc06a86dd02aa003ca6080fe801f1c34387810102421c1c08b86f90bd219a432695bf2b265224007811c80e71c3c061870d02020484383811726f60474045845f01fd01465f48051082e4cd49568849003e03240398c54819307a433881ec80a3521463080c900a2318a064d48518c206348fd85450e1e032436b875d115222ac90a876717d2018c62d91c5003e5a0c424962f18aa181c2594051819206fc62d8063082e01f42538050837f1c1c0838c550d1215b423a84992392007c0508f2704360ab43e1405180fa1b8439b829b0e0e4e345c291c9003e4e7c99a834f17d20144424418d8c72492499a884904421d6c1ff800d255a00bc00f827d151a2a2c5479245153104d60fa80a4826704cc0db81fa826704d42c4858d0265062e828900f031a3cc2099c133282614f20c2cfb5033a41420a7c06d27d2053a0c1c2ab056600fc8834177a0a23ed40cd8ed080db01b446c417386b64d5209ec22f2679005e1f6813d002d054e0bb81528017002c0ea40e78016039a06ec00b01b905c600585fa82d7002c1fb4167801609aa0aec00b0aa5055600585a2828b002c212413180160b3a097c00b1a1504ae00587348253002c1024077801601da093c00b2cd504860058c34823b002c5ab411b801631ca08bc00b1ab9043e0058d6e8217002c646410580162c42080c00b1aad03fe0058d5a81fb002c68a40f580162dba078c00b195103660058d7a81ab002c5e440d38016158a067c00b197103260058c648187002c56640c180162a6a059c00b15c9028e00582bc810f1bac1b6402da39a203c0fa81f72d0a472c9af810b02e602fc1858087005a3fc47fb8fd70d1a1aa40f3402d83f2028c0cd8185023a08dc76d8f151e1a3c3c77380c326ba1a34016856d0d15021e0fc80a3072e3fd489690b12252439410a935d023a00b42b685bc810304ec0434067821e0ab4427405d80ce136c00080810a1645c40f2856b00ba2c02040cb0f00cf002c26d87050212000405980810182142c32484db0aae11fc454921500ce402c9f38add0311019e26d800101a202e499a93e700922da4446845100cd030608484db2012) (ReplayFast.packedGroup 6 0x3400f8033000211e423a808900fa033c28484a71aee15243708e13114e036c02340178eee0a5412c8073003a1ba49dd400f808600f2002c1592305000e006804f001e018c001800b036a06dc00295550052547401f87331f36023c02581790f62164ca188539002e0194109860b038e015a00bd43100161d4ca88807507ce0e3c02081c703ea0d6400b402981ce02fc9c683030d961ccc053848707b602bc03240038126018c027800f01ce0aac00593e72b92544405f8049036a06dc0029555000600bc00b836506d200ec166814905921b44151807f00be053405c8523040e02ec04c850f0432011411e802901de008417b804d013e04240b48f3a802f005c1508f1703363fe2027c06304060032007c00f076a0d7403740478ba2300a00dc1890532052a006c04f001a1d543658093001e006c0da836506d2002c0f880e680370034956809d266a015402c804f012a079403893671016204c298809b026e162c0239223023e0584abd80f708d250440a984cb00fa10440c0400d801601ec02a837f0036013c030800d00ce014c1ae86cb00d6016c1e6406b86ca0da4aaa8080801b01541bf801b00a6027436482530a7619041fc8077001a01aa030c05915b9008e0bf80e68037013c92480550a55002e050848d01ce02dc04180a1016e0d94005801b03220654762803b289a055c72e401b8142006c512802306ca0fa2011c01b144a008ca2681508047028c005401b8016008c89e80a106ca00ec0c5800b02ae5134751400b803602840058063207e4144036819f296e3b4407491970121006e050800b06d20d9403080e700c6072ca6a801b02ed0286050800a81070da41b280f88017002c1838083024e0452052c0550b66007c073401586d20c1c1b095c10029012e1f587b12a5d010e4468043033a107c01e4039a4ea539401c402787d6032c013804a814744f40c98f308143028420581e500c64d9a050d44d01d5027e1d584512856077a012c689004900ae344802a803b1a24051400d803a003204ec1190019026e337800c811b1a2420e40898d1216ea03dd241001901de127800c80e71a24097407183fa0032035cd5f0019019e03b800c80b352140064055aa9e0032029d233001901463448618809f19dc006404b8d12128a023c48b001900f6354800c805b0ffc033401f80a6140a006c02d007a069400f807b001a34740238c7d266a34d4956851b011a0ce407d40478126003400f8d1d007a09640d28567005a011c45585510ece462a01ed1c9001a2d2403d918d003e00340258cf50442032401e404b801a347200fc01f00f5011e006802d0aa24fd455e401f80c6009400f802d26e60694918800d18fa1c3c8e28b4906a2018c12c822910e21fa4456936900d659742a284ba807b19f469a401f827e049a006c02d008e152439b801f034a47249cf834f001a0d6c03d918d004a012c0278c8903ce31bc05484a709ae1c1408480c9105a20d442487610f36050c0d48c9b035a09ec398832f007a2e42012d39f06b64634383809b095e1e8499a8505004a0f5a025c02d008e012c8e48b53034e3402025c5490dc2135c115882d0c3e1d84a2f401f90f6016402a870f009600b4023856d0d661c4c370801f020e31ba00fc70f238a007c2b6843b240202840288b6b055a3ca40d7865f1dc5015602a805990f6079a02ac04b00f600b402385490dfe00246448109035e206a025c0470ada1acc389830b076a079c03d92310a56014c1ad802d0dc21cdc8e292751a6644c41ab80b505262bda023c0470126012c02a8047005a003c1a781d7191101569568055005a01ec35d801f00de4cd463780c91091015604980468097018c023c04702062d6a023c02d15a2195c3568c9329420dfa016c02d008e012c0168569240a03f2025c02d240a012c078807b005a018c087870f238a03d40d380fc809700b438791c501ea01ec1ab835b076a0d2442580fc808f018c087402d81fe012c0878567008e014c73a835b24ea1d5c341802c808f012c08780f1008e069403d80ff0a1a0504084870500aa13bc1d5805901ea08a40d5809f014206c407e405987560d4c34280b3044e1e8c0d587e3013e4a640d882d701fa078c1d680d701b101561a9882d23261e8c059404b80960ed48c681708097003c025870d06ba00b2025c755266a1a140164047a73e0d7403d80f101ea01bc07e8047034e043a023c06300e100e6341804a801702ac0058055025a06e4063803900b201cc89b8f2d0326412a01cc055025a06e4063923d26ba21bc512800b01120274023837f07e215cc01c4047813a01541b4923d26ba04b4023886f144a02ac7cd8129022602f4088409d824e0012044c055144a002c1f4405580aa04a436486c30da6018404e8369011101560558054813b002c02c80ab012e033442d400b86ca002a041c0e90289016609381290d861b24369805900c21b2436181c10da2031c78182cd02ce020a044c6d106ca02061668167007501b60c2903e804f109c013401baaaa1a7400d80e3232e5962021c6a90e6605ba015d15b284a123c1e64023831e403a002c00527e1005e313913c800b06dc002804303f21c4c052858d00da018c09985910092005c09d802f220e3e840918023109a02041c687230432435c0e090b90376402c0c182dd03d609f40e74023802e)) (q (ReplayFast.packedGroup 4 0x4c01c4009803e037400481308033005c00f837f0aa20cec0344015803e001c07380ad021a0052009c01f01ce0214063812500263c0c1664015812e17bc1044007803e002c00b837f003206bc84c8567003a54c400d80070042031404581bd004e0054988805c8043005c00c837f035e007400d915b00564b540ac84270069001ea688006803b0004845401b80b6456c56e920502b1001e00b8007006d006600c81630032006c27987d9018a022c06f8b608033006ca26801909a2068c062401980360a94aac895c802f0094052401182560d0c19b811a800311b4006801f002e0004387965d095e039c1658011044614149fe83df004a53e2008c70f07f2003400f80e7015a00641169187079a194ca6880e7015a3594008942502be021a000c00d000211b400b801d003e02941bf8475030e0594010401d99463e7c00e800d00020fe45fa801f232e572404280e70026008c05691d30e0e0efc1bf923d0799007600f870f231212bc0428022802f007c23680170d0613e41ff80e701a600b4056853b1aca1b2400c401781a6003400b825908f201f200bc00d003e00cc014801d095e00c43bb853d0dd204fc00b847908ea033c3249326803b003400f8033000200741bf80730c9247249c981db2cb61dda014c34f2cde00749cf837e803b) (q (ReplayFast.packedGroup 2 0x434028800e80030024003801f01ce020c91e835d003e002ca62800100de023403c4009802e002400f816b0075002601d801f000e00540098011001249d400c4009802e007c1bf8007002a004c008950b2a2a037400480c108ea012400f923d011a006c084810b0e1e05f48fa401b847e3f62009c01f2b92) (ReplayFast.packedGroup 1 0x34001800700020d94a6c8005002e0004003801f266a0d94024836f0ca6039c056923d26ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31096 : (runProg 6 (evenMask 217) (s31096,get4 s31096 0) p31096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h86 h91 h96 h106 h109 h111 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have good : Claims4 f s31096 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,Z7276,(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z4609,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R Z5445 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2698,Z6630,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z207 65),Z3833,Z7468,(R u65 Z207 65)⟩,⟨Z1192,(R (R Z5097 u86 86) u91 91),Z1192,Z1192⟩,⟨Z2055,(R Z5549 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2845 117),Z6833,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4233,(R (R Z7717 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1432 96),(R Z5211 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2238 u111 111),Z5721,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3013 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4386,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1659,(R Z5323 u91 91),Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z5958,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3417,Z7131,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7304 u111 111),(R u65 Z31 65)⟩,⟨Z1018,Z4681,Z1018,Z1018⟩,⟨Z1961,(R (R Z5467 u91 91) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2723 53),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3873,(R (R Z7500 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),(R Z5129 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z5577,Z2081,Z2081⟩,⟨Z2904,(R (R Z6880 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),(R Z4275 u106 106),(R (R Z7765 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1485,Z5231,Z1485,Z1485⟩,⟨Z2275,(R Z5759 u106 106),Z2275,Z2275⟩,⟨Z3086,(R Z7019 u111 111),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z726 15),Z4498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1760 u106 106),Z5358,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6142,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R (R Z7169 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R Z7380 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z4714,Z1093,Z1093⟩,⟨Z1986,(R Z5494 u91 91),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6740,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4132 u86 86) u91 91),Z7578,(R u4 Z352 4)⟩,⟨Z1328,(R (R Z5155 u86 86) u106 106),Z1328,Z1328⟩,⟨Z2143,(R Z5668 u106 106),Z2143,Z2143⟩,⟨(R u121 Z2932 121),Z6913,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4322 u91 91),Z7797,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u14 Z1519 14),Z5265,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5796,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3181 u64 64),(R Z7050 u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4542,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z5384,Z1816,Z1816⟩,⟨Z2609,Z6266,Z2609,Z2609⟩,⟨Z3547,Z7198,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,Z7429,(R u68 Z163 68)⟩,⟨Z1157,(R Z5077 u86 86),Z1157,Z1157⟩,⟨(R Z2024 u111 111),Z5528,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2784 117),Z6769,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4196 u91 91),(R (R Z7642 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1358,(R Z5185 u86 86),Z1358,Z1358⟩,⟨Z2196,Z5696,Z2196,Z2196⟩,⟨(R u57 Z2952 57),Z6942,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4355 u91 91),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u14 Z665 14)⟩,⟨(R u96 Z1633 96),Z5299,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2388,Z5839,Z2388,Z2388⟩,⟨Z3331,Z7089,Z3331,Z3331⟩⟩,⟨⟨(R Z916 u86 86),(R Z4574 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1854 68),Z5410,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z6342,Z2666,Z2666⟩,⟨Z3591,Z7239,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R (R Z7286 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z4616,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,(R Z5450 u91 91),Z1929,Z1929⟩,⟨Z2706,Z6654,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z214 65),Z3840,(R Z7476 u111 111),(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),(R Z5103 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2061,Z5555,Z2061,Z2061⟩,⟨Z2859,(R (R Z6847 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z512 15),Z4241,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u15 Z512 15)⟩,⟨(R Z1444 u91 91),(R Z5216 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2243,Z5735,Z2243,Z2243⟩,⟨(R u121 Z3027 121),(R (R Z7000 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4397,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1694 65),(R Z5330 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2480 u64 64),Z5989,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3425,(R (R Z7136 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3715,(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z4686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,(R (R Z5471 u91 91) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z6715,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,Z3877,(R (R Z7521 u64 64) u128 128),Z330⟩,⟨(R Z1282 u91 91),(R Z5135 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2091 57),Z5582,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2910 u128 128),Z6885,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4290,(R Z7779 u111 111),(R u4 Z566 4)⟩,⟨(R Z1497 u125 125),(R Z5248 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2287,(R Z5771 u106 106),Z2287,Z2287⟩,⟨Z3098,(R Z7028 u111 111),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z730 15),(R Z4516 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1764 u106 106),Z5366,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6162,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7176,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3761,(R (R Z7391 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1101,(R (R Z5058 u86 86) u91 91),Z1101,Z1101⟩,⟨Z1998,(R Z5499 u91 91),Z1998,Z1998⟩,⟨(R u53 Z2755 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4166 u86 86),Z7588,(R u68 Z366 68)⟩,⟨Z1335,(R Z5161 u86 86),Z1335,Z1335⟩,⟨Z2151,Z5675,Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6923,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4330 u91 91) u106 106),(R Z7805 u111 111),(R u14 Z653 14)⟩,⟨Z1533,(R Z5273 u106 106),Z1533,Z1533⟩,⟨Z2360,Z5800,Z2360,Z2360⟩,⟨Z3204,Z7066,Z3204,Z3204⟩⟩,⟨⟨Z864,Z4548,Z864,Z864⟩,⟨(R u4 Z1825 4),Z5388,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z6278,Z2623,Z2623⟩,⟨Z3568,Z7205,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R Z7441 u111 111),(R u68 Z167 68)⟩,⟨Z1163,(R Z5082 u86 86),Z1163,Z1163⟩,⟨(R Z2028 u111 111),Z5533,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2807 53),Z6783,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,Z7661,(R u65 Z428 65)⟩,⟨Z1367,(R Z5193 u91 91),Z1367,Z1367⟩,⟨Z2210,Z5702,Z2210,Z2210⟩,⟨(R u57 Z2956 57),Z6953,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4359 u91 91),(R (R Z7839 u64 64) u128 128),(R u14 Z669 14)⟩,⟨(R u96 Z1638 96),Z5304,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2410 15),Z5844,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3339,Z7097,Z3339,Z3339⟩⟩,⟨⟨Z935,(R Z4581 u106 106),Z935,Z935⟩,⟨(R u68 Z1862 68),(R Z5419 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R (R Z6398 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3596,Z7251,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R (R Z7292 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),Z4653,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,(R Z5455 u91 91),Z1942,Z1942⟩,⟨Z2713,(R (R Z6670 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z228,Z3859,(R (R Z7482 u64 64) u128 128),Z228⟩,⟨Z1235,(R Z5108 u86 86),Z1235,Z1235⟩,⟨Z2070,Z5567,Z2070,Z2070⟩,⟨(R Z2881 u64 64),(R (R Z6862 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4246,Z7739,(R Z543 u91 91)⟩,⟨Z1469,(R Z5220 u91 91),Z1469,Z1469⟩,⟨Z2254,Z5745,Z2254,Z2254⟩,⟨(R u121 Z3039 121),Z7005,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4409,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1712,Z5336,Z1712,Z1712⟩,⟨Z2498,(R (R Z6026 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3456,(R (R Z7151 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z4698,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,(R Z5477 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2738 117),Z6724,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3906,(R Z7536 u111 111),(R u4 Z335 4)⟩,⟨Z1300,(R Z5144 u86 86),Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z5656,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6899,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4301,(R Z7788 u111 111),(R u68 Z581 68)⟩,⟨Z1505,Z5254,Z1505,Z1505⟩,⟨(R Z2292 u106 106),(R Z5776 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3102,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z765 15),Z4530,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1789,Z5370,Z1789,Z1789⟩,⟨Z2582,Z6213,Z2582,Z2582⟩,⟨Z3531,Z7184,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3776,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u4 Z150 4)⟩,⟨Z1135,(R Z5064 u86 86),Z1135,Z1135⟩,⟨Z2003,(R Z5504 u91 91),Z2003,Z2003⟩,⟨(R u53 Z2759 53),Z6753,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4177 u86 86),(R (R Z7617 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1339,(R Z5174 u86 86),Z1339,Z1339⟩,⟨Z2158,Z5687,Z2158,Z2158⟩,⟨(R u121 Z2944 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4344 u91 91),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u14 Z657 14)⟩,⟨Z1564,Z5280,Z1564,Z1564⟩,⟨(R u14 Z2364 14),Z5805,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7072,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z887,(R Z4564 u106 106),Z887,Z887⟩,⟨(R u4 Z1833 4),Z5400,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,(R (R Z6290 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3575,Z7220,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R (R Z7452 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1175,(R Z5086 u86 86),Z1175,Z1175⟩,⟨Z2033,Z5539,Z2033,Z2033⟩,⟨(R u53 Z2819 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,(R Z4214 u106 106),(R (R Z7681 u64 64) u128 128),Z440⟩,⟨Z1403,Z5201,Z1403,Z1403⟩,⟨Z2215,(R Z5710 u106 106),Z2215,Z2215⟩,⟨(R u121 Z2977 121),Z6969,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4363 u91 91),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u14 Z675 14)⟩,⟨(R u96 Z1646 96),Z5310,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2458,Z5850,Z2458,Z2458⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩,⟨⟨Z966,Z4597,Z966,Z966⟩,⟨(R u53 Z1874 53),(R Z5424 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2677,Z6486,Z2677,Z2677⟩,⟨Z3635,Z7259,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,Z7297,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4673,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,(R Z5461 u91 91),Z1949,Z1949⟩,⟨Z2717,(R (R Z6685 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z277 u86 86),Z3863,(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z277 u86 86)⟩,⟨(R u57 Z1250 57),(R Z5112 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2077,Z5572,Z2077,Z2077⟩,⟨Z2891,(R (R Z6873 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z548 4),Z4269,(R (R Z7753 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1473,Z5226,Z1473,Z1473⟩,⟨Z2266,(R Z5754 u106 106),Z2266,Z2266⟩,⟨(R Z3074 u64 64),Z7009,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4473 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,(R Z5353 u106 106),Z1735,Z1735⟩,⟨(R (R Z2504 u111 111) u128 128),Z6106,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3465,(R (R Z7162 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,Z7366,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1081,Z4704,Z1081,Z1081⟩,⟨Z1976,(R Z5489 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z6732,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3958,(R (R Z7563 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1311,(R (R Z5150 u86 86) u106 106),Z1311,Z1311⟩,⟨Z2137,Z5661,Z2137,Z2137⟩,⟨(R u57 Z2927 57),Z6907,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4305,(R (R Z7793 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1509,Z5259,Z1509,Z1509⟩,⟨(R u109 Z2330 109),(R Z5781 u106 106),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7042,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4537,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1808,(R Z5376 u106 106),Z1808,Z1808⟩,⟨Z2602,(R (R Z6230 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3539,Z7191,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3783,Z7412,(R u68 Z159 68)⟩,⟨Z1153,(R Z5071 u86 86),Z1153,Z1153⟩,⟨Z2010,Z5523,Z2010,Z2010⟩,⟨(R u53 Z2763 53),Z6759,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z384,Z4190,(R (R (R Z7631 u64 64) u111 111) u128 128),Z384⟩,⟨Z1346,(R Z5179 u86 86),Z1346,Z1346⟩,⟨Z2162,Z5691,Z2162,Z2162⟩,⟨(R u57 Z2948 57),Z6936,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4350 u91 91),(R Z7824 u111 111),(R u14 Z661 14)⟩,⟨(R u96 Z1581 96),Z5292,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u14 Z2368 14),Z5811,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z7081 u64 64) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4569 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),Z5405,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,Z6326,Z2659,Z2659⟩,⟨Z3583,Z7232,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z175,Z3829,Z7462,Z175⟩,⟨Z1182,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1182,Z1182⟩,⟨Z2044,(R Z5545 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2835 117),Z6812,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4220,Z7688,(R Z487 u78 78)⟩,⟨Z1418,Z5205,Z1418,Z1418⟩,⟨Z2230,(R Z5715 u106 106),Z2230,Z2230⟩,⟨Z2999,(R (R Z6981 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z706 15),Z4378,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u15 Z706 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5318 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2465,Z5863,Z2465,Z2465⟩,⟨Z3373,Z7122,Z3373,Z3373⟩⟩,⟨⟨Z970,Z4604,Z970,Z970⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5428 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2681,(R (R Z6565 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3644,(R (R Z7264 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R (R Z7277 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4612,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5447 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2700,Z6634,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z208 65),Z3835,(R Z7471 u111 111),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R Z5098 u86 86) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2056,Z5552,Z2056,Z2056⟩,⟨(R u127 (R u117 Z2846 117) 127),(R (R Z6838 u64 64) u128 128),(R u127 (R u117 Z2846 117) 127),(R u127 (R u117 Z2846 117) 127)⟩⟩,⟨⟨Z493,Z4234,(R (R Z7722 u64 64) u128 128),Z493⟩,⟨(R u96 Z1433 96),(R (R Z5212 u91 91) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2240 u111 111),Z5722,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3014 57),Z6992,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4393,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1663 1),(R Z5324 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),Z5970,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3420,Z7132,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7305,(R u65 Z32 65)⟩,⟨Z1023,Z4682,Z1023,Z1023⟩,⟨Z1962,(R (R Z5468 u91 91) u106 106),Z1962,Z1962⟩,⟨(R u53 Z2724 53),(R (R Z6709 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z323,Z3874,(R (R Z7511 u64 64) u128 128),Z323⟩,⟨(R u121 Z1271 121),(R Z5131 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z5578,Z2082,Z2082⟩,⟨(R Z2906 u128 128),(R (R (R Z6882 u64 64) u111 111) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4277,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u4 Z560 4)⟩,⟨Z1487,Z5232,Z1487,Z1487⟩,⟨Z2276,(R Z5768 u106 106),Z2276,Z2276⟩,⟨Z3092,(R (R Z7021 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z727 15),Z4501,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1761,Z5359,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6146,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z7385 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,Z4721,Z1098,Z1098⟩,⟨Z1988,(R Z5495 u91 91),Z1988,Z1988⟩,⟨(R (R u117 Z2752 117) u125 125),Z6744,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4134 u86 86),Z7579,(R u4 Z353 4)⟩,⟨Z1329,(R Z5158 u86 86),Z1329,Z1329⟩,⟨Z2145,(R Z5669 u106 106),Z2145,Z2145⟩,⟨(R u121 Z2933 121),(R Z6914 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4325 u91 91),(R Z7800 u111 111),(R u109 Z644 109)⟩,⟨(R u14 Z1520 14),(R Z5268 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z5797,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3182 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4544,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5385,Z1817,Z1817⟩,⟨Z2610,Z6270,Z2610,Z2610⟩,⟨Z3563,(R Z7199 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3791,(R Z7431 u111 111),(R u68 Z164 68)⟩,⟨Z1158,(R (R Z5078 u86 86) u106 106),Z1158,Z1158⟩,⟨(R Z2025 u111 111),Z5529,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2785 117),Z6777,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4197,(R (R Z7651 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1362,(R Z5187 u86 86),Z1362,Z1362⟩,⟨Z2198,Z5698,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z6943 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4356 u91 91),(R (R Z7832 u64 64) u128 128),(R u14 Z666 14)⟩,⟨(R u96 Z1634 96),Z5300,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5840,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3333,Z7090,Z3333,Z3333⟩⟩,⟨⟨Z917,(R Z4577 u106 106),Z917,Z917⟩,⟨(R u68 Z1857 68),Z5412,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,(R (R Z6346 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3593,(R Z7245 u111 111),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R (R Z7289 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4650,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,(R Z5451 u91 91),Z1935,Z1935⟩,⟨Z2707,(R Z6662 u111 111),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R (R Z7478 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R Z5104 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2064,Z5556,Z2064,Z2064⟩,⟨Z2869,(R (R Z6855 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z517,Z4242,(R (R Z7732 u64 64) u128 128),Z517⟩,⟨Z1447,(R Z5217 u91 91),Z1447,Z1447⟩,⟨Z2245,Z5736,Z2245,Z2245⟩,⟨(R u121 Z3028 121),Z7001,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4398,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1698 65),Z5331,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z6006,Z2491,Z2491⟩,⟨Z3428,(R (R Z7144 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,Z7334,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z4693,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R Z5474 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2735 53),Z6716,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3878,Z7522,(R Z332 u79 79)⟩,⟨Z1288,(R (R Z5138 u86 86) u106 106),Z1288,Z1288⟩,⟨(R u57 Z2093 57),Z5584,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2911 u128 128),Z6886,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4291,(R (R Z7781 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R Z1498 u125 125),Z5249,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2289 u106 106),(R Z5772 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3099 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4520,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z5367,Z1765,Z1765⟩,⟨Z2560,(R (R Z6165 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3527,Z7178,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3762,(R Z7392 u111 111),(R u4 Z147 4)⟩,⟨Z1129,(R Z5059 u86 86),Z1129,Z1129⟩,⟨Z2000,(R Z5500 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2756 53),Z6748,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4169 u86 86),Z7589,(R u68 Z367 68)⟩,⟨Z1336,(R Z5162 u86 86),Z1336,Z1336⟩,⟨Z2154,Z5676,Z2154,Z2154⟩,⟨(R u121 Z2938 121),Z6924,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4333 u91 91),(R (R Z7807 u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R u96 Z1539 96),(R Z5274 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u14 Z2361 14),Z5802,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z879,(R Z4553 u106 106),Z879,Z879⟩,⟨(R u4 Z1827 4),Z5397,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,(R Z6282 u111 111),Z2634,Z2634⟩,⟨Z3569,Z7206,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R (R Z7443 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1165,(R Z5083 u86 86),Z1165,Z1165⟩,⟨(R Z2029 u111 111),Z5535,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2809 53),Z6787,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4209,(R (R Z7666 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨Z2212,Z5703,Z2212,Z2212⟩,⟨(R u121 Z2973 121),Z6957,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4360 u91 91),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u14 Z670 14)⟩,⟨(R u96 Z1640 96),Z5305,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2419 15),Z5845,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3341,Z7098,Z3341,Z3341⟩⟩,⟨⟨Z938,(R Z4582 u106 106),Z938,Z938⟩,⟨(R u68 Z1863 68),(R Z5420 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,Z6402,Z2672,Z2672⟩,⟨Z3613,(R Z7254 u111 111),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7293,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4662,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,(R Z5457 u91 91),Z1945,Z1945⟩,⟨Z2714,Z6673,Z2714,Z2714⟩⟩,⟨⟨(R u14 Z248 14),Z3860,(R Z7483 u111 111),(R u14 Z248 14)⟩,⟨(R u57 Z1239 57),(R Z5109 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z5568,Z2071,Z2071⟩,⟨Z2882,(R Z6866 u111 111),Z2882,Z2882⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4248,(R (R Z7740 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1470,Z5223,Z1470,Z1470⟩,⟨Z2256,Z5747,Z2256,Z2256⟩,⟨Z3052,(R Z7006 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z719 15),Z4410,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1726,Z5337,Z1726,Z1726⟩,⟨(R (R Z2501 u111 111) u128 128),Z6030,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3458,(R Z7155 u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,Z7353,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z4700,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z5478 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2740 117),Z6725,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3914 u91 91),Z7550,(R u4 Z339 4)⟩,⟨Z1302,(R Z5145 u86 86),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5657,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4302,Z7789,(R u68 Z583 68)⟩,⟨(R u14 Z1506 14),Z5255,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2293,(R Z5777 u106 106),Z2293,Z2293⟩,⟨(R Z3103 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),Z4533,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1790,Z5371,Z1790,Z1790⟩,⟨Z2585,Z6214,Z2585,Z2585⟩,⟨Z3534,Z7186,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3778,(R (R Z7397 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1137,(R Z5067 u86 86),Z1137,Z1137⟩,⟨Z2004,(R Z5506 u91 91),Z2004,Z2004⟩,⟨(R u53 Z2760 53),Z6754,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4178 u86 86),(R (R Z7622 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1340,(R Z5175 u86 86),Z1340,Z1340⟩,⟨Z2159,Z5688,Z2159,Z2159⟩,⟨(R (R u121 Z2945 121) u125 125),Z6933,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4345 u91 91),(R (R Z7817 u64 64) u128 128),(R u14 Z658 14)⟩,⟨(R u15 Z1565 15),Z5281,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2365,Z5807,Z2365,Z2365⟩,⟨(R Z3209 u125 125),Z7076,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z888,(R Z4565 u106 106),Z888,Z888⟩,⟨(R u4 Z1834 4),Z5401,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2647,Z6306,Z2647,Z2647⟩,⟨Z3577,Z7225,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3826,(R Z7458 u111 111),(R u68 Z172 68)⟩,⟨Z1177,(R (R Z5088 u86 86) u91 91),Z1177,Z1177⟩,⟨Z2035,Z5540,Z2035,Z2035⟩,⟨(R u53 Z2822 53),Z6800,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4216 u106 106),(R (R Z7684 u64 64) u128 128),(R u14 Z453 14)⟩,⟨Z1404,Z5202,Z1404,Z1404⟩,⟨Z2219,(R Z5712 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4364 u91 91),(R (R Z7848 u64 64) u128 128),(R u14 Z676 14)⟩,⟨(R u96 Z1649 96),(R Z5313 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,Z5855,Z2459,Z2459⟩,⟨Z3355,(R (R Z7117 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z967 u91 91),Z4599,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1883 53),(R Z5425 u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2678,(R (R Z6490 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3637,Z7260,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3692,Z7298,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4674,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,(R Z5462 u91 91),Z1950,Z1950⟩,⟨Z2718,(R (R Z6686 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3864,(R (R Z7488 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),(R Z5113 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,Z5573,Z2078,Z2078⟩,⟨Z2892,Z6876,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z551 4),Z4270,(R (R Z7758 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1476,Z5228,Z1476,Z1476⟩,⟨Z2267,(R Z5756 u106 106),Z2267,Z2267⟩,⟨(R Z3075 u64 64),Z7010,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4480,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1736,Z5354,Z1736,Z1736⟩,⟨(R (R Z2505 u111 111) u128 128),Z6110,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3467,(R Z7164 u111 111),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R Z7367 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z4709,Z1087,Z1087⟩,⟨Z1977,(R Z5490 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z6733,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4122 u86 86),(R (R Z7566 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1313,(R (R Z5151 u86 86) u106 106),Z1313,Z1313⟩,⟨Z2138,(R Z5663 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2928 57),Z6908,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4306,(R Z7794 u111 111),(R u68 Z590 68)⟩,⟨(R u14 Z1510 14),Z5261,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z5783 u106 106),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3158,Z7046,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z814 1),Z4538,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z5378 u106 106),Z1813,Z1813⟩,⟨Z2606,Z6234,Z2606,Z2606⟩,⟨Z3540,Z7192,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,(R (R Z7422 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1154,(R (R Z5073 u86 86) u91 91),Z1154,Z1154⟩,⟨Z2013,Z5525,Z2013,Z2013⟩,⟨(R u117 Z2780 117),Z6760,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4193 u91 91),(R (R Z7632 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1347,(R Z5180 u86 86),Z1347,Z1347⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨(R u57 Z2949 57),Z6937,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4352 u91 91),Z7825,(R u14 Z662 14)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5294,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u109 Z2376 109),Z5812,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7085,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4570 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),Z5406,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z6330,Z2660,Z2660⟩,⟨Z3585,Z7236,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3830,(R Z7465 u111 111),(R u1 Z182 1)⟩,⟨Z1185,(R (R Z5093 u86 86) u91 91),Z1185,Z1185⟩,⟨Z2047,(R Z5546 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2836 117),Z6816,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4226,(R (R Z7696 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1419 u32 32),Z5206,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2235,Z5718,Z2235,Z2235⟩,⟨(R u57 Z3001 57),Z6983,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4380,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5320 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2467,Z5864,Z2467,Z2467⟩,⟨Z3375,(R (R Z7127 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z973 4),Z4605,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R Z5429 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2693,(R (R Z6566 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3645,Z7265,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3674,(R Z7280 u111 111),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),Z4613,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5448 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2701,(R Z6642 u111 111),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z212 65),Z3837,Z7472,(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R (R Z5099 u86 86) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,Z5553,Z2058,Z2058⟩,⟨(R u127 (R u117 Z2847 117) 127),Z6844,(R u127 (R u117 Z2847 117) 127),(R u127 (R u117 Z2847 117) 127)⟩⟩,⟨⟨(R u15 Z500 15),Z4237,(R (R Z7726 u64 64) u128 128),(R u15 Z500 15)⟩,⟨(R u96 Z1438 96),(R Z5213 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2241 u111 111),Z5723,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3015 57),(R Z6998 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4394,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),Z5328,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2478 u64 64),Z5974,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3422,Z7133,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R (R Z7306 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z4683,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,(R (R Z5469 u91 91) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2725 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3875,Z7512,(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5133 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5579,Z2083,Z2083⟩,⟨(R Z2907 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4286,(R (R Z7768 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1495 u125 125),Z5233,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2278,(R Z5769 u106 106),Z2278,Z2278⟩,⟨Z3093,(R Z7024 u111 111),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z728 15),Z4506,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),Z5360,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6150,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3496,(R (R Z7172 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,(R (R Z7387 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,Z4722,Z1099,Z1099⟩,⟨Z1990,(R Z5496 u91 91),Z1990,Z1990⟩,⟨Z2753,(R Z6745 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),(R Z4141 u86 86),Z7582,(R u68 Z361 68)⟩,⟨Z1330,(R Z5159 u86 86),Z1330,Z1330⟩,⟨Z2147,(R Z5670 u106 106),Z2147,Z2147⟩,⟨(R u121 Z2934 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4328 u91 91),(R (R Z7802 u64 64) u128 128),(R u109 Z645 109)⟩,⟨(R u96 Z1527 96),(R Z5270 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2348,Z5798,Z2348,Z2348⟩,⟨Z3183,Z7053,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z851 65),Z4545,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5386,Z1818,Z1818⟩,⟨Z2611,Z6273,Z2611,Z2611⟩,⟨Z3564,Z7200,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3792,Z7432,(R u68 Z165 68)⟩,⟨Z1160,(R Z5079 u86 86),Z1160,Z1160⟩,⟨Z2026,Z5530,Z2026,Z2026⟩,⟨(R u117 Z2787 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4198,(R Z7657 u111 111),(R u65 Z424 65)⟩,⟨Z1363,(R Z5188 u86 86),Z1363,Z1363⟩,⟨Z2204,Z5699,Z2204,Z2204⟩,⟨(R u57 Z2954 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4357 u91 91),(R Z7834 u111 111),(R u14 Z667 14)⟩,⟨(R u96 Z1635 96),Z5301,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2406,Z5841,Z2406,Z2406⟩,⟨Z3335,(R (R Z7094 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z926,(R Z4578 u106 106),Z926,Z926⟩,⟨(R u68 Z1859 68),Z5413,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3594,(R (R Z7247 u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R Z7290 u111 111),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4651,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z5452 u91 91),Z1937,Z1937⟩,⟨Z2709,Z6666,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R Z7480 u111 111),(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),(R (R Z5105 u86 86) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2065,Z5557,Z2065,Z2065⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4244,Z7736,(R (R Z540 u79 79) u91 91)⟩,⟨Z1448,(R Z5218 u91 91),Z1448,Z1448⟩,⟨Z2248,Z5740,Z2248,Z2248⟩,⟨(R u127 (R u121 Z3036 121) 127),Z7002,(R u127 (R u121 Z3036 121) 127),(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨(R u15 Z716 15),Z4402,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1700 65),Z5333,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6010,Z2493,Z2493⟩,⟨Z3454,Z7145,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,Z7341,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),Z4694,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1970,(R Z5475 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2736 53),Z6719,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3879,(R (R Z7530 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1291,(R Z5139 u86 86),Z1291,Z1291⟩,⟨(R u57 Z2099 57),(R Z5653 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2917 57),Z6895,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4294,(R Z7784 u111 111),(R u68 Z577 68)⟩,⟨(R Z1499 u125 125),Z5251,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2290 u106 106),(R Z5774 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3100 u128 128),(R Z7031 u111 111),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z758,Z4528,Z758,Z758⟩,⟨Z1782,Z5368,Z1782,Z1782⟩,⟨Z2576,(R (R Z6166 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3528,Z7180,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3763,(R (R Z7394 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1130,(R Z5061 u86 86),Z1130,Z1130⟩,⟨Z2001,(R Z5501 u91 91),Z2001,Z2001⟩,⟨(R u53 Z2757 53),Z6749,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4170 u86 86),(R (R Z7596 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1337,(R Z5163 u86 86),Z1337,Z1337⟩,⟨Z2156,Z5677,Z2156,Z2156⟩,⟨(R u121 Z2942 121),Z6928,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4334 u91 91),(R (R Z7811 u64 64) u128 128),(R u14 Z655 14)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5275 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2362,Z5803,Z2362,Z2362⟩,⟨(R (R Z3206 u125 125) u128 128),Z7070,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z882,(R Z4554 u106 106),Z882,Z882⟩,⟨(R u4 Z1828 4),Z5398,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,Z6286,Z2635,Z2635⟩,⟨Z3570,Z7215,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3808,Z7449,(R u68 Z169 68)⟩,⟨Z1169,(R Z5084 u86 86),Z1169,Z1169⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z6789,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4210,(R (R Z7672 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1396,Z5196,Z1396,Z1396⟩,⟨Z2213,Z5705,Z2213,Z2213⟩,⟨(R u121 Z2974 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4361 u91 91),(R (R Z7842 u64 64) u128 128),(R u14 Z671 14)⟩,⟨(R u96 Z1643 96),Z5307,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,Z5847,Z2454,Z2454⟩,⟨Z3351,Z7100,Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z4583 u106 106),Z940,Z940⟩,⟨(R u68 Z1864 68),(R (R Z5421 u91 91) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,Z6422,Z2673,Z2673⟩,⟨Z3620,(R (R Z7256 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7294,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z4664,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1946,(R Z5458 u91 91),Z1946,Z1946⟩,⟨Z2715,(R Z6678 u111 111),Z2715,Z2715⟩⟩,⟨⟨Z251,Z3861,(R (R Z7485 u64 64) u128 128),Z251⟩,⟨(R u57 Z1242 57),(R Z5110 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5569,Z2073,Z2073⟩,⟨(R Z2883 u64 64),Z6867,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4254 u91 91),Z7743,(R (R Z545 u79 79) u91 91)⟩,⟨Z1471,Z5224,Z1471,Z1471⟩,⟨Z2258,Z5748,Z2258,Z2258⟩,⟨Z3072,Z7007,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z720 15),Z4414,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1729,Z5338,Z1729,Z1729⟩,⟨(R Z2502 u111 111),Z6078,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3460,Z7156,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3724,(R Z7359 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z4701,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z5479 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2741 117),(R Z6728 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3934 u106 106),(R (R Z7556 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1305,(R Z5146 u86 86),Z1305,Z1305⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5658,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2923 57),Z6902,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4303,(R (R Z7790 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1507,Z5256,Z1507,Z1507⟩,⟨(R Z2294 u106 106),(R Z5779 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3104 u128 128),Z7037,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4534,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1799,(R Z5373 u106 106),Z1799,Z1799⟩,⟨Z2598,(R Z6222 u111 111),Z2598,Z2598⟩,⟨Z3536,(R (R Z7187 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,Z7405,(R u4 Z157 4)⟩,⟨Z1146,(R Z5069 u86 86),Z1146,Z1146⟩,⟨Z2007,Z5521,Z2007,Z2007⟩,⟨(R u53 Z2761 53),Z6755,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4182 u86 86),(R (R Z7626 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1343,(R Z5176 u86 86),Z1343,Z1343⟩,⟨Z2160,Z5689,Z2160,Z2160⟩,⟨Z2946,Z6934,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z659 14),(R Z4346 u91 91),(R Z7820 u111 111),(R u14 Z659 14)⟩,⟨(R u15 Z1567 15),Z5282,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u14 Z2366 14),Z5808,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7078,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z899,(R Z4566 u106 106),Z899,Z899⟩,⟨(R u4 Z1836 4),Z5403,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z6310,Z2649,Z2649⟩,⟨Z3579,(R (R Z7226 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3827,(R (R Z7460 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1179,(R (R Z5090 u86 86) u91 91),Z1179,Z1179⟩,⟨Z2038,(R Z5542 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2833 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4217,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u14 Z459 14)⟩,⟨Z1409,Z5203,Z1409,Z1409⟩,⟨Z2223,(R Z5713 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2981 121),Z6973,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4374,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u14 Z677 14)⟩,⟨(R u96 Z1653 96),(R Z5315 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2461,Z5858,Z2461,Z2461⟩,⟨Z3357,Z7118,Z3357,Z3357⟩⟩,⟨⟨(R Z968 u91 91),Z4601,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1887 53),(R Z5426 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2679,(R (R Z6529 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3641,(R Z7262 u111 111),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3696,Z7299,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4677,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R (R Z5464 u91 91) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2721 53),(R (R Z6697 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3866,Z7491,(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1254 57),(R Z5127 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,Z5574,Z2079,Z2079⟩,⟨Z2897,(R (R Z6877 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z554 4),(R Z4273 u106 106),Z7761,(R u4 Z554 4)⟩,⟨Z1479,Z5229,Z1479,Z1479⟩,⟨Z2273,(R Z5757 u106 106),Z2273,Z2273⟩,⟨Z3076,(R Z7013 u111 111),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z724 15),Z4493,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1738,Z5356,Z1738,Z1738⟩,⟨(R Z2506 u128 128),Z6122,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3488,(R (R Z7166 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,Z7368,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4711,Z1088,Z1088⟩,⟨Z1982,(R Z5491 u91 91),Z1982,Z1982⟩,⟨(R u117 Z2747 117),Z6734,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4126 u86 86),Z7576,(R u4 Z347 4)⟩,⟨Z1319,(R (R Z5153 u86 86) u106 106),Z1319,Z1319⟩,⟨Z2140,(R Z5665 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2929 57),Z6909,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4314 u91 91),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z592 68)⟩,⟨(R u14 Z1517 14),Z5263,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z5784 u106 106),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3179 u64 64),Z7047,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4540,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5379 u106 106),Z1814,Z1814⟩,⟨Z2607,Z6250,Z2607,Z2607⟩,⟨Z3542,Z7194,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,Z7426,(R u68 Z161 68)⟩,⟨Z1155,(R Z5074 u86 86),Z1155,Z1155⟩,⟨Z2016,Z5526,Z2016,Z2016⟩,⟨(R u117 Z2781 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4194 u91 91),Z7638,(R u65 Z415 65)⟩,⟨Z1349,(R Z5183 u86 86),Z1349,Z1349⟩,⟨Z2191,Z5694,Z2191,Z2191⟩,⟨(R u57 Z2950 57),Z6938,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4353 u91 91),(R (R Z7826 u64 64) u128 128),(R u14 Z663 14)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5295,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u109 Z2377 109),Z5814,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7086,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z914,(R Z4572 u106 106),Z914,Z914⟩,⟨(R u68 Z1851 68),Z5408,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,Z6334,Z2661,Z2661⟩,⟨Z3586,(R (R Z7237 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3831,Z7466,(R u65 Z202 65)⟩,⟨Z1186,(R (R Z5095 u86 86) u91 91),Z1186,Z1186⟩,⟨Z2052,(R Z5547 u106 106),Z2052,Z2052⟩,⟨(R u127 (R u117 Z2843 117) 127),Z6823,(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩⟩,⟨⟨(R Z490 u106 106),Z4229,(R Z7702 u111 111),(R Z490 u106 106)⟩,⟨(R Z1420 u32 32),(R Z5208 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2236 u111 111),Z5719,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3002 57),(R Z6989 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4382 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5321 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2469,Z5866,Z2469,Z2469⟩,⟨Z3413,Z7128,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z976 4),Z4606,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R Z5443 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2694,Z6581,Z2694,Z2694⟩,⟨Z3647,(R Z7269 u111 111),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R (R Z7282 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z4614,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R Z5449 u91 91),Z1924,Z1924⟩,⟨Z2703,(R (R Z6650 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z213 65),Z3839,(R (R Z7473 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R (R Z5100 u86 86) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2059,Z5554,Z2059,Z2059⟩,⟨(R u117 Z2848 117),(R Z6845 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4238,(R (R Z7729 u64 64) u128 128),(R u15 Z506 15)⟩,⟨(R u96 Z1439 96),(R Z5215 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2242,Z5734,Z2242,Z2242⟩,⟨(R u127 (R u121 Z3026 121) 127),Z6999,(R u127 (R u121 Z3026 121) 127),(R u127 (R u121 Z3026 121) 127)⟩⟩,⟨⟨(R u15 Z713 15),Z4395,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1692 65),Z5329,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),Z5986,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3424,(R Z7134 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R (R Z7319 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4685,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1964,(R (R Z5470 u91 91) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2728 53),Z6713,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3876,Z7513,(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5134 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5581,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2909 u128 128),Z6884,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4289,Z7776,(R u4 Z564 4)⟩,⟨(R Z1496 u125 125),Z5247,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2285,(R Z5770 u106 106),Z2285,Z2285⟩,⟨Z3094,(R (R Z7026 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z729 15),(R Z4513 u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1763 u106 106),Z5361,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6154,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z7173,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3760,Z7390,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z5057 u86 86),Z1100,Z1100⟩,⟨Z1995,(R Z5497 u91 91),Z1995,Z1995⟩,⟨(R u53 Z2754 53),Z6746,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4142 u86 86),(R (R Z7587 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1334,(R Z5160 u86 86),Z1334,Z1334⟩,⟨Z2149,Z5673,Z2149,Z2149⟩,⟨(R u121 Z2936 121),Z6917,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4329 u91 91) u106 106),Z7804,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),(R Z5271 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2359,Z5799,Z2359,Z2359⟩,⟨Z3203,Z7058,Z3203,Z3203⟩⟩,⟨⟨Z859,Z4546,Z859,Z859⟩,⟨(R u4 Z1822 4),Z5387,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6274,Z2613,Z2613⟩,⟨Z3566,(R (R Z7201 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R (R Z7433 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1161,(R Z5081 u86 86),Z1161,Z1161⟩,⟨(R Z2027 u111 111),(R Z5532 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z4200,(R (R Z7659 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1364,(R Z5190 u86 86),Z1364,Z1364⟩,⟨Z2207,Z5700,Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z6950,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4358 u91 91),(R (R Z7836 u64 64) u128 128),(R u14 Z668 14)⟩,⟨(R u96 Z1637 96),Z5303,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2408 15),Z5843,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3337,Z7095,Z3337,Z3337⟩⟩,⟨⟨Z930,(R Z4579 u106 106),Z930,Z930⟩,⟨(R u68 Z1860 68),Z5415,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6394,Z2670,Z2670⟩,⟨Z3595,Z7248,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),Z4652,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,(R (R Z5454 u91 91) u106 106),Z1939,Z1939⟩,⟨Z2710,(R (R Z6669 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z225,Z3858,Z7481,Z225⟩,⟨(R Z1231 u86 86),(R Z5106 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2067,Z5566,Z2067,Z2067⟩,⟨(R Z2880 u64 64),(R Z6860 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4245,(R Z7738 u111 111),(R Z541 u79 79)⟩,⟨Z1450,(R Z5219 u91 91),Z1450,Z1450⟩,⟨Z2249,Z5744,Z2249,Z2249⟩,⟨(R u127 (R u121 Z3037 121) 127),Z7003,(R u127 (R u121 Z3037 121) 127),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨(R u15 Z717 15),Z4406,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1706,Z5334,Z1706,Z1706⟩,⟨Z2495,Z6022,Z2495,Z2495⟩,⟨Z3455,(R Z7149 u111 111),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z4697,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z5476 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2737 117),Z6722,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3881,Z7534,Z334⟩,⟨Z1299,(R Z5142 u86 86),Z1299,Z1299⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5654,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2918 57),(R Z6898 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4298,(R (R Z7786 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨(R Z2291 u106 106),(R Z5775 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3101 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4529,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1787,Z5369,Z1787,Z1787⟩,⟨Z2581,Z6206,Z2581,Z2581⟩,⟨Z3530,Z7181,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3775,(R Z7395 u111 111),(R u4 Z149 4)⟩,⟨Z1134,(R (R Z5063 u86 86) u106 106),Z1134,Z1134⟩,⟨Z2002,(R Z5503 u91 91),Z2002,Z2002⟩,⟨(R u53 Z2758 53),Z6751,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4174 u86 86),(R (R Z7604 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1338,(R Z5172 u86 86),Z1338,Z1338⟩,⟨Z2157,Z5678,Z2157,Z2157⟩,⟨(R u121 Z2943 121),(R Z6929 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4342 u91 91),(R (R Z7814 u64 64) u128 128),(R u14 Z656 14)⟩,⟨Z1553,Z5278,Z1553,Z1553⟩,⟨(R u14 Z2363 14),Z5804,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7071,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z885,(R Z4563 u106 106),Z885,Z885⟩,⟨(R u4 Z1831 4),Z5399,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,(R (R Z6289 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3574,Z7217,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3809,(R Z7450 u111 111),(R u68 Z170 68)⟩,⟨Z1172,(R Z5085 u86 86),Z1172,Z1172⟩,⟨Z2032,Z5538,Z2032,Z2032⟩,⟨(R u53 Z2818 53),(R Z6790 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,(R Z4213 u106 106),(R (R Z7677 u64 64) u128 128),Z436⟩,⟨Z1398,Z5197,Z1398,Z1398⟩,⟨Z2214,(R Z5708 u106 106),Z2214,Z2214⟩,⟨(R u121 Z2976 121),Z6962,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4362 u91 91),(R (R Z7845 u64 64) u128 128),(R u14 Z672 14)⟩,⟨(R u96 Z1644 96),Z5308,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2455,Z5848,Z2455,Z2455⟩,⟨Z3352,Z7108,Z3352,Z3352⟩⟩,⟨⟨(R Z964 u91 91),Z4596,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R Z5422 u91 91),Z1871,Z1871⟩,⟨Z2674,Z6442,Z2674,Z2674⟩,⟨Z3633,Z7258,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7295,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z4668,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,(R Z5460 u91 91),Z1948,Z1948⟩,⟨Z2716,Z6682,Z2716,Z2716⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3862,(R Z7486 u111 111),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z5111 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z5570,Z2076,Z2076⟩,⟨(R Z2885 u64 64),(R (R Z6868 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z546,Z4258,(R (R Z7747 u64 64) u128 128),Z546⟩,⟨Z1472,(R Z5225 u106 106),Z1472,Z1472⟩,⟨Z2264,Z5750,Z2264,Z2264⟩,⟨(R Z3073 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4472,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1734,Z5352,Z1734,Z1734⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3462,(R (R Z7157 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),Z4702,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1975,(R Z5488 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2742 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3935 u106 106),(R (R Z7560 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1310,(R (R Z5148 u86 86) u106 106),Z1310,Z1310⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5659,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2926 57),Z6906,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4304,(R Z7791 u111 111),(R u68 Z587 68)⟩,⟨(R u14 Z1508 14),(R Z5258 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u109 Z2328 109),(R Z5780 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7038,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4536,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1802,(R Z5375 u106 106),Z1802,Z1802⟩,⟨Z2600,(R (R Z6229 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3538,Z7190,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,Z7411,(R u4 Z158 4)⟩,⟨Z1151,(R Z5070 u86 86),Z1151,Z1151⟩,⟨Z2009,(R Z5522 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2762 53),Z6758,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4189,(R (R Z7629 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1344,(R Z5178 u86 86),Z1344,Z1344⟩,⟨Z2161,Z5690,Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z6935,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4348 u91 91),(R (R Z7822 u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R u15 Z1570 15),Z5283,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u14 Z2367 14),Z5809,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7079 u111 111),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z905,(R Z4567 u106 106),Z905,Z905⟩,⟨(R u4 Z1837 4),Z5404,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z6322,Z2658,Z2658⟩,⟨Z3582,Z7229,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3828,Z7461,(R u68 Z174 68)⟩,⟨Z1181,(R (R Z5091 u86 86) u91 91),Z1181,Z1181⟩,⟨Z2039,(R Z5544 u106 106),Z2039,Z2039⟩,⟨(R u127 (R u117 Z2834 117) 127),Z6806,(R u127 (R u117 Z2834 117) 127),(R u127 (R u117 Z2834 117) 127)⟩⟩,⟨⟨Z464,Z4218,(R (R Z7687 u64 64) u128 128),Z464⟩,⟨(R Z1415 u32 32),Z5204,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2224,(R Z5714 u106 106),Z2224,Z2224⟩,⟨(R Z2998 u106 106),Z6980,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z678 14),Z4377,(R (R Z7851 u64 64) u128 128),(R u14 Z678 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5316 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2463,Z5860,Z2463,Z2463⟩,⟨Z3359,Z7119,Z3359,Z3359⟩⟩,⟨⟨(R Z969 u91 91),Z4602,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1900 117),(R Z5427 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2680,(R (R Z6530 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3642,Z7263,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,Z7303,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z4678,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R (R Z5466 u91 91) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2722 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3868,Z7499,Z281⟩,⟨(R u121 Z1268 121),(R (R Z5128 u86 86) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,Z5575,Z2080,Z2080⟩,⟨Z2898,(R Z6878 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),(R Z4274 u106 106),(R (R Z7762 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1481,Z5230,Z1481,Z1481⟩,⟨Z2274,(R Z5758 u106 106),Z2274,Z2274⟩,⟨(R Z3078 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4494,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1744,Z5357,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6126,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R Z7167 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,(R (R Z7369 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z4713,Z1090,Z1090⟩,⟨Z1984,(R Z5492 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z6738,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4130 u86 86) u91 91),(R (R Z7577 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1326,(R (R Z5154 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2141,(R Z5667 u106 106),Z2141,Z2141⟩,⟨(R u121 Z2930 121),Z6910,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z599,(R Z4316 u91 91),(R (R Z7796 u64 64) u128 128),Z599⟩,⟨Z1518,Z5264,Z1518,Z1518⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5786 u106 106),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3180 u64 64),Z7049,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4541,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5383,Z1815,Z1815⟩,⟨Z2608,Z6253,Z2608,Z2608⟩,⟨Z3543,Z7196,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,Z7428,(R u68 Z162 68)⟩,⟨Z1156,(R Z5076 u86 86),Z1156,Z1156⟩,⟨Z2022,Z5527,Z2022,Z2022⟩,⟨(R u117 Z2782 117),Z6764,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4195 u91 91),Z7641,(R u65 Z418 65)⟩,⟨Z1355,(R Z5184 u86 86),Z1355,Z1355⟩,⟨Z2194,Z5695,Z2194,Z2194⟩,⟨(R u57 Z2951 57),Z6940,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4354 u91 91),(R (R Z7829 u64 64) u128 128),(R u14 Z664 14)⟩,⟨(R u127 Z1594 127),Z5296,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u109 Z2382 109),Z5838,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3317,Z7088,Z3317,Z3317⟩⟩,⟨⟨(R Z915 u86 86),(R Z4573 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),Z5409,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,(R Z6338 u111 111),Z2665,Z2665⟩,⟨Z3589,Z7238,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3832,(R (R Z7467 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1189,(R (R Z5096 u86 86) u91 91),Z1189,Z1189⟩,⟨Z2053,(R Z5548 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2844 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4230,(R (R Z7704 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R Z5210 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2237 u111 111),Z5720,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3003 57),Z6990,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4385,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5322 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2472,Z5869,Z2472,Z2472⟩,⟨Z3415,Z7129,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z978 4),Z4608,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5444 u91 91) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2697,(R (R Z6626 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3651,(R Z7275 u111 111),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31096 ok31096)
