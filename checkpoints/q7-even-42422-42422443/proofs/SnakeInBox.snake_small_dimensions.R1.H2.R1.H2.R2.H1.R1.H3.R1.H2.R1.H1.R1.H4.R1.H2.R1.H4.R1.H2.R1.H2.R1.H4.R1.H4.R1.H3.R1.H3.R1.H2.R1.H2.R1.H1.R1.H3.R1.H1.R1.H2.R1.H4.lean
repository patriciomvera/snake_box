import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27049 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17046757502) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 9371765739143089799212) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 9372081016405773746266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919761) (lf 1153035866970128452) (lf 17248919761) (lf 17248919761))) (node (node (lf 7379454317793767374980) (lf 112159246417996) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 8486430114392524308532) (lf 12550840499) (lf 12550840499)) (node (lf 6376054855) (lf 1022439171270885398) (lf 6376054855) (lf 6376054855)) (lf 69826975096895)) (node (node (lf 3422773267) (lf 126452897874022) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 140749837197368) (lf 69825364451415) (lf 69825364451415)) (lf 3260709)) (node (node (lf 14832328845) (lf 119860458373196) (lf 14832328845) (lf 14832328845)) (node (lf 1630279) (lf 8265105228598277226574) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1153030366190682132) (lf 57731273252903) (lf 57731273252903)) (lf 3260777))) (node (node (node (lf 1335431) (lf 94566926450732) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 1008900880974118956) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300615) (lf 1022405085738827788) (lf 114912858300615) (lf 114912858300615)) (lf 2007251)) (node (node (lf 13624369291) (lf 1135020364721520718) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025301) (lf 8265123228703135580212) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1022421579755667488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 810731505810817156) (lf 113261241024556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389091373) (lf 8043744288718243676218) (lf 8389091373) (lf 8389091373)) (node (lf 1144037465621479638) (lf 140752723689542) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3522875)) (node (node (lf 2617548835) (lf 14362001492) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 981902372551442516) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 990893083829141536) (lf 66527500754985) (lf 66527500754985)) (lf 3187075))) (node (node (node (lf 1613957) (lf 1035926879268028468) (lf 1613957) (lf 1613957)) (node (lf 792728653582860428) (lf 8412724198492798189612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 1022413881966198798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147495)) (node (node (lf 9961593089371192508422) (lf 138547391594580) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730988573316399126) (lf 7600896327959819272246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388194831515674) (lf 1022439172210409508) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244301)) (node (node (lf 1677910037) (lf 119858847760436) (lf 1677910037) (lf 1677910037)) (node (lf 516153) (lf 1144016568390189114) (lf 516153) (lf 516153)) (node (lf 123709890896033) (lf 140753059471464) (lf 123709890896033) (lf 123709890896033)) (lf 3457357)) (node (node (lf 125906229436579) (lf 125358956118106) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 1144037459110920276) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 1153030367264423972) (lf 909387) (lf 909387)) (lf 8926167047))) (node (node (node (lf 598057) (lf 100063611633671) (lf 598057) (lf 598057)) (node (lf 104465417158798) (lf 7527109350565335220276) (lf 104465417158798) (lf 104465417158798)) (node (lf 15101206673) (lf 1022425976996937748) (lf 15101206673) (lf 15101206673)) (lf 1040507)) (node (node (lf 9731956877) (lf 119855693889626) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 8043744286519220420662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 1022424879364341808) (lf 139103053766861) (lf 139103053766861)) (lf 3227927)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 8486484170782192386124) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 1153022669206519822) (lf 1859747) (lf 1859747)) (lf 3440987)) (node (node (lf 12282290339) (lf 16912449656) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 8486529212276024311894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501005) (lf 140752253747248) (lf 8389501005) (lf 8389501005)) (lf 14362402902)))) (node (node (node (node (lf 286727) (lf 918828890909671468) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 9297996777246626889772) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 1135032458745413732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638077617) (lf 1153035867104346182) (lf 15638077617) (lf 15638077617))) (node (node (lf 2885787659) (lf 1135019265209892940) (lf 2885787659) (lf 2885787659)) (node (lf 12282388643) (lf 981883680853753908) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1022407285701640218) (lf 122609976631495) (lf 122609976631495)) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 1144040757645852679) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 7896134307331279798330) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195735) (lf 1022424880303865918) (lf 123710025195735) (lf 123710025195735)) (lf 3309863)) (node (node (lf 14832279693) (lf 13691191372) (lf 14832279693) (lf 14832279693)) (node (lf 98530627489893313900199942) (lf 8265123242996786741326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 1153025968278323222) (lf 135805324288167) (lf 135805324288167)) (lf 3285391))) (node (node (node (lf 1597579) (lf 1144008872412823596) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 1135001672419541036) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 1022418279878557708) (lf 114912858267791) (lf 114912858267791)) (lf 2023603)) (node (node (lf 9887652990688889487364) (lf 1144027564110495822) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098979476296319124) (lf 9371927873127721943092) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120967253) (lf 124809335013408) (lf 8120967253) (lf 8120967253)) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 123156845821996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389042221) (lf 9298122885732774887482) (lf 8389042221) (lf 8389042221)) (node (lf 6510338129) (lf 1044959922079203408) (lf 6510338129) (lf 6510338129)) (lf 3522881)) (node (node (lf 11208532131) (lf 15435874388) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 117655797940308) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757367775272) (lf 990906277968871456) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3416479))) (node (node (node (lf 319495) (lf 1135006071070359604) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 9371972904725949218860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 1022431474152505358) (lf 14027448525) (lf 14027448525)) (lf 8523800631)) (node (node (lf 927820697673220230) (lf 981902375571374166) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091735) (lf 9371783759039157452854) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1022418281623388198) (lf 122610379350171) (lf 122610379350171)) (lf 3162383)) (node (node (lf 2214797333) (lf 138550545711156) (lf 2214797333) (lf 2214797333)) (node (lf 4228325409) (lf 9371873843126332932172) (lf 4228325409) (lf 4228325409)) (node (lf 1013431976714698912) (lf 1153018271025725452) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211601)) (node (node (lf 8412490009117514285188) (lf 139652607492186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 1135033558256894036) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 1153030367398641702) (lf 614443) (lf 614443)) (lf 12214902838))) (node (node (node (lf 1384583) (lf 927843786880041018) (lf 1384583) (lf 1384583)) (node (lf 1450157) (lf 8412553066105004310580) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 140752723279892) (lf 6107603027) (lf 6107603027)) (lf 2089211)) (node (node (lf 10805715085) (lf 1026943867054456839) (lf 10805715085) (lf 10805715085)) (node (lf 8120639543) (lf 981884782378696758) (lf 8120639543) (lf 8120639543)) (node (lf 15101305037) (lf 1130525564072607792) (lf 15101305037) (lf 15101305037)) (lf 3162395)) (node (node (lf 1270064574753816586) (lf 12482936890) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 13134568226422340206628) (lf 1153030365788028942) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3244383)) (node (node (lf 8486322021408760414342) (lf 7527082324569524437036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 1135024762164019286) (lf 44535388872717) (lf 44535388872717)) (node (lf 2072813) (lf 1153025970560024632) (lf 2072813) (lf 2072813)) (lf 15033491552)))) (node (node (node (node (lf 548875) (lf 94566926155820) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 918828890037256236) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 1144040757646000230) (lf 52232238784583) (lf 52232238784583)) (node (lf 129757943038128) (lf 1153049061244076102) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 5033385995) (lf 113258758045774) (lf 5033385995) (lf 5033385995)) (node (lf 1482805) (lf 98964100251700) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1022431474957811738) (lf 122609976533143) (lf 122609976533143)) (lf 1153061709118619870)) (node (node (lf 7748434236364146507923) (lf 139646903238776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 927843785873408058) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202833862871) (lf 124809335308356) (lf 140202833862871) (lf 140202833862871)) (lf 3162419)) (node (node (lf 120957017686156) (lf 117661569302606) (lf 120957017686156) (lf 120957017686156)) (node (lf 118211393151171) (lf 9371927887421373104206) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108013067185963174) (lf 1153049058022850582) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 98964972666932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 963864886311043116) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 1022431474018287628) (lf 122609439662223) (lf 122609439662223)) (lf 1859763)) (node (node (lf 9731940491) (lf 123151745449991) (lf 9731940491) (lf 9731940491)) (node (lf 1499191) (lf 9298167918430513791028) (lf 1499191) (lf 1499191)) (node (lf 12691900401952093700120) (lf 1022408385884373028) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3178761)) (node (node (lf 118209782161559) (lf 138550008840236) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 981886981401952314) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457250336) (lf 127558584336488) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227973)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (node (lf 663625) (lf 1026940568519524436) (lf 663625) (lf 663625)) (node (lf 15638241481) (lf 140752253616160) (lf 15638241481) (lf 15638241481)) (lf 3539325))) (node (node (node (lf 1368199) (lf 927841587856785462) (lf 1368199) (lf 1368199)) (node (lf 12819243175) (lf 9372080991117006307372) (lf 12819243175) (lf 12819243175)) (node (lf 123709085573265) (lf 140754333843470) (lf 123709085573265) (lf 123709085573265)) (lf 17114783927)) (node (node (lf 3288473615) (lf 1035945571099918422) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841239) (lf 8043708257722201391158) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 1022431475763118118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773)) (node (node (lf 466969) (lf 113261912113206) (lf 466969) (lf 466969)) (node (lf 3825606689) (lf 1035940071327039564) (lf 3825606689) (lf 3825606689)) (node (lf 1859683) (lf 140752253452300) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 1368103) (lf 138553498501216) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1144052852273938516) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 1153022671488221232) (lf 1941675) (lf 1941675)) (lf 12482723847))) (node (node (node (lf 1384581) (lf 1008908577555300359) (lf 1384581) (lf 1384581)) (node (lf 11879686289) (lf 8043699249423435006004) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1022408384944848918) (lf 14698602707) (lf 14698602707)) (lf 208915598884972)) (node (node (lf 14027071633) (lf 1144037459580928096) (lf 14027071633) (lf 14027071633)) (node (lf 101717107974313) (lf 9371954895824997842998) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 1022421581366280248) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 14698111115) (lf 125356808634426) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 1135019264605880396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 140752253468686) (lf 128108474179749) (lf 128108474179749)) (lf 3514795)) (node (node (lf 3825541159) (lf 8412526040109193527340) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082885) (lf 9298167939321234718810) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 1153035866164822072) (lf 15906676941) (lf 15906676941)) (lf 15436128358)))) (node (node (node (node (lf 1138821) (lf 981879285692973100) (lf 1138821) (lf 1138821)) (node (lf 10994520700901422022666) (lf 8265069181109560524844) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232104501263) (lf 1022395190134030348) (lf 52232104501263) (lf 52232104501263)) (node (lf 13651140118577370775602) (lf 1153049061915164752) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 13624254603) (lf 1008919575289135182) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8265105214304626065460) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 1022408385615937568) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304359002337)) (node (node (lf 83418980840614172431630340) (lf 98967589650476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 483373) (lf 1008908577555513402) (lf 483373) (lf 483373)) (node (lf 140202699612367) (lf 1022431477910601798) (lf 140202699612367) (lf 140202699612367)) (lf 3178809)) (node (node (lf 15100813465) (lf 126457662455886) (lf 15100813465) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 9298194954321929224270) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 990888685782564896) (lf 1908841) (lf 1908841)) (lf 3408249))) (node (node (node (lf 565253) (lf 1008905279020367877) (lf 565253) (lf 565253)) (node (lf 3020201997) (lf 8412697176895033917484) (lf 3020201997) (lf 3020201997)) (node (lf 999912930287337614) (lf 140752723214348) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980549813)) (node (node (lf 13758734477) (lf 126452897726548) (lf 13758734477) (lf 13758734477)) (node (lf 34638307581975) (lf 9371972909123995729972) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1022424878559035428) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 112162266251316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 140200551866551) (lf 1008908579166224442) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345490641) (lf 1044959923018727518) (lf 141302345490641) (lf 141302345490641)) (lf 3260743)) (node (node (lf 88255274414891845003001860) (lf 14362280022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1026943867054456916) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 1153018272636338212) (lf 893027) (lf 893027)) (lf 3441023))) (node (node (node (lf 204817) (lf 1026920779659116598) (lf 204817) (lf 204817)) (node (lf 12819161231) (lf 8043600170231632674868) (lf 12819161231) (lf 12819161231)) (node (lf 15101206733) (lf 1022408384810631188) (lf 15101206733) (lf 15101206733)) (lf 8121147497)) (node (node (lf 5435957261) (lf 1144031962157006934) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 1026920777310175286) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 140752723427366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293461)) (node (node (lf 10805780629) (lf 123157516910646) (lf 10805780629) (lf 10805780629)) (node (lf 97322144410151951708749891) (lf 8486466156383682871372) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 811043) (lf 1153009475066789902) (lf 811043) (lf 811043)) (lf 3277145)) (node (node (lf 88859811120682653817520134) (lf 138553766936676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 9298140915524447191126) (lf 14698537163) (lf 14698537163)) (node (lf 1126029664382959786) (lf 1153030368069730352) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 13825531982))) (node (node (node (lf 1646737) (lf 1144016568860000314) (lf 1646737) (lf 1646737)) (node (lf 3959873587) (lf 9371864822732938641460) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1022424877619511318) (lf 14698569875) (lf 14698569875)) (lf 1153060609606975708)) (node (node (lf 1543675923) (lf 125353252028516) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857240) (lf 9371981917422762115126) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332690001999) (lf 1022431476971077688) (lf 53332690001999) (lf 53332690001999)) (lf 3326241)) (node (node (lf 10805797005) (lf 139650460008506) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 1008919572671791182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 8191147083631627206676) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457381)) (node (node (lf 7046766629) (lf 9371756731943835041836) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 9298185953719744233562) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 1153035866567475262) (lf 15906480301) (lf 15906480301)) (lf 16912523388))))) (node (node (node (node (node (lf 155653) (lf 810742499852582956) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 837764094328520748) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 1144037459111116896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906513073) (lf 140752253911108) (lf 15906513073) (lf 15906513073))) (node (node (lf 1138699) (lf 963882479503720524) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 927840487338524724) (lf 12148170915) (lf 12148170915)) (node (lf 6376054807) (lf 1044959918186889238) (lf 6376054807) (lf 6376054807)) (lf 69826438225983)) (node (node (lf 10134659219) (lf 1135033558256893959) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 8265060181606887161914) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451407) (lf 140752723574840) (lf 69825364451407) (lf 69825364451407)) (lf 3309861)) (node (node (lf 10805747853) (lf 123158993305676) (lf 10805747853) (lf 10805747853)) (node (lf 56630151028807) (lf 963883578008715342) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 140752253517844) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309929))) (node (node (node (lf 1597575) (lf 94567060668460) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1026915279752036396) (lf 1400995) (lf 1400995)) (node (lf 122609573945547) (lf 1022407284762116108) (lf 122609573945547) (lf 122609573945547)) (lf 2007219)) (node (node (lf 7453250302387237781643) (lf 1135020364855738446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 8412697181293080428596) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272597) (lf 1022424878290599968) (lf 6510272597) (lf 6510272597)) (lf 3195139)) (node (node (lf 1237015) (lf 11543412780) (lf 1237015) (lf 1237015)) (node (lf 434221) (lf 8265105217603160948794) (lf 434221) (lf 434221)) (node (lf 1144037465621479630) (lf 140754334302278) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309885)) (node (node (lf 2885984291) (lf 14630469716) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 1008923970718318676) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 8191183119025716002848) (lf 66527500738633) (lf 66527500738633)) (lf 3219847))) (node (node (node (lf 1105927) (lf 1035926879402246196) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 8486511174787770613804) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396644407632502259728) (lf 1022418280012775438) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121147447)) (node (node (lf 1216014781417381894) (lf 138547525812308) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 105015777091763) (lf 8043618185729653817398) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 1044959919126413348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260685)) (node (node (lf 2214797335) (lf 123157382692916) (lf 2214797335) (lf 2214797335)) (node (lf 516145) (lf 9372080998813587701818) (lf 516145) (lf 516145)) (node (lf 141302345474209) (lf 140754334580840) (lf 141302345474209) (lf 141302345474209)) (lf 3490125)) (node (node (lf 99517413531813) (lf 126458467762266) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747652) (lf 1135032458745249876) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909355) (lf 1153035864822644772) (lf 909355) (lf 909355)) (lf 125353386082309))) (node (node (node (lf 79791760605869320014184452) (lf 1135007170716205110) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 104465014505614) (lf 7600896326860307644468) (lf 104465014505614) (lf 104465014505614)) (node (lf 8265082710607389065360) (lf 1022431474555158548) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1007707)) (node (node (lf 10805715087) (lf 119855828107354) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 8412679167994082541622) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1022425978875985968) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 50031738707987) (lf 139650191573046) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 981896877006602316) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1153025967741452302) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 15503515811) (lf 17046683768) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1026938370838528086) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 1153043562209460272) (lf 8389500973) (lf 8389500973)) (lf 14630821978)))) (node (node (node (node (lf 548871) (lf 927836090164428844) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 9371783753541599313964) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 1144039658134372452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248690353) (lf 999920076843630662) (lf 17248690353) (lf 17248690353))) (node (node (lf 1812062219) (lf 1135019265344110668) (lf 1812062219) (lf 1812062219)) (node (lf 12282388627) (lf 1008905279020630068) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 1022418280818081818) (lf 122609976631447) (lf 122609976631447)) (lf 14093884496544365527102)) (node (node (lf 14161207443) (lf 1144040758250029158) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 8043708259921224646714) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 1022431477373730878) (lf 123710025195727) (lf 123710025195727)) (lf 3326247)) (node (node (lf 87971266199692) (lf 138552156323916) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217785703672605851654) (lf 8412697195586731589710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 1153030366324899862) (lf 128108608413863) (lf 128108608413863)) (lf 3482023))) (node (node (node (lf 1335443) (lf 819754097153851444) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 1144008871808499756) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945487) (lf 1022421578413490188) (lf 122609573945487) (lf 122609573945487)) (lf 2056419)) (node (node (lf 9887797105876965343236) (lf 117656804573268) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002839869819446395028) (lf 8412724202890844700724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120868937) (lf 1022439171941974048) (lf 8120868937) (lf 8120868937)) (lf 3514795)) (node (node (lf 10256777044238822162438) (lf 125355869110316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1423205655862738988) (lf 9371909862027747311674) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 6510338081) (lf 140752723771472) (lf 6510338081) (lf 6510338081)) (lf 3547567)) (node (node (lf 11476967587) (lf 983124) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 1135024762163740756) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757233557544) (lf 8191291205416773091360) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3441021))) (node (node (node (lf 581639) (lf 1135006071204577332) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 9298194935630231552044) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573321) (lf 124809334865934) (lf 123709085573321) (lf 123709085573321)) (lf 7986798679)) (node (node (lf 1187857) (lf 1008923973335646294) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 8265060179407863906358) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733373595) (lf 1022421580158320678) (lf 121510733373595) (lf 121510733373595)) (lf 3211535)) (node (node (lf 3825410069) (lf 139650057355316) (lf 3825410069) (lf 3825410069)) (node (lf 466993) (lf 963882476215369804) (lf 466993) (lf 466993)) (node (lf 1153045214564941984) (lf 1153022669072302092) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 125359358771296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 1144040757645852756) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 1153035864956862502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 12214919222))) (node (node (node (lf 1646727) (lf 102263507550266) (lf 1646727) (lf 1646727)) (node (lf 1450153) (lf 9297996781644673400884) (lf 1450153) (lf 1450153)) (node (lf 6107619411) (lf 1022401787874983958) (lf 6107619411) (lf 6107619411)) (lf 2056411)) (node (node (lf 11879456909) (lf 1135030260326170720) (lf 11879456909) (lf 11879456909)) (node (lf 8120639541) (lf 8412724203990356328502) (lf 8120639541) (lf 8120639541)) (node (lf 16980386013) (lf 1044959919931719728) (lf 16980386013) (lf 16980386013)) (lf 3195163)) (node (node (lf 12550627475) (lf 117660227125306) (lf 12550627475) (lf 12550627475)) (node (lf 55530505150531) (lf 9298167931624653324364) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134568224772871192612) (lf 990906276760911886) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3277151)) (node (node (lf 1384489) (lf 7600869300864496861228) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 1144031961552978006) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941709) (lf 1153029269094957112) (lf 1941709) (lf 1941709)) (lf 15301910628)))) (node (node (node (node (lf 286739) (lf 94567060373548) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 9371864818334892130348) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 9372081023002843512934) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753327751344) (lf 999920077514719312) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 9597722763) (lf 963883579015348302) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 1135006070466052148) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068439) (lf 124809334964250) (lf 135804653068439) (lf 135804653068439)) (lf 1153061709118619838)) (node (node (lf 1220629) (lf 139647037456504) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 9371873833230728282170) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862863) (lf 1022439174357893188) (lf 140202833862863) (lf 140202833862863)) (lf 3359031)) (node (node (lf 1318945) (lf 119860592590926) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 9298167932724164952142) (lf 127007486173379) (lf 127007486173379)) (node (lf 1044962122311188646) (lf 1153018271965249562) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473779))) (node (node (node (lf 106501) (lf 98961684070407) (lf 106501) (lf 106501)) (node (lf 3288703013) (lf 9298122878036193493036) (lf 3288703013) (lf 3288703013)) (node (lf 999913480378728646) (lf 124809334849548) (lf 999913480378728646) (lf 999913480378728646)) (lf 1728691)) (node (node (lf 11610988683) (lf 125351037140997) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796967) (lf 9371954894725486215220) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449786056728) (lf 1022413883442593828) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3211529)) (node (node (lf 118209782145171) (lf 139649520484396) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 9371927876426256826426) (lf 8523341879) (lf 8523341879)) (node (lf 123710025212113) (lf 17181671523) (lf 123710025212113) (lf 123710025212113)) (lf 3260741)) (node (node (lf 55528894341157) (lf 123159664394326) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 1035947767908483156) (lf 7047094345) (lf 7047094345)) (node (lf 15638241449) (lf 1153043561135718432) (lf 15638241449) (lf 15638241449)) (lf 3359103))) (node (node (node (lf 1630343) (lf 100064484294710) (lf 1630343) (lf 1630343)) (node (lf 11879637135) (lf 7527091336166825705524) (lf 11879637135) (lf 11879637135)) (node (lf 14027448465) (lf 1022399588717477908) (lf 14027448465) (lf 14027448465)) (lf 16577781975)) (node (node (lf 5435957263) (lf 117656804851798) (lf 5435957263) (lf 5435957263)) (node (lf 100617327796375) (lf 8412643139197063512118) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 124809335062566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157)) (node (node (lf 10268893333) (lf 12214501430) (lf 10268893333) (lf 10268893333)) (node (lf 1441185969377509408) (lf 112158239785036) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 827491) (lf 1153002877996924942) (lf 827491) (lf 827491)) (lf 3178841)) (node (node (lf 56628540137507) (lf 139653010145376) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 8265123247394833252438) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 990896383437815856) (lf 1859787) (lf 1859787)) (lf 12483354682))) (node (node (node (lf 1646725) (lf 1008908580172857402) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 8265060178308352278580) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1022413882503069718) (lf 14430134467) (lf 14430134467)) (lf 141304224719069)) (node (node (lf 14027202705) (lf 1144037459715145824) (lf 14027202705) (lf 14027202705)) (node (lf 101717107974297) (lf 1026920778652483638) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690034775) (lf 1022424879901212728) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 14698373275) (lf 126456320278586) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 1144026463994839116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705543946405) (lf 1153043559927758862) (lf 134705543946405) (lf 134705543946405)) (lf 3375461)) (node (node (lf 7046766631) (lf 8486313016404165951532) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301387) (lf 9371954915616207143002) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 140752253812792) (lf 15906676909) (lf 15906676909)) (lf 1089656)))) (node (node (node (node (lf 1204357) (lf 1026915281966759980) (lf 1204357) (lf 1204357)) (node (lf 1417387) (lf 9298086849239174463532) (lf 1417387) (lf 1417387)) (node (lf 100949364644900102929465414) (lf 1022398488668962828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023669) (lf 140752388325470) (lf 2023669) (lf 2023669))) (node (node (lf 10403045515) (lf 1035941173053407310) (lf 10403045515) (lf 10403045515)) (node (lf 3557072917) (lf 8412679166894570913844) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568553951382) (lf 1022413883174158368) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249067233)) (node (node (lf 10182981059645284720644) (lf 100067101294636) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1024059) (lf 1026922976333430842) (lf 1024059) (lf 1024059)) (node (lf 140202699579599) (lf 124809335324742) (lf 140202699579599) (lf 140202699579599)) (lf 3277113)) (node (node (lf 15100813457) (lf 13825409102) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 9371981930616901648462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 8191147090228696973344) (lf 66527500755045) (lf 66527500755045)) (lf 3424633))) (node (node (node (lf 1155205) (lf 1008905279020367879) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1022398488803180558) (lf 1712209) (lf 1712209)) (lf 16443547829)) (node (node (lf 7527046280383705464964) (lf 8926462036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 9371981916323250487348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002698) (lf 1022425978070679588) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326217)) (node (node (lf 963870386017198214) (lf 113261777895476) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325179) (lf 9298167921729048674362) (lf 17114325179) (lf 17114325179)) (node (lf 123710025113761) (lf 140752387334238) (lf 123710025113761) (lf 123710025113761)) (lf 3293511)) (node (node (lf 99517145063587) (lf 138552827412566) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012103) (lf 1035951066443415636) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 7231952429390097743908) (lf 893003) (lf 893003)) (lf 3473791))) (node (node (node (lf 335889) (lf 1035927978913873974) (lf 335889) (lf 335889)) (node (lf 104465417191590) (lf 8264961099116549947444) (lf 104465417191590) (lf 104465417191590)) (node (lf 123709085556881) (lf 1022413882368851988) (lf 123709085556881) (lf 123709085556881)) (lf 8121032761)) (node (node (lf 3288604689) (lf 1008926172224684122) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 1035927976699134006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977997) (lf 140754334040102) (lf 123709890977997) (lf 123709890977997)) (lf 3326229)) (node (node (lf 12416393365) (lf 125356540198966) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 963882478497087564) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 1153011674090078222) (lf 1876195) (lf 1876195)) (lf 3342681)) (node (node (lf 10847144912192706764806) (lf 139653278580836) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13893197963) (lf 9371927891819419615318) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 8191291214212866113584) (lf 8389501029) (lf 8389501029)) (lf 1089620))) (node (node (node (lf 1384601) (lf 1144016568389681159) (lf 1384601) (lf 1384601)) (node (lf 3959840803) (lf 8043708256622689763380) (lf 3959840803) (lf 3959840803)) (node (lf 5704818709) (lf 1022425977131155478) (lf 5704818709) (lf 5704818709)) (lf 1153060609606910172)) (node (node (lf 1812111379) (lf 125352379449351) (lf 1812111379) (lf 1812111379)) (node (lf 833265998702641304) (lf 1135007169977974838) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825498701911) (lf 120958627897400) (lf 69825498701911) (lf 69825498701911)) (lf 3178789)) (node (node (lf 14832378011) (lf 113263388508236) (lf 14832378011) (lf 14832378011)) (node (lf 1026930679425286276) (lf 113257751412814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 1153018271562596372) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506533)) (node (node (lf 3825606697) (lf 7527091331768779194412) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 9371972930014716657754) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1044956072580546622) (lf 8523735143) (lf 8523735143)) (lf 16912449543))))) (node (node (node (node (node (lf 286725) (lf 819749699107340332) (lf 286725) (lf 286725)) (node (lf 12416524455) (lf 8264979109117012951084) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 9372081019704308629600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248886993) (lf 1153043563551637572) (lf 17248886993) (lf 17248886993))) (node (node (lf 1006739467) (lf 1035940073541779532) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 9298086853637220974644) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 140752723296278) (lf 5839052823) (lf 5839052823)) (lf 14093884496544902529118)) (node (node (lf 10403094675) (lf 1135033558995271782) (lf 10403094675) (lf 10403094675)) (node (lf 3959840795) (lf 9298077849736501100602) (lf 3959840795) (lf 3959840795)) (node (lf 69825364418639) (lf 140749837393976) (lf 69825364418639) (lf 69825364418639)) (lf 3162407)) (node (node (lf 14832378005) (lf 125358016593996) (lf 14832378005) (lf 14832378005)) (node (lf 56630151012419) (lf 9298122896727891165262) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798886) (lf 1153012774138593302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851))) (node (node (node (lf 1204363) (lf 1135001673023848492) (lf 1204363) (lf 1204363)) (node (lf 1532075) (lf 1035922479140995116) (lf 1532075) (lf 1532075)) (node (lf 114912858300559) (lf 1022408384273760268) (lf 114912858300559) (lf 114912858300559)) (lf 2023651)) (node (node (lf 1155085) (lf 1144027563976278094) (lf 1155085) (lf 1155085)) (node (lf 828761849185206420) (lf 8486484157588052852788) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120885333) (lf 1022425977802244128) (lf 8120885333) (lf 8120885333)) (lf 3260675)) (node (node (lf 10256632912558071889926) (lf 117659287601196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1024053) (lf 8412679170193105797178) (lf 1024053) (lf 1024053)) (node (lf 1144036915530088654) (lf 124809335406672) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3350935)) (node (node (lf 3422855203) (lf 15033172052) (lf 3422855203) (lf 3422855203)) (node (lf 5436416071) (lf 1026938369496236116) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 1153022670414479392) (lf 66527500738601) (lf 66527500738601)) (lf 3375485))) (node (node (node (lf 122887) (lf 98964972961844) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 9298167914032467279916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 1022424877082640398) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8523800679)) (node (node (lf 13892722831) (lf 139646903238740) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 8264979114614571089974) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 140752723410980) (lf 122610379350227) (lf 122610379350227)) (lf 3293453)) (node (node (lf 3825410071) (lf 126455917625396) (lf 3825410071) (lf 3825410071)) (node (lf 516129) (lf 927853681478058060) (lf 516129) (lf 516129)) (node (lf 141302345375905) (lf 1152999579327774732) (lf 141302345375905) (lf 141302345375905)) (lf 3457359)) (node (node (lf 125906229502117) (lf 14630715482) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1144039658134208596) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 1153049058962374692) (lf 811083) (lf 811083)) (lf 11543830572))) (node (node (node (lf 1187975) (lf 1144014369836744758) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 837768492375031860) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 124809334915092) (lf 1728595) (lf 1728595)) (lf 1007675)) (node (node (lf 11879456911) (lf 1135026961925505114) (lf 11879456911) (lf 11879456911)) (node (lf 3825655861) (lf 963870383869182006) (lf 3825655861) (lf 3825655861)) (node (lf 16980353243) (lf 1022431476434206768) (lf 16980353243) (lf 16980353243)) (lf 3293463)) (node (node (lf 50031738707979) (lf 112162668904506) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161633475) (lf 9371927886321861476428) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1153029266276384782) (lf 57731139018789) (lf 57731139018789)) (lf 3490139)) (node (node (lf 127005875298467) (lf 139654889193596) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 9298185951520720978006) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1153049059767681072) (lf 7315497005) (lf 7315497005)) (lf 14630838362)))) (node (node (node (node (lf 155659) (lf 927836090298646572) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 918828887621337132) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 9372081021903331885156) (lf 1695823) (lf 1695823)) (node (lf 140753327947984) (lf 140752253927494) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 2885804043) (lf 1144026464464650316) (lf 2885804043) (lf 2885804043)) (node (lf 12550824099) (lf 1026919677798547508) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1022424877887946778) (lf 118211661586583) (lf 118211661586583)) (lf 115457101795695841518534718)) (node (node (lf 12013756563) (lf 138547391594616) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 8265069188806141919290) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202833862875) (lf 1022425980218163268) (lf 140202833862875) (lf 140202833862875)) (lf 3244331)) (node (node (lf 120957017735316) (lf 139651667968076) (lf 120957017735316) (lf 120957017735316)) (node (lf 98531217821732469624815622) (lf 981897976518230094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 1153035863883120662) (lf 135805189808295) (lf 135805189808295)) (lf 3359091))) (node (node (node (lf 1597587) (lf 819754097288069172) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 8043744281021662281772) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 1022424876948422668) (lf 113813078204559) (lf 113813078204559)) (lf 2056403)) (node (node (lf 9887797121270128132100) (lf 119855827861588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098977826827436180) (lf 8486511179185817124916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120868889) (lf 1044959918857977888) (lf 8120868889) (lf 8120868889)) (lf 3547567)) (node (node (lf 100615582834835) (lf 126455380754476) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 8265123232001670463546) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 124809469722718) (lf 53332689952801) (lf 53332689952801)) (lf 3391811)) (node (node (lf 12013854883) (lf 16912449620) (lf 12013854883) (lf 12013854883)) (node (lf 598085) (lf 1144031961552699476) (lf 598085) (lf 598085)) (node (lf 15638257893) (lf 1153035864554209312) (lf 15638257893) (lf 15638257893)) (lf 3473789))) (node (node (node (lf 1171591) (lf 1144013270325116980) (lf 1171591) (lf 1171591)) (node (lf 12819243179) (lf 9371981911925203976236) (lf 12819243179) (lf 12819243179)) (node (lf 14027448521) (lf 1044959917650018318) (lf 14027448521) (lf 14027448521)) (lf 17114783975)) (node (node (lf 1140973581) (lf 1026938369496236039) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 918834387595395126) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1022424878693253158) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 204821) (lf 102266795671606) (lf 204821) (lf 204821)) (node (lf 466977) (lf 1008918473160163404) (lf 466977) (lf 466977)) (node (lf 1153045214564843680) (lf 1153030365653811212) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260753)) (node (node (lf 8412526040113556504708) (lf 126458870415456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107521091) (lf 138546787582036) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 140752253665318) (lf 1941731) (lf 1941731)) (lf 12482723845))) (node (node (node (lf 1187973) (lf 981886982274367546) (lf 1187973) (lf 1187973)) (node (lf 1450129) (lf 9371783757939645825076) (lf 1450129) (lf 1450129)) (node (lf 6107586627) (lf 1022405086409916438) (lf 6107586627) (lf 6107586627)) (lf 2056379)) (node (node (lf 14026940557) (lf 1135030259721961479) (lf 14026940557) (lf 14026940557)) (node (lf 8120639529) (lf 8486511180285328752694) (lf 8120639529) (lf 8120639529)) (node (lf 16980353229) (lf 140752723509296) (lf 16980353229) (lf 16980353229)) (lf 3244315)) (node (node (lf 14698111123) (lf 119859250413626) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 9371972922318135263308) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644037) (lf 1153035863346249742) (lf 134705812644037) (lf 134705812644037)) (lf 3318163)) (node (node (lf 2751782949) (lf 810742496564248620) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 9372081014206750490710) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941677) (lf 1153030368606601272) (lf 1941677) (lf 1941677)) (lf 15301927012)))) (node (node (node (node (lf 548883) (lf 963864887183458348) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 927836086876094508) (lf 1400875) (lf 1400875)) (node (lf 61029271347279) (lf 1144052852273938552) (lf 61029271347279) (lf 61029271347279)) (node (lf 140753059315888) (lf 140752254009424) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 10403029131) (lf 981897977524863054) (lf 10403029131) (lf 10403029131)) (node (lf 3825639461) (lf 1144013269855010868) (lf 3825639461) (lf 3825639461)) (node (lf 135804116066455) (lf 1044959918455324698) (lf 135804116066455) (lf 135804116066455)) (lf 1148555360443547838)) (node (node (lf 10182836929063844724740) (lf 1144052852743716988) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227823600260169882) (lf 963872580610719802) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245099727) (lf 1044959921273897028) (lf 122610245099727) (lf 122610245099727)) (lf 3408183)) (node (node (lf 6509830161) (lf 123159127523406) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 9371954909019137376334) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 1153011675298037792) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3252619))) (node (node (node (lf 172037) (lf 98965106884660) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 9371909854331165917228) (lf 26941055082509) (lf 26941055082509)) (node (lf 936862535504150670) (lf 1022439170599796748) (lf 936862535504150670) (lf 936862535504150670)) (lf 9224480056518695862450)) (node (node (lf 13758472331) (lf 125351037140999) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 8486529193584326639668) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449651839000) (lf 1022418281489170468) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3227913)) (node (node (lf 819738705199775878) (lf 100067638165556) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823216705591) (lf 8412724206189379584058) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490653) (lf 17181728988) (lf 141302345490653) (lf 141302345490653)) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 125358687682646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 860233) (lf 119854821228628) (lf 860233) (lf 860233)) (node (lf 1049465172316979368) (lf 1153049058693939232) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3383707))) (node (node (node (lf 204807) (lf 100064618512438) (lf 204807) (lf 204807)) (node (lf 12819243151) (lf 7600878312461798129716) (lf 12819243151) (lf 12819243151)) (node (lf 123709085556937) (lf 1022405086275698708) (lf 123709085556937) (lf 123709085556937)) (lf 16577781943)) (node (node (lf 2214731789) (lf 1135024762902249558) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 927841586850152502) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 1022439172344627238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227925)) (node (node (lf 10805780631) (lf 117659958689846) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 1144026463994544204) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1153003977508569102) (lf 843875) (lf 843875)) (lf 3211609)) (node (node (lf 10846928731713944436742) (lf 126459138850916) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13758980235) (lf 8412697199984778100822) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1153025970023153712) (lf 1859755) (lf 1859755)) (lf 13691314252))) (node (node (node (lf 1253521) (lf 1026922978548154426) (lf 1253521) (lf 1253521)) (node (lf 3691421747) (lf 8412634130898297126964) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1022418280549646358) (lf 14430134419) (lf 14430134419)) (lf 9445872513900345131228)) (node (node (lf 7674638256168252850316) (lf 1035953267547095140) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 833265998702641304) (lf 9371972910223507357750) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690034767) (lf 1022425979412856888) (lf 53332690034767) (lf 53332690034767)) (lf 3244321)) (node (node (lf 981886983751221386) (lf 12483231802) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311491) (lf 9372081008709192351820) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 1153049057485979662) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391845)) (node (node (lf 3288670245) (lf 810742498980167724) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 8486529214475047567450) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 1153029269497610302) (lf 16980484301) (lf 16980484301)) (lf 1106040)))) (node (node (node (node (lf 1138823) (lf 1035922481221517356) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 963864884029325356) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465358) (lf 1022399588180606988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056437)) (node (node (lf 13624270987) (lf 113257751363591) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 963869284357554228) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 828750299010629664) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249050849)) (node (node (lf 12147925139) (lf 102266124582956) (lf 12147925139) (lf 12147925139)) (node (lf 3959857197) (lf 102262635135034) (lf 3959857197) (lf 3959857197)) (node (lf 9371954918371161194702) (lf 1022439174492110918) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391803)) (node (node (lf 123156108083344) (lf 138552290541646) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 1135020364117508174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 1153018272367902752) (lf 57731273498697) (lf 57731273498697)) (lf 3449251))) (node (node (node (lf 1220741) (lf 1008905281637974068) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 981879284820557868) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1022405085873045518) (lf 53331750412365) (lf 53331750412365)) (lf 2023543)) (node (node (lf 1171471) (lf 8053751815) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1144013269855305780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844703002650) (lf 1022431475628900388) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178765)) (node (node (lf 963870385950048390) (lf 12080283700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 9371954898024021098554) (lf 17114325175) (lf 17114325175)) (node (lf 141302345490593) (lf 140752723886174) (lf 141302345490593) (lf 141302345490593)) (lf 3342663)) (node (node (lf 99517413499043) (lf 139652339056726) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 123153356161108) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 1153025969217847332) (lf 909411) (lf 909411)) (lf 3506559))) (node (node (node (lf 598033) (lf 100063611633669) (lf 598033) (lf 598033)) (node (lf 96768433111182) (lf 9297978767246163886132) (lf 96768433111182) (lf 96768433111182)) (node (lf 14027432081) (lf 1022418280415428628) (lf 14027432081) (lf 14027432081)) (lf 1693419988264484920)) (node (node (lf 5436088337) (lf 1008926172358901850) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 100063611879478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 1022418282294476848) (lf 139103322218715) (lf 139103322218715)) (lf 3162391)) (node (node (lf 12416458905) (lf 126456051843126) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 8265123241897275113548) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1153012773601722382) (lf 1892579) (lf 1892579)) (lf 3359067)) (node (node (lf 11342766243) (lf 15436021862) (lf 11342766243) (lf 11342766243)) (node (lf 14698504387) (lf 9298167937122211463254) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 1153035865627951152) (lf 7315693645) (lf 7315693645)) (lf 1106004))) (node (node (node (lf 1646745) (lf 1144016568994218042) (lf 1646745) (lf 1646745)) (node (lf 92484965266054652776169490) (lf 8265069185507607035956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531270608053633044) (lf 1022431474689376278) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1139548161054703836)) (node (node (lf 3422724115) (lf 1135032459483644004) (lf 3422724115) (lf 3422724115)) (node (lf 101717040758936) (lf 1144014369366933558) (lf 101717040758936) (lf 101717040758936)) (node (lf 69825498701903) (lf 124809335210040) (lf 69825498701903) (lf 69825498701903)) (lf 3195173)) (node (node (lf 10403094669) (lf 13690896460) (lf 10403094669) (lf 10403094669)) (node (lf 1026932878448541828) (lf 1144027563506171982) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 1153022669609173012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615)) (node (node (lf 7046832169) (lf 819749695819005996) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301325) (lf 9371981937213971415130) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 140752253861950) (lf 7449927759) (lf 7449927759)) (lf 16912539772))))) (node (node (node (node (node (lf 155655) (lf 837764097616855084) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 837764096744439852) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 9371981942711529554020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248886961) (lf 990906280519008326) (lf 17248886961) (lf 17248886961))) (node (node (lf 1812045835) (lf 112159246712908) (lf 1812045835) (lf 1812045835)) (node (lf 12550856883) (lf 963869282075836468) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1022405086678351898) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902529086)) (node (node (lf 10403111059) (lf 1144040757645852677) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 9371864826031473524794) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756520526) (lf 140754334187576) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3211559)) (node (node (lf 14832377997) (lf 126457528238156) (lf 14832377997) (lf 14832377997)) (node (lf 56630687948871) (lf 9371909873022863589454) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1153018271696814102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457387))) (node (node (node (lf 1335435) (lf 1144008872278605868) (lf 1335435) (lf 1335435)) (node (lf 1400971) (lf 94566053740588) (lf 1400971) (lf 1400971)) (node (lf 122609573945543) (lf 1022413881831981068) (lf 122609573945543) (lf 122609573945543)) (lf 2023635)) (node (node (lf 42334217707533) (lf 1144027563506122759) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098979476296319140) (lf 981883682867068980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120967255) (lf 1022431475360464928) (lf 8120967255) (lf 8120967255)) (lf 3293443)) (node (node (lf 10256777027746147745798) (lf 119858310889516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1024045) (lf 963872582892437562) (lf 1024045) (lf 1024045)) (node (lf 1843297) (lf 1022439175163199568) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 3422904355) (lf 15301640276) (lf 3422904355) (lf 3422904355)) (node (lf 598087) (lf 1035945568885194836) (lf 598087) (lf 598087)) (node (lf 13282128667113555558440) (lf 1153029267484344352) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391869))) (node (node (node (lf 188423) (lf 98964099989511) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 9371954890327439704108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 1022425976594284558) (lf 123709085573325) (lf 123709085573325)) (lf 8523800663)) (node (node (lf 13892706443) (lf 139647037456468) (lf 13892706443) (lf 13892706443)) (node (lf 105015777091751) (lf 837769594302578742) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 1022413883576811558) (lf 122610379350219) (lf 122610379350219)) (lf 3326221)) (node (node (lf 204823) (lf 12080578612) (lf 204823) (lf 204823)) (node (lf 4228325425) (lf 9298086866831360507980) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214564942032) (lf 1153011673955860492) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178833)) (node (node (lf 6641602578041397330052) (lf 138553095848026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 126451891093588) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1153025969352065062) (lf 811051) (lf 811051)) (lf 12080685108))) (node (node (node (lf 1253511) (lf 1144014369970962486) (lf 1253511) (lf 1253511)) (node (lf 1369121227708629008) (lf 8264979113515059462196) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5839167571) (lf 1044959918052671508) (lf 5839167571) (lf 5839167571)) (lf 2072827)) (node (node (lf 14026940559) (lf 1144034161180262490) (lf 14026940559) (lf 14026940559)) (node (lf 3825655833) (lf 9298122883533751631926) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218701) (lf 124809335144496) (lf 139103322218701) (lf 139103322218701)) (lf 3326231)) (node (node (lf 1270046982567772170) (lf 113262180548666) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8338874188302428700867) (lf 8412724216084984234060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568226422340206660) (lf 990900779202691086) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3539291)) (node (node (lf 15503646887) (lf 6862999537914772619308) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162629) (lf 1035945570093285462) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941733) (lf 990896383974686776) (lf 1941733) (lf 1941733)) (lf 15033475168)))) (node (node (node (node (lf 286731) (lf 94563637493765) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 8043699245025388494892) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 1135033558257041510) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753327947952) (lf 1153043563685855302) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 2885902347) (lf 1144026464598868044) (lf 2885902347) (lf 2885902347)) (node (lf 12550824083) (lf 1035926877187506228) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1022425977399590938) (lf 135804653068487) (lf 135804653068487)) (lf 141304358756543)) (node (node (lf 14161240211) (lf 138547525812344) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 8412643141396086767674) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162959) (lf 1022431477776384068) (lf 123710025162959) (lf 123710025162959)) (lf 3309873)) (node (node (lf 120957017735308) (lf 13825114190) (lf 120957017735308) (lf 120957017735308)) (node (lf 127008023060679) (lf 9298140911126400680014) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108013067185963206) (lf 999920073622405142) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3391859))) (node (node (node (lf 1597603) (lf 918833288956182580) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 8265105209906579554348) (lf 3020251173) (lf 3020251173)) (node (lf 122609439694991) (lf 1022425976460066828) (lf 122609439694991) (lf 122609439694991)) (lf 1859795)) (node (node (lf 9887797121270329483268) (lf 123151745449989) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1098979476296204436) (lf 1008905280631341108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691792315561036808216) (lf 140752723378208) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3383707)) (node (node (lf 118207768879251) (lf 11543707692) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341815) (lf 8412697184591615311930) (lf 4228341815) (lf 4228341815)) (node (lf 6510223393) (lf 138003609256030) (lf 6510223393) (lf 6510223393)) (lf 3178821)) (node (node (lf 8338730055520019054755) (lf 17046683732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 1008926169741606996) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 999920074293493792) (lf 15638257865) (lf 15638257865)) (lf 3506557))) (node (node (node (lf 1237127) (lf 1144013270459334708) (lf 1237127) (lf 1237127)) (node (lf 11879669903) (lf 1144008871808794668) (lf 11879669903) (lf 11879669903)) (node (lf 15101206735) (lf 140752723230734) (lf 15101206735) (lf 15101206735)) (lf 17114783959)) (node (node (lf 2214731791) (lf 1026938371845161046) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669463) (lf 9298077847537477845046) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 1022425978204897318) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 270361) (lf 112162400469046) (lf 270361) (lf 270361)) (node (lf 401441) (lf 1026932871938080844) (lf 401441) (lf 401441)) (node (lf 1153045214430625952) (lf 1153035863212032012) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3342673)) (node (node (lf 8412526040113757855876) (lf 15033368672) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893214411) (lf 139646433427540) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 990893084902883376) (lf 1941707) (lf 1941707)) (lf 12483338298))) (node (node (node (lf 1253509) (lf 1008908580038639674) (lf 1253509) (lf 1253509)) (node (lf 11879686313) (lf 7600977391653600460852) (lf 11879686313) (lf 11879686313)) (node (lf 6107586579) (lf 1022407285433204758) (lf 6107586579) (lf 6107586579)) (lf 2072701)) (node (node (lf 11879587985) (lf 1135030260460388448) (lf 11879587985) (lf 11879587985)) (node (lf 94300641405253634983526424) (lf 9298167919530025418806) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1135030266232520908) (lf 140754334122032) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3277083)) (node (node (lf 12550627467) (lf 123157785346106) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 9371981929517390020684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644005) (lf 999920073085534222) (lf 134705812644005) (lf 134705812644005)) (lf 3490145)) (node (node (lf 3288670247) (lf 8264952087519248678956) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 8412724223781565628506) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 8191291218610912624696) (lf 16980484325) (lf 16980484325)) (lf 15435874309)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864887317676076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 8043708252224643252268) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 124807724097604) (lf 52232238784527) (lf 52232238784527)) (node (lf 974931) (lf 1153043564356943952) (lf 974931) (lf 974931))) (node (node (lf 11476770955) (lf 1008919575154917454) (lf 11476770955) (lf 11476770955)) (node (lf 3825639445) (lf 8043744285419708792884) (lf 3825639445) (lf 3825639445)) (node (lf 1108007568553951430) (lf 1022407286104293408) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249067261)) (node (node (lf 10182981044251920580612) (lf 1144052852877934716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 483381) (lf 981886979388637242) (lf 483381) (lf 483381)) (node (lf 140202699612375) (lf 140752723673156) (lf 140202699612375) (lf 140202699612375)) (lf 3424567)) (node (node (lf 1297089471455625232) (lf 125358150811726) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023109831) (lf 1026933972792016974) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108012517094375590) (lf 7674638256163890004000) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375481))) (node (node (node (lf 303109) (lf 981883683739484212) (lf 303109) (lf 303109)) (node (lf 3288702989) (lf 8265123224305089069100) (lf 3288702989) (lf 3288702989)) (node (lf 999913480378695822) (lf 1044959917515800588) (lf 999913480378695822) (lf 999913480378695822)) (lf 16980549861)) (node (node (lf 11611021453) (lf 125353386082388) (lf 11611021453) (lf 11611021453)) (node (lf 65424767508519) (lf 9298185932829023305780) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 1022421580024102948) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 963853893275631750) (lf 102266661453876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325111) (lf 8486511182484352008250) (lf 12819325111) (lf 12819325111)) (node (lf 123710025212065) (lf 17181925596) (lf 123710025212065) (lf 123710025212065)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 1144034160575987796) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 1153012775078117412) (lf 909421) (lf 909421)) (lf 3408255))) (node (node (node (lf 598023) (lf 963870384875814966) (lf 598023) (lf 598023)) (node (lf 12819193999) (lf 819754093865517108) (lf 12819193999) (lf 12819193999)) (node (lf 14027432137) (lf 1022407285298987028) (lf 14027432137) (lf 14027432137)) (lf 16577650871)) (node (node (lf 3288473613) (lf 1144031961552699399) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 9371873831031705026614) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 1044959919260631078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277077)) (node (node (lf 12416393367) (lf 119858981978166) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 8043744298613848326220) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 1153006176531857422) (lf 811075) (lf 811075)) (lf 3227993)) (node (node (lf 10847144904496058220550) (lf 15301804132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198019) (lf 981902374564741206) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1153029268558086192) (lf 1663147) (lf 1663147)) (lf 13825515598))) (node (node (node (lf 1384593) (lf 1144016568389681157) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 9298077846437966217268) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1022421579084578838) (lf 14698569923) (lf 14698569923)) (lf 1153060609606975724)) (node (node (lf 1204243) (lf 1035953267681312868) (lf 1204243) (lf 1204243)) (node (lf 101717040857256) (lf 1035927977907241014) (lf 101717040857256) (lf 101717040857256)) (node (lf 69825498701915) (lf 936849884207251512) (lf 69825498701915) (lf 69825498701915)) (lf 3277089)) (node (node (lf 10805797013) (lf 138550948364346) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 981897974504915022) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229092) (lf 7231862348601457147924) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424613)) (node (node (lf 3825541157) (lf 9297969755648862617644) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1026940569861783642) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 1153030369009254462) (lf 16980484269) (lf 16980484269)) (lf 16912449541)))) (node (node (node (node (lf 1204359) (lf 1035922481355735084) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 981879282807242796) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 1022401787203895308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007267)) (node (node (lf 11476885643) (lf 113258758340686) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025317) (lf 9371909858729212428340) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553853078) (lf 1022418281220735008) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304291885280)) (node (node (lf 12147957909) (lf 112161729380396) (lf 12147957909) (lf 12147957909)) (node (lf 8389091381) (lf 1144016568389894202) (lf 8389091381) (lf 8389091381)) (node (lf 1008928926708973774) (lf 1044959921408114758) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440955)) (node (node (lf 1335331) (lf 139651802185806) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1144027563506466894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 7674674284960909033504) (lf 66527500755017) (lf 66527500755017)) (lf 3473785))) (node (node (node (lf 1351813) (lf 1026919680013271092) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 9371927868729675431980) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 1022407284896333838) (lf 53331750395921) (lf 53331750395921)) (lf 8523817079)) (node (node (lf 1215980696489771014) (lf 9060679764) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 93696104730989123407757334) (lf 9372080995515052818484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844702937114) (lf 124809335046180) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195149)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (node (lf 139650796044470) (lf 9371972912422530613306) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345474257) (lf 140754334498910) (lf 141302345474257) (lf 141302345474257)) (lf 3375437)) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 1135030259721961556) (lf 15638012101) (lf 15638012101)) (node (lf 1007727) (lf 990899681167441956) (lf 1007727) (lf 1007727)) (lf 100064618266629))) (node (node (node (lf 335897) (lf 100064484589622) (lf 335897) (lf 335897)) (node (lf 104465417191566) (lf 9371765743541136310324) (lf 104465417191566) (lf 104465417191566)) (node (lf 15101206729) (lf 1022424877485293588) (lf 15101206729) (lf 15101206729)) (lf 1024123)) (node (node (lf 5436219409) (lf 1035947770123173978) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1144014369366638646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 1022421580829409328) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 828750302635278484) (lf 12214796342) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161584323) (lf 8412697194487219961932) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1153018271159943182) (lf 1859779) (lf 1859779)) (lf 3391835)) (node (node (lf 12282306727) (lf 138553901154406) (lf 12282306727) (lf 12282306727)) (node (lf 14698504331) (lf 9371954913417183887446) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 999920075367235632) (lf 7315693613) (lf 7315693613)) (lf 14362386518))) (node (node (node (lf 1646761) (lf 927853682484691020) (lf 1646761) (lf 1646761)) (node (lf 12282405043) (lf 8412643138097551884340) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 124809334931478) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 1812127763) (lf 1144039658738401380) (lf 1812127763) (lf 1812127763)) (node (lf 101716906541208) (lf 9372080996614564446262) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909938767) (lf 1044959920468590648) (lf 52232909938767) (lf 52232909938767)) (lf 3227941)) (node (node (lf 14832328853) (lf 117661435084876) (lf 14832328853) (lf 14832328853)) (node (lf 1026932878649892996) (lf 8043744299713359953998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 1153025968144105492) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 7046897705) (lf 8264961094718503436332) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 1144034160576233562) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 1153030369411907652) (lf 8523735119) (lf 8523735119)) (lf 17046741118))))))
set_option maxRecDepth 524288 in
private def p27049 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48601e8120826b013c09a45778ab615da2bdc55b0af516562ae85948b2715742c945918aba16422c7c55d0b1d071e01f81c6839f00fc0e741cb807e072a0e6c03f03990de6020837886ef01041bb437d80820df21bdc04106f50dfe020837e861b19b4186430f8cda0c3a188c66d06210c4e33683128af3156c2bc457d8ab615f233ec6670cf919ee333867a8cef199c33b46758cce19d278dc04d1e353c4632f8f109e1700fc7854efd8bda3bf2764c66b1d91351e11b82331a8d027604e85d89e53018c08a86d30d653c9e1ce855f06c618d2792c63502223c7a791c5d5045608a431a8f2188e611d40184f1f8baa3c7a5efc14d00722f7a78fc5d301463a3a78ec4230a66118a2c2c5fb0b093c6e07384251e2d3c66210836107353c5e04e80c89e2b267428289ba9e27274427b89c69e23198c3308c009e1f014c24c4f0d9e1e3c32773c02907b63b9a787c4fd09ee2e3a786cb930a062fc2785c0690042072a784c04f00a20b82783c4490c251dce71387729e0b00ec020845908153c0e1e58e289e03113c30947458f161d1277fc5010d092f7e23d8bde9dfb00ec01f82690436091277dc27505ca0aea3c8c79d08ca1e4277cc1ed19ad093e127825506292f4e0318bd3015d3bde227860c9deb089419b82628ef31e2c3bc46a1808a1a82061c0450185160e2fd85828d6b1e5435a80628df31d3c0cb87250df13bce2218ed99db2018a76dc0631db606d2778c7770f3a1eaa777c15701013bb63a986dd8f421b723c7c7a90f1e1862775c47b0d6f1adc0314ee9832e2f665ec86e097bf2f7c08b8e6f8eaa1b4e3d186d297bf0eb425a4bd39a461aca5cac0f9024d2e065c084f309ea13dc5c34b8197022e5427f8bde970314042818b8097132e242828bd289f32f6c27c8b9096ff13ec27e8b7e8d7f39bc35f4ee7873a10e2772c46101013b8e026805104b93b8615e87b90e2f1e7438b4edf8f3a1e463c886188eaf1e543ab4edd8de21b263d086c89a87065c3ab8bd98f2a1bd25c2cd43170a2f626a1c5010a0a2e3a691c7a30d7d336e6a18cdb0b02348a534c325063629a276dc6fd0d651ade35b81170f121b5a73cc0631cf21d6276cc6b50f2a1d2a76bc27101013b5602682628dff1e5437f4b858a062e12769c26904bd3ac67588e289da30a3c1468e949d4719a47514ecf8cca0cd43af478781de0672395c7870d251c8639587208eff1e2c3bf4ecd88d613cc25d4ecb8c8a17ec34240e581ca0322764c5d30c5e135a748c3870b051abe3578e909d8f083c17f4ec5889210d2761c3cf08013b061df80809c4b16643064e238cda388c1898e25051a0a3c74c46e98f421ba275fce7900c5388e33685d7045208ac711458b8b1616d23c3c6290619172e3c385ca9d7b0f642ec4ebb89ba19e431084d09d2f193c34847a78cda18cc146828f1d2e1362354c6a90f4d3a1e33185e11d0d3ae611285d89d6f19b4112833b061a18a434a4eb5844a3ace2fc80b9048d1d763da875c9d23198c25f84bd0b823a42345c6610d151ece1cb8e1e8edf17fc345475f8c921a22357c65f0f661edc35786a90f4a1d7c75946ab8d561dba759c4bf1d6316ec3384eaf89da101a756c5e11d51127e32b82e08933127c31384989d570f6c1eb80309d5319843388e7d0d0f198432285fb0d0d161e2aa85869d4f15741cb86530b2d3a9634b86929d470cec3494ea1867a1a4a715c55b0c460a1c7158e47040e15da74fc5ed04d2090a3b2c6ab0ec93a762f08e378a06198433887a50d5e1d743d98e369d371ea43af4e9987be3a5e1ee80309d2b0f541e880309c7f38fc3af436581420d9408780309d271df43dc4e918c2e1a12747c55f0ac200c2746c6470a0a1a12745c7ad0e831e2c3a046a18d421b240604e898bf2396a743c7b30d5e1e943384e858cc21a1a741c55b0be6396a73ece7d0f651df63ce877c9d0302e412446858cc21a1239fc7b30f6a1cfa73fc75d1cfb1ed43d24e7b8206048273cc7890d6d39de145863502160b7273ac35b073539ce01f82010352072a157c2c905e9046e01c814d08f6046a152c2a50c460aba738c6d31cdf1e8c3794e6d88e2134a735c281061939a609a8657026d387e32a8e1e9ccf18a431984969ccb00f40ad80809cc7162c1dd848e9cc306a40e44e5f840608041214e5d876e0ee42004e5b8cda087c2ec4e59879e176272bc011000211ec1b7448f80a2123a72ac051040a0202267c4cf0bb1394e10d85f91ca30f4c2ec448f83d200bc1ce4489891e122431a4e4f80a60eec0404e4d82ee0ab2725c18305591bf63d186fc9c8f08047234e4982ba0672723c051035207a239bc7a10e6d115622a80809c8b199c2f786370ced390e1e080809c83198413c8649061238cc3434e3f8d521eda710ce2109b138f614082ac8aeb156c2ba4e3b8dc21e543664e398cae18d271bc6610bfe0f2c342861709751e1633587848e53199c2fa83d30cfa188426b46ad8d5a1ca228ac66b08e214541ec84d09c6b19ac238851507b21362719c7b70e3b1ea438e4e318cc21d743af86af0d521e943db86710b6e1a12717c21f062138b62cc865c8f0b0f6423884d885f3172c3db87a90f090bde17c807b05ed38ae143828d03d138a633184690975389e3da87b29c4b135c31983129c47135c710c47708f200c270fc55d03ce165a70ec6510d29) (q (ReplayFast.packedGroup 6 0x1b4436e87828df71aec37d501f8e061b6280dc0852035407669186ca9fbb04547ee8126a03703043658d230155406604980e10191405e318862505bd405610481caa0270aa4808c2ad201f082c0e44ef381de3922760c0411d8129ae1d8852f01ba3bca4fbca6b063227da504c323062e2822806c0930175402e1e7900989d23d62803c5011ed128ce18d8a32a00b16dc742500381160302800c6e1024935de01a8039006e35da7ffc3b11a513ff60ad82ac9ff70b2409d45ab8d661c3c2d54ff985923fde0ab82fc9feb3c8424d4ff38c8a1a1c74985829fe301f417e47b5876e1ed27f7c6450d0e3d1c7f6c74f0f713fae0d081b49fd303040458c6a9fcf08f40e44fe598ce0a6c6614a33863228ca4f3c32706360c944f34fe38cda0a1c71c4fd3850e3f4a7f0c1e50b2d3f7e08a8fdd8da61b7a7edc2251cd53f660fc8ebe9faf0cec1128ea30c520c527eac5dd1f413f4e19b830e9fa30f241f74fcb9d7e3f2a7e7c63f0d113f360b083128e570cec3954fcb8eb212c27e4cf2306193f1e14383371e7d3f1632386889f87041c09b4fc18c2e170425d4fbf8f7a1ebc3458fbd8b6e19c27ddc5f70ced3ee631f8f989f6f194c1cb858e9f6b09d476f4fb388d218fc7aa4fb18c7219da3c4c6510f113ebe3208ede9f5b086c1234fab8436097a7d4c63b0c693e9e10d85d89f4b11a425e4fa386761a527d0c36d0ad53e7e0e282ac9f3b0a047b54f9b9d56176279dc63b1e753e663388e7d0d113e5e79183129f2b157432986349f2718ec2ba4f918b8a12ea718c09300611abe71886ae9f1f054c09a4f8d838a15da7c5c6530b213e26140830e9f0f175c123472b844a1caa7c2ce7f097d3e0e0ae82fc9f030a041544f7f82aa04d27bec6d30d613dee0e285f30af93de67738e7f0f5116ee2dd86709eef05cc7114f7587a63d627b9c1731edd3dc62fb867c9edf0f4c27184d69edb0a0431a4f6b844a0c4a76cced908813da631f8f569ecf176c3384f6589da19f27b1c21f1cd53d860de82429ebf11a47aa44db87a6136a7aec39708653d6e32686909eb317e405c84069eaf38c425d85bb0b8219c473e86849eab1e6c71884bb0f6e17043424f538ef2159a7a8c76509793cc61ad839889cf139c7984f4f89d619d27a6ce9b09753d2e1b7872500c53d262f786370ce93cce2f78f329e8f166c32e4f45843e0c4a7a1c6b30e0a07527a0c25f04c2088c0f44f3f844a0c3279ec59b172b17745ca4f3b838a0a9a79cc7b71d361ea279bc1ff03e2161279ac36d1c051e6e74d86a90f353cce31b85749e6317d433a4f2f8136032278ec447079e10ca3c0c3c90f013b9e2f086709d030f647404ea58bc23a94766ce7f0ce13aee27685f50cf53ac610880809d4b11ac750c3c90975136e26d84d09d23144c3484e8189be134272bc3cb0975390608381349c570f2425f4e218932125c23a813497a7142423884d0972b0db42b347b586b60e723d4c3c91c511e8e0198bd28f43082c17d479d803a3b9a3cdc65f1d611e563358e208c97192c74847938cd63aea395c6690e551e3619a8e408f170fcc78e45858aaa16123c4c6691d41093e336824e8f07011c5ca45838aaa160a3c0c6631d991dde0288e2a855f055c15747758bf23a023b8c6691d491d7e330875e8edb0eb472b45678aa6159a08ac035022906de01b81b6837300dc0dc41b5806e06d21b8c03906e10dbe01c836e86e700e41b940ad806602b2054c033015102ae01980aa815f00cc0574129808e04a2093c047024d04ae023812a824b011c0924119806a046205fc045017d030602280c083af01240eb41d9809207620eac04903a9076e02481da822f00d408b438b80960e2a1c6c04b07190e2602583888d13198434443598f520d623adc7a90ee91ae63da86b88e271ed438940178f12005a399c7890e651c063c487008d871e2436147518f121e02367c7890d9d1d363c4874c8e731e2439c47318f2a1cc2370c7950dc11b563ca86d48e871dc43a145cb8f16172a3a7c79d0f351cf63ce87508e6b1e743bb47258e4a1cd2396c7250eb51c8e392874e8e231c9439e470f8eda1e0a386c76d0e451c263b6870e8e0b1db438447038eda1c0a351c7a30d451bae3d186ea84fb1e8413e46bb8f421c1230cc7930c311ae63c6861886b31cb41ac427d8e2209f210cc70d0431018e35d80628d671ae403146b18d66018a352c6b100c5005e35280168d4f1a9c00b46a38d46005a796c36d0bba0fbc05282491e5706c42b5476f8cc21dba184c665061119c632f86708d1b198434644bf8cc612fa261c663098512ee33184ba897b198c25e44c18cc613022b4c5530ad115ae2a9856a9e33014c78c4f17809a3c5a072c04d01c93c1e2f58f069e0b17ac7824e2f8cda38ba769c21b1da53a5e3348e969cd3013c7344e7b807a39ea73ac0531ce93a362ff8e8c9cdb19ac7364e6b8cda39aa730c2011cc1398e1038e6283d301440f4439d80a60e721cfc053073d0e6e029839a8733014c1cc46938cd21a4a348c6690d211a5633486949c3b19a470e41c9807e072226ac66b09a9134e33584d2862b19b418a44d98cd61362268c66b09a1135e33584d68e53138439446798cce19e20d7c561035d0d9e2af83668b2f15742cb4137809e04da09cc04f027104f6027813c8277013c09d40c9809a032205dc03b0175) (ReplayFast.packedGroup 6 0x43162978d28998f331c67581ef19ad331e0fe81f3198d32ae8618cab0a52329a861c52f0a56349a860c52f18c542fe3718126a17b31842428c52a17701dc03a82fea17301f403f82fe96a715142a08674969f2d4c5a8859b169d42de0938eed095d42d606a808701521afe35f8196a1670e9435850b185d2296a857c55b0aba084c2da807d05fd15ee2ad85610af542b61f48c38a157159465150a98286049a853c04b008e31ea5d3c55b0aba2e9c2cd8ba4a14b1894317855d0abe127424d84270735428e6a0905f8cb6340a817cca91fef14bc6924f8d8ab6158410681ca9cf311ec68b4e7788f6328a731c42b2031358e2ad855f06f5320638786b298a334ac2978cae97130fe41de837891f709bc109860e917b0ad463642a3807a0a8a45accc318ce0a6467f484799fe0d4467547c1996a15946794785995233f41a88ce68b1b03b4231458b8d761a922bdc20b039515ce33f8b81171115b664f8c9705323152247ccaf1a060d4467642d99a3a121464042d384d2183a151c105012a3a3a150c6970d210a7e31b867c82e305c40b68030827b18ec7c641398776123a02ac04700aa3552084ce79095d015e39c875880ab01246ae804b1ad2042402a82cd1ac2015c31d813d07760edc6ba81391ac904f631d80491aba012c6b482d51aca123c6ba81398cb60b6445e8d5b08f60a8c6a940579cf6354c0248d5d00aa0b346b08109009635a409c847b1aca0edc02b41398092357441982991ab639cc2b78d750cb622f202bce7b1aa604240258d6906b6015c16a40558212012c6b4829f0542354c02a8d6506b60b5431d80578ada0b4c6ba40558542354c14f804b1ad204e42488d7308fe04240248d5d08f61f0402a883300ae04f42b18e731ab60a6482f8d6080af013c29585291ab235b40aa80f1010239541008d610532356a02ac47b1ae611fc005800700aa015c148863902321b5c36d87330e5a0dbc25783e30a4e14ac2948d711ab235b427780f108c605ec3c242a1853e012c6b481090092357473d82a3054218ec6ad8d6105aa359416c8d75091f081c2c542d98cb6159447d42d586b60dea14fc04b1ad204e42488d7308fe04240248d5d071e0eec1dc83b71c8e35d46b68d651ab614a42b2813d08f6354c6b88e7b030a18ec2a688e8827b002c02a8057095e0dcc3998758827301246ae804b1ad2398c6ba813d00fa01fc1db81391aca040c6a9847b117a196c17e8d60827b012c6b480491aba398c6ba813d021200b40818d5305a618ec1bd8d6508f622f445a865b0aca358414f8d5a85a704240248d5d20be358432d88bd108e11ec14c8d651ab615cc1bd4109891e35640aa80491aba012c6b48c51189e0b4c084858d20ce04d2084c0491aba012c6b48c51189e3dfc016802b021207a424a807f07390b4e2478d5902aa01246ae804b1ad2314462782d505b20b4c1668e77092a04da247c0491aba012c6b48c51189e3fdc24a848f0af60b541668d63069235822bdc04b1ad2313c7fb8c51009235742c684950af6428c6b04495891a125431a4ff78092357481782d321463fdc6b050a386a20d246af82511ac540be10182051abe0d446b048cd8de61ed636981148af7055c82f8139050a042c31a448f809235740258d6918a2313c3da8d65091e391c7318d5b0af635d42b288b5119a129447d448f891e0b5416c82cd1cee04da247c07d00f60e74247836305b240ba850c20503d139ee0a98e7a84530a34114830c8be315f4106857486eb17c41ba857c9c4705cc2718e228f4f180c2ec47958c661e9a115c5d7045208ac3ca509f88d6130a7aac4690a063d5284ec3cf08923d72837d06f0f2d426e01581caa13317a47d84f578c8e11ac7ab50978bd61164306464b8aaa192a84ace7f0981424e3388e7f1cad1e9e26c83df0f4d42461cb8653092d3bfe3238efe899b13347114e598aba3962847ce271d9542362848e6ca0f3177c17581b320f1422e1998e84a1130a1c186508787d610ec30650858b5a1832841c7790ec51d0e1f787430ef542062868690839f08340e7507f877e0dfa35cc2750d71139e34e84e688370e1c74685050f761d1420d507d84fe18d2761c4471d8541ee0e285f3048541e62b4865d0eb71d6c3cc4f539ea61e7a83bc0f1033941d67138e84a0e70a1408e82a8a0e3092c12381bd044200c2837ce270d093cae1b48f2aa0db11c47b74f8d8be63e32835c02b004a04bc7fa5069853206d2833c10b021218d2821c3cf2085419682e86a4881711ec07c81188807102c2e78402a0c70a341148312a0c30e8c1ab811720820dba82fc157040a0b3417d505d8dba049282dc03301b21a9282cc0d50066011c07c86b6a0af17442eb84068edb1db40555055853a0482829c63b0af9414638886e6a09f11ec1ab836e8e13044c14c847b05562a32133c6b30e12099a826c36f20971c94363504980fe3fc2823c01303a93dd62718f74a08b411425484a71439411651384a31461410e2fc8fa6a0831c9436d46a181161a8281fc3a90d6940f632a81e70b2140ee2e785d7048540e62fb90378c7219f2806c14d01f2121409440e181c24032086c10d0c6940d607c8116a06715bc0e55031822a003405442c5859e0b1431a502f85a618d2816c7030d8940ae2b8837aa05303ec08b50278da6045a812c00d0155408e07c9021822e))) (q (q (ReplayFast.packedGroup 6 0x192a842c5e721093f8632a8fe09fcf08247f34ffb82ae3fea79bc6451e6d161632285848f0705043c145838c8a160a02ac04500a90b561db82d4a347193434a4f7b8c763dea798c3b71e613c661dc8f189ceb0edc73a4e61807e398217cc55505f21a1a19cc3392111461614291849da33a54768816b06254686174865c9cdf05347374fad84d23eb28cfc6970cf50dd631d81c50eea0dd4110821d00620a1408e82aca33b44e42c7519b897e38fc34651998caa165a1bcc379005202ea8cbc209038d46563c78715057545061df914080af1204294919500ae12ba8cac48108220e228c9c047028e1ad27c9c1c71f2607220dbc1a1036d412e030805b015e412c1b8519181ce10ac797518f8ae2072a8c6c1510d69462e2f68610a313008c1bb5187808203b41fd808100460de2087c0ed021d390e1088e42813f028404f85d8a30b0a0c01851838856039c2315181879e17ac2ec517f8bc20f241f54f6d8cda3db28bec4ed206d45ee7a28e5b22f305bc0b58e8ea2ef0f1c1f551758abe15743178625092e45ce1dc839aa2e326f44cf84ff139145be36486dd01820034092516d844a0c4214fc5ef053d45ae0df81aea2d31eb43bc856aa2cf038c797516588e2145c26851638dd21b4281ac141206945862488136a2bf055c16481348eb33afc3ac84b2a2bb0ddc89c835d0865456e6919134a2b3179c2bb51578cb60a6454e410f87f602ea086c10f0219455604280cd0155454e11d85d8a2a306840ea514f881a400a35fc6bf015545363798196a29714f40ce5149877210a41cc514787c602aa37bcebf0dee065a125c0e7049545161f18376849710a406442418482174412551438252409e828838c8eab12c48138754a28315c42da48cd919a065a89fc3bf06f544f61dd839ca277021405f4fa984fe3ea289cc35b076e0dda89bc0d907d202aa89ac087015544b60a4912ca267193c28d86949dd3050c7748126a263084c040512f810a033406042d7a0ce04da168c2d105ae18d2896c0f91ce10b0e16582c30c6944ae40087ff010144a610982fea07f012c81f51278036007c04051258032007404050319a4640c27a5c04b06ae3d2a891c2130b6940a60a49028812f025c04c85d8a24315c41bc511f882e0302815c3bf20551ade01a86b6a23b0d5c2c0838a884b10942ec511b9c8a13ba816c485024d0fd607683f5013202ea056c0ad205a3faa88cc0fb053204522b7c56f1ce5445e38281d8a22b00bc0e54e6f822e39bc25751138916042c09b5111885e3c5a887c431073144360f681a10371442e109820b0aed408e0a090229ce3065c7388116a2130edc2188f309c8703cc721510780720eb475f5105811602fa881c6390c6e072a880c485190543fe72f825105ba07a287ec52f186143ee1a6834f19b943e61a6834519e143de2978d0aa1eb026c74750f18a5e324236cc5d50db143b687690f095e32bc41978b3ca1e325e41978962a1db0cc4199894ca19324dc198894a98d714bc67c4295852a32d414d8c5c8e1b033c62446d98492405412346c5829a315208dc5f70c3e19dc33e85d50ab6157c11684ed06fa31ac36290ed1946046c0c486d8823731ac87686c50bee187c33e84ed0cee3154386811b05220a6c14b8c970af6327a386c55b0abe0df465185d5045a060436cc24718420cac3058ca686570fa406c80ae823731ac8768c550ab617dc30f867d09da157c1be8ca30cee1754643818b01f602cc08d8cad0c0a181c653824319360eac87480df193201240f7814d2191046e876818b016631ac2ad85f70c3e19f4276855f06fa1754873866f190e3154651862f0c62156c30f822d1cee046c36c870d06560c0c65090f11d1e044487a8c97055a159454650f5847a326c1a58c9f21e7082c7fc50f18ab6157445f88b70b3622e2876c5f70c3e19f427585d50c62061c0c28249048e40540778e4905511b1663585f70c3e19f436290ed0302061c64346c58d821b5463585f70c3e19f433790ed030e02cc0c48c5501f61b1464f90db852e052c08a46c582c2175487386c50af6436c12146c598aa03ec362870d0d821b54318861f045a0a4415681c306560454181814119423fe463650ef828203e409250ed8bee1754875c269048d31ae1348c6aa1b718bc318820f05fe019c0ab81111d1d435e86b8d15075634a277cd0db1df2330a775c29b1fd531ae2ad85f70c3e19f4276855f06fa1754873862f0c6215741238243030202cc0c490e918d63e3410682a90b6a01ac03e8e8f05fa0444164825a98d70d34663814f1dd633fc633820b18d53bae775834f18b53bae8658c6b00d2082c7478cdd19e6332407b8eea98d718bc318855b0ac2187c0e58291055243ac0888e8f00ce43b407d80f918d543b608a86d10dba0d3c17e8c7305620492875c34f068a3fe466f50e98baa439c31786310ab615742b0861f00a2397c0f48e731d1e0aa416681109dd7036c1d780491dd5439e01f803b0491439606a90e3810e02a280ac55b0ac24052870c0df01a2312286fc29b1519437615a8a56852b0a5c14a8c569ffb0bdc7fe82fca1b707e40f98cb0a1b300e401b8cb8a1af0ecc1d78d0e9db7068476d50d59fda1a1a869c0d501ba30c2868c6b50d621b04818c6d32061433e1ff837ca19b2e9c5d450cb806a00e462f50c9806a3ca2863c29d0af5) (ReplayFast.packedGroup 6 0x3f6a91ec9ff0646296a8f7c21b23dd42c617590b0a43b13d478150578b323eda804c24103120a9279dc0650061223622c900890ef09fc79d4377a43a0c6c90e869b10ee0ddc91e44d382e63e721bbc87709be1a6c90e85ed1dfa086c13483771dc6184482b8599111a178433887ad0ef22e5419291ab0486491c91f437789be14e423b844f08b21814305843b0d36134c446887910fa2c4c2f083c706ee19c459f87ad06da1d041f5523d864e282c413923ca0130f4c804523f94da213442791aa911b2c1c446888f2355415e2f5826920ae1842917c13308ea044290ac5ad20793ebe2aa8faea217166c5b750d1838a414c90a8f9e90ef487418d88768cb3197c2a98b950cb23b7a43bc8770d3625e243bd0d110ed3c8e32b8f22a1a3487434d8b65064e24ca5b2c21f04d23aca43bc69b131a1a6c43b89c89667055c7634877a43a1a6c43b89790bc219c43d2875d245e47d254fc13d0c0e442a43dc4ab249521de34d8877243a4784192923f157a29b452f8aa914f217b410f86430792178433887ad0f561e943bc87410e9e1d7479684a50cba1ea48fa8ab9153e166427881611e8a188c73391390ae921de90e869b16ca2d045998b071592178433887ad0f561d0439e874f23420ed425683270b321784234887710f60a44505813d167e0db42d28fd122fe11f406c90d0a49712b437b4b658502470c336921d0d360c9c9258b65111e284c11285ed1e5645ec8f78161078a2db45ff8e7f1ecd492e90e82810d36178433887ad0f4a1de43a0875d1ed60c9c8e1866d02c205ac0b791f511ce28fc74782250bda46bc8f783c51e5a2fea924c5d30c69111e22385489d330a0c74c5247838a2cfa922c2810625490e1d986b4a4830db48bb523f864a0c9c4fc523d905246aa91dc6a10e8d48961b69224a4730f1c2e552378b3240f291ac05100a6165a919c5e107920fb2918c1731e5548be0b08fd2a45b05848fa8988a32707948e6476b894a26c23b4c4df02e64232269c4df02e6134a15fc76b0ed20afc75f4edd9dba065a15fd19300920afa35fc08701aa1afa915c0fb0229233607d8149119948a601a803908f91a9e38286a6a3a30a248e85227844e088c018522588fa3f440899223814a062a82bc0b91eb2415c201824507a240aa910c0170dc5487634e921c8bfb15542fe85ca88f3304c3b3879886ef17b48c5853908be11e41bb81bf0af1487e2388634a21718ec7bd813d038a3e7c79d910b077e090405b8e64a43b1a6c4f2521b851600c28ddc3d90a1611e411191ba8b2b19542ca44d582c2135290cc65503ce0b7a90bc5f522f948561b4811308f9484e06e8ee8a423086c75945c78b8e47d2907c599234146f60e882e305b51d9e2aa864123b91c8614191bc8b8f19943b087671dbe1c842e38308a3fb066408f91fca41b144c34a51bd843a46f2905c5cf0bae09228f7c55b0be63dec8f7920c9c3b0cf470e4577a0a6482c2bb435f9ef604f47d4835f241548367bd813d24170efc1bb5209805a05d2903c977240b0c644984f9f8c763e7a728c5eb1ca13ed63218fb4a253055c89440eb81d602ea901c17d049148062f285caa3ff041c8af435d86ba0f828fec4e9017206428fdc9e123f312944dd51f7867645b2115c22b0f2a0c4a269c4d309aa18cc2eb8312861f0cec18751f386da47cc8fac469079213026d0c34f1b411c4e3898796a3e7420c2b551f1a2be04d408f82a8a3df0d742ec51ed841e0bf28f5cfc705ed47a60e08030a3cf0d741bb51e589be42328f0d1e1157a0b9457e51e383ce096a8ddd1bb09a1073e0f181af039e16428f0c2eb05d2297a5ffc46909812e7e5ff8b9f09fe2faa8efc25b01ca098a76ac0511da9477633184690f1d29768d0865d05d629727a6c2fd05553bfe77f846b0a023d343db51db8bda184a7b0c21d1ec1476613f81bd23a104de0ab8136a3af079c32a903d05b61664171865ca3ab040c09b4e978a223a5a8e9c2690bda183c12185990362473a8e8c22303c206ba56ec63f0c922b728e7c5db0ad13a6631982851d3213628e6c4df08f146e623c821d050606f40d7833d04a2077481d91b909a218847fe447988ee05c426984d508f2472e1ef8030a39307940d7447788ee0f7426851c787a602e42fc8408a343190c8d051c587a63a228e1c03f00e200f403782fd054947067fe82a6a37f089414081e3237b06f40d751bb8c5e1762795c2811e89116e22c80b920ae100c795877488ab116c22a51b9a37218cc26851b989aa13443108477054e06f40b851b78bda46d610f8242a367186c33b51b1843e42228d7c21b235b17b42ec500b888e402a8d5c4df1eed1e4e33d85cf0f253b9622f8ee4a35315747cd4f978cda3e5a7e4c66d1f910be633082f88eab05343aa4f4b87463d2a056c1ed015943a62e690e89ce305247384a6b829e29aa791c66d1e453c9e0298f269dd303fc774506b8286065a82cc06f20d513360a19058883717fc20d44c5898a13328cfc5e9233d461e1de9186a233052c88c511f81a6447a88ec3af22393ea62ad8fa8a05b051c8164eeb83da3baa47dc5ed11f5469e0a48116a34b033480d504f874e413a205c147081541a60fb90689e8f19047a343598aae0d628a0c20d2281463e106918ea06708348195121877e44827f5c1ed1fd51b662e686d8a0ab056c82a464b8bfa)) (q (ReplayFast.packedGroup 6 0xc1644b8aaa81fb0c6407e87b111da26fc1e48317066218fc5968305107620e452d90b104f21d9c2e38aad02ca058c2ab85bd10de12943298a988aaf09e423483310c7e19847428eff0f721c5c76f84ad057a155c2ac9220860b17a44df88ed0cce18e418285fb14321c9c44b89ca8e4f27fc521827911d21c9a50cc27d23de09f45218d3b11d3194c929430588d20f24198863f1d0a3bfc3dc87b70e7a1c5c3a78e9b24523dbc8fa816502c60c143b391dd0aa6155c2ac8a1911d22bac00b82e9057a12b485f4a1984fa28643148d3b027a16642d691a115d934ee53e8a42965b03f418c87b1165a34ea50cd0d1145e28645218d078b5a3eda596c9bf11da0cc431f8b2d0bf6273490a89cb112e24a2596c5e904fe11a474287b90f6e1cf474d91f5060a47744948553158b43444e54a7d8b5a46742ba4a5d97de225e2ee836d0bd2199c1348fa70e87086c1e2903b048e06c405287431f411ca692687b681fb274c07e869704fa3914394861b14ba2cb45818b350bba0db41e485e9054213c43d487630ef21d0444b8b9494bb18e492d4a41a0fe0dfc1de860c91db09f44c148978b32421a438c7650f511ca607e84e38d2e17a433b40fd81fa34fc59e40fd81fa18b47d940fd89c603f235cc343068a0d046f08db11be617e61078f8281fb291413e84ef01fa29143348d35235e09a481d8de103860d2c1a78df31f0636c2271c8710f1112ae1a6834b1b6237843c3807d023e0dfc1a9cd8308f6380a13ec3530d721ca41a986b909c212ac27190b105ee09f444b85f9066621ee19f8de68d7323b4191827d0956138c1a9887b04ea1ae42fa84ed0cfa0a7c30d924f0ca21c9e199876714821c9c52148ed89c6250a43dc65124791c9e2a9886e8d732acc1918651148d17e627184ab14b60c5c562435389c63e441a98899043e17e487386b911de388a35cc325107a388a1a9c4e3095641d457783330956138c57790b104fa1a7c17b88990172352c0198f911d6a099483a863f1a02341453e88ed17e22ac423482750d724654393879706a6297406a887a94fb138c44c90750c7e12ac858827d0d3e0bdc6838d03064a2a847aa904314f92bbe52d832515dd41d6271827d20b72acc1928c049f23138c7c88fb394ce0c9459d4f918c5a138e90b84e29edf140c78144e389c63dbc5b289289edf0c9c4e8487b83e621ea786c32d1fb5395e2ff8e8496473b7c439ce9b1f2121be23482e90c7e19848ee91950f32074492c91a089c7129490b886f10e6138c591487390e6138e23884e31edd21be90b886f164621ce18d8bdc90df09f490b8e570956416c562887310de2cec7868fb3066613c41938a0506ea2cd42ed8ea9213a2cda82dd2170ca2497272bc27d167a09f472b4f098a023d7a255c4ab2421394e0b98fd295332a6418b8b2291b741d43d244ab895611c47b784e3095611c47b78651242e05cc4b7831711b5138e0b984e307a629148e38f59077a358c3358e529e0f416c4b74a45948a0c9c18c8b3a948b291418d8a049caf485c69fc31b180912ae7e384ab1a77496c4b748f19c7e395a3b3c6870ece1eda46dc31913dd225e13e89d28957485c255462d86360c5c55844ab84fa236c255827d112e17ac32b862c91332264558832314892266192832713dd18b6143866d066e3f4c75c8f0922f112ae31683cf04fa265413e83cf0a4625bc82d869f1a7612aa316c27d12de225c2f5869f0cae3c1c44c85231a7e23c41938929017209a410d8613048a183c22b845d041a0204098862ca0b70cc44e94d3f9a7a34fc8d7925c9e0f3c1c134925c932b274c4df850313293ece5968b3d1e1a140c5864f0d965a2cec7d98b3c97270efc6b148f19e1a301244cc8f311de237492f889891d7126c24c8473073512ae18d8bf1180a2e4c31f8689079612ac3db48db879e274c4df89d124be265244bc5eb008200ec35688968c5b126c24c862d0c5e11d4239805320b5225e47888eb11b6225c92fc63f1ea9497618d831914891ca60b98728a4af19a475c4f8982e63e228b2c9431f6a256213ec27d22ca495a92dc317128549662cc8590a4af17ac4e884ed0cf509f618d85eb0fce1fa44b78327064a24a413e8942a2cb1a5c8b289d0a4ab16b43085253894a28ba8b2c32722ca0c9432889eea49f194451b5227894a2c8a8b2c87109c60f4c8b29211894a26ca82dd2270bb121c643880fd1da30c9c49448718d2e274207ec65101f91ab622483cf080919461349210895711a474d91dd060a130a13ec281043e45ec3ba81bd1da103f64df84ad094a12ac34b82910cd21ab4158865106720d7c3d880fc834b0ef41bf40fd88d22cec5818871166a493c2f0836d0f5a1eac3bc87410e7a19645ca8fa122fe3f4423e81a501fa09f42d2905a8d5b48fc928822d0f622cec58186ad0bc219c43d687ab0f4a1d043a7875d234247d42cc90b5027a3f441b68b348f630c6c4e846ad85d22cec5818b230bc2193c33887ad0f561e943d887790e821d3c3ae86ad23421ea42cc84f1027a1a5459a832d06da3e841a98fd1036209940528240a4a32bbc18d8ac4a49f2cec7b38b34a49b11a474d86a923ea13042dd8b6a8673087c19c524b86763cfa35cc6430d71491e13f811f05e60aa27d3c5f702363e9a910d221024d171e23485c6a3d3010401f857c8aef47a42bb523f8676) (ReplayFast.packedGroup 6 0x9e432182e905760744158833f17e224c26c1c4a717550b4e2f682d29a9713f44ce4b619c5a3eda298c5ff14cd10fe21f85308f2b1e643cb86a91c4e1e5252dc4f71f311e460a390b68583012402382c08f1b178491c41d383a61a8a38fcfb716c10c2619a82790cca0c243c68a5b0e3e16f43c84d3f89fa1dba69dc6671f4d2cee79c868c91e32cec28188f09a670c242e185c9233533ee2ee8568980b17dc7d8479389ba1e4a5f8c21b04d2096a5f7c33f04b504667be811897bb13dc7504b6b952e3e2c5524b69951e3e2c5434b6789f613dc5d08bb316ee2d769078fb6967b12a407e4b3b8bfe140c3464b378436097259ac5cf0c1d2cb6329838f092d2c8e14e819087db259c7db8972831f15240c7843b07d92c3605a83d5080d2c0e329849a8aef179c31d85768b7311a42dc4af19cfa3d9a577c01f15dd29162f6860e91b7071480445b9948a16e42de88db0ce12bbe033812095db083c7324aeb8bea3d92260ce9b08d213042e291dc95970e441b343ed814a0fb252dc33504f2134426b84f102c2296c3444ac58c361dc2559c5e90c6e29f2558cee71cfa3a3244bc5e7112d2ab61e084629557086c83d4a999d9e27fc3dc85bd1dbd299e1e3920094b738cc1844a458cbe1e3c76f87b70f561e52502c5ff0d0927fe33186850f722c8c3db49cb88e23f8a477cedf0ec212ea44cc1330061225e2d6860e907b14540bd8e348aeb179c2ba4795a00a19c235cc47723961342327c1e123bd18b62cd85848b7717b412345878bf6161a28bc501136512ae74d86a90b762ffa1eececd1e050c1673f8fa484fb038c064412f8c3e156c73082a681fb0c1407e89d1025e18b485884ab0d3e0bdc6818305113203f413e81730a2e2bbc321821f06220cb414790630cd617b4873864f064a23bc1ee8eb88c9f20f45398ab115661e542f08a048c5b226418280fd050e145e0b98f4489572264182821f01fa05cc19d8310860b484444c84ab060a09f458180fd09ca0a7c44b8b3489570c140978fb2860b12ac097889901fa145c18b84e5053e0c1228bc51713961ae409790b105ee1a7c19f8de88a2f03f428b864f054204bc31649cb81fa11c409788990cae1ec431649438512486a3d8c11b0bee19ac10d8ebd04d23e9c7718243048e1ec4739901904b91ec608d85f70cd618dc0df863505160f72255c12f04fa0c5c53943398be6086c13486130c1e091c2d8858c825f03f40978a19113104be44c80fd24620ce409784ab24a2190c13e8a450f622cec59e8ee70bc20ccc3d587a51d521d3c7138b3723423a142cc85ff1f6e250a097c12f06711ae61988af0825f03f444c84ab0c9e145c34a85ed0a2e193c238821b04d23bf41238ee3048602dc8dc81c3037a06040c489ff1c6a3a6478b83dd04ba04440978e47224e16bc1c7858e8957226407e8a19113203f491884ab0673296c19c44ab8d723c1c07e866b0cae11c47d4827d148a226434f89cb06da12ac10d85ed04d229041238dd7030e0d3c6d344ab8cae12ac6fe8e031be644e4164849c94bb086c8e94a5b8636489a522cb0306362daa521c5ed1c3a0cf410d82691da6146480c824687bf41fc1bf83bd0c210f762eb83dd07be439c0184a1989ca40e24a1c31b161915de8f48576913303f44a1889913a313944e886230ab122664a180fd09a62262502c4f11f3127fe238851709b1274627289d10c4215624e8c17309ca0c4c4e6c5d709ad25660b98e349287250c50280fd148a0c8c3948a6692870c5c4a18a450e5203f2494c03f007a0ab2476c4e50a29237634b86788e5318e427285588e4f146434a46b981fa387428b92108b8f054c8ea4339894a2f7207ec0fd0d721c9c39485c7067223b446e816123ea1d8c3a085f7043e0f243bc8f2d12b20ccc3b287bd0ec21cf423489290c7e198474285bd22c924a61408ac491bb171c35c87270bee03f410f892911ba0a7a494c8ed0d72297439348dd830243aa2e3c7270d7203f410f85f721ce046c19c863f0cfe418c1898311051e0cb449485c711ba1dda4c1c2bd0246126a46ec21f0cda09a475c8ee31d5626522e3c92901fa1ae4393821f0626418c13e88dd0c46087c2fb90e70236225c2e38bee925303f435c8727043e0c4419683130c5209cc31183390e5217dc13e8b5d15961d9c5b4886f14fa154c5b347278e4e24a4474c32312851c9e4df86b9067218fc33f80fd04fa0a0431c85590e521c9c0b0817f055238f44ac898304160ccc3bb91f505fa13c428089950eca055c4d987bd09321a1c1cb89cc907717ec17c47779e721a22394cfc701f91c9e7ce80fc8d7326fc476827d09de0ce433f869f1a6618fc07e86b91132087c41c8ee715620bac8f58df28d7326fc476827d09de0ce433f869f1a6618fc07e86b9043e20ea35cc0fd050209f427783390cfe1a7c4df863f1f8e1ae47688f6b1e26058439486888b8f0a3c314821f0cda09a475c82471d5629f480c877704b90ce64e983390b8e03f22acc5e90cf90ce6476855920b609f427780fd0e4e0ce417b90b119f62264577821f0c8620ee41c8ee713a120e623486630f561e9476f875d04e63f348fa433986722262393cbf1064a2a822acc8ed01fa1c9c2ac8c050bc20c9c3388a470f4a3cac3ae816123e91c9e07e828124962fca2e3c6970e55156691f80fd81fa25ba2abc5f321a1)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c2eb84d8867b2da425480fd067a1a4c1bb87888d272da45a846438bd61c7219ec33d16d218ec3218fdb1551190e5b484a901fa186c1bb8692867b2da425480fd156a18ec321833d15520ddc74b879904f212945924799894a2b8a19ec63b067a276a321c33706762bd460385550c860ddc11284d3248a2fec0b084ab0f3246842cc909710722db25b4cab50c762e141968b6b044a134c9228161171e12ac5b44b8f97ea1a1c19387b714721aa4773865116bd2dae31d8b6b12e12e165b5863b1fb625c25b5c31b15692da63db868713a92d9e2858e8096a318ec4ed4b4b8bfe140c3424ab58c7218ec4ec4aa995ea09e459f4aa18c7226b254dc23107dd16a664085a895331ea48418fd4951f137c28a46179d0e3efc34487650c2e2f72544c107013605d2525c3c1226128ce175865c944b14047524a1b8c7e1a123c7c2750f1d286627b868b0f361eda506c649211527ce71f875e93e3184430a85e90d3d260e0f68eda91b7065c5ec90ee916735ec23d8dd690f73d1c2cd8f5290df1c5454a4119829a03ec08c4715967a21bc45082b105ee0ba43c986431a0a340443d8275064a0c8c5a18915122e29448d58c0108d247747da87150ec212945f688b316ea13a46f948b3a3ea1ea40b084f11e8a38bc3148633065a260a450c3770d3d21ee4378abf109e21343c98a6d05620bdc1748643095203f41bb91ab1a022aa419389f91be6087c2748a79107320e4773486f967a0ac417b82e906ee13ac6f94449879e11242004057874e015a00bc0170dde059a407d1cf1de23d9a3cfc0f90d6d1e4e0e9875b84f226ba097c631025d1c763368eb88e2719ac75e470f8cd63942384c4f71ead1ab603390588b0f19142c346998bd61ab2144c2892391143634c850c8dcb393c040804d086d1aae02490648cf30b8c38442c18b360b047a346658eb63d1a286c4dd0a1a19d430d90808a1b14342e790810c4e13422f7c69909d63d2226ac5ef23d111e61b6843d22ed111e34d8e96887f143c223427984f22cf215dc141087d09e618d827903a60ddc74b91f9167a09e42f48697057510fe07c8fdc84f32cf40e982e905620c5c18d8319087e2afc48a891714a217b413c8c010cf2135213cc32f05d2074c32182790cca11a423c8c0d0aa647748ca879903a212948d08f4717da16647c58c1288f304f42cc85ad08f2468233cc1d30a1212945f6443f86ee13ac33c863905ee37ca0e9c43f0612074a0c7c161031d074e59e81d288db09a412e41d3887e074c184c5e90d3a0aee275867a83a711b418483350c86074c74285ff0d0e3b3c13c82e90d562eec5d785011746194c1cb8fb70b2e16640e882bb23411aae32184f709f62ecc5d08653072e165c0e88b6705771c4c15d4309887e074c76784f106121a743c94309967a11b41ec843f09ca074c76784f1066a190c74285c3061111b60e983350c863a142ff898e887f0c6c236843f066a190c0e98e850bfe16f43438ecf04f2199417486e50d56271c2348501232a0c6451981d11d4e292a355c279066a074c76786870c863a142de85ff087e11b437286ab089e16dc4ef85ed0c86086c1348243231649540d8859923421e7c3cc877923ba15a45fc46e5971e2e145cc865310dd1aae0e98ecf1e2611b618d846d09be2cf421f446d887e0c5c0e98ecf09e20cd43218e850bfe170c18485cf07b22a1423686ab0632286a355c8a1114613561348f61239911b66a580fc86131354184443f863626b2160c75b19f50af6134918a83a71ee438b833504f2190c17482bb03a20c6421f8bf10e9e074c2548317234203f42cc84eb053e0af430d863913e2166c2c889f2857b2fc40e984a9057a03f20e9c6ab17e2074c15ec4eb0ab1074e5f886ab15d61ee438b833504f2190c17482bb03a20af43db8319087e0b0474d874f0ab2139450f880f144228345ee84f7079212fc3c0846f08da059450e91a10b32051c0938f8b0dbe074c51246ab863210fc5f88639062e27b22b5cbaf094e2e8221fcbf10ad640e42758b3d0c861ee43a7856b17e240e42fb8fb109d621ec50c8717066a09e433282e923420aec2cc81d111b610fc5dc85531e8e3b7c5dd846b1f162e8a21fc7b90e9e2fc42b58a19207213ac2fb8fb10c8621ec3dd917d05d246842cc8717066a09e415d81d111b607cc15e8147076a0a4411682c10f7a1aac3db871d0ef2199427b84a7153234cc236846f02ca049c37286df0dc61c0c3878feb11663d1c21f8b511f162d2a459c1f3116637a246dcbb1175e3d1c2538bb31f162e8243dc13d0b32181c32e82e311b515ae3dc874f0e2e1edc19a864304f215ac17491a1057616640e88a8910f60c5c3b391dd094a154c54d8f8b156921ee54487b90e9e468438b833504f2190c17482bb03a216645f8887b09d60c5c5468a8b1e8e129c5b4487b8f721c5c19a82790c860ba415d81d117e217dc3a7867b0cfa186c34e887a95132fc414f84eb062e2cf449e456b8f721d3c38b83350c8609e417491a1057616640e8856b151e2a2418b84a515463d1c5b54a89862e2a22547c56b17e20a7c2758317151212a4550456b866a0ba415882f717e219fc272856a90f746842cc8591167a0ba443d8f47062e2a3a43dc317151915ae180887a887f17742b59107032a10fa6f4c1d30b4d2fc618d87b9063219fc18083350e2e) (ReplayFast.packedGroup 6 0x25ca2e4c74309e20c3c19e859b1671141e19e845b16960c3c5b28f670f4a389c3ae85070c5a285434385c117fe05842e48fd311330c6c4b945c9861e2d9419e845b16963d9c3d687790e8613dc07e85010a06141c2788899132240f42e48599172a25fa44cc61b067a0c3c22d8b4b16ca48d431f8f670f561d3c3d687790e8613dc07e85030a0e13c43118ad30fae387c81e83950b322e548e7865d12f606c417185eb08b213a458691d111324862316c30f0c7e2d9419e8f670f561d3c2838623065a475c19e845b16960c3c5b28f670f56141c196862d06621d0c27b80fd0a0613c44cc89730b923f4c571898696cb0c3c3a18b4b0a02140c28384f1067a18e44ce89bb0f66277c2cd8b3916a30cc47e389769673188430d8b38969718e44e3850715e33f1c568c31b12d91dae56881d31615141e22d830f0c7e0cf428389570666074c4b68af1124e09a48db81b10ed63a143dd87791faa2d944c0476b861e116c3a184f10bf61daa578c639064e271a3b5c5ff1386264c569876a8a0f0c3c22d874309ee03f4280850309e20cf431c8af112c225444aa8f6715a61eb44ae87790b92141a578c30f0e86140428184f1067a18e4578899d13762b4c4ef859b09592bc6199833d061e074c22d87430a063d9c50a87a50b821d745ff816115e23e744b34af1867a116c1878f670f4a1d7450a85c117fe05842ed8ea90e8613dc07e85010c462bc47b5896a95e32ef47ce89728a0f3cf44a744ad866643548d043eb9de23b9a15fcee70f4a389c3d587170f5a1d0431f833305d23a1425284ad0b8217fc1f583ef0a0e036415f4a158c7e2bc4742445b942a116c4d24a15867a2a842ed874309f613f42788a15131e26847548ad31351116e550845b16962d444be89a318033a744c74b5196a21f6c3ee91ab12d12d4618d8aa0969728545a8874309e20c3c19e86210c36287c56989a90b362ce67f98381092d287e4d18501134128561988a1488b718e44d6831b0c3e285422d85ff0bd625a44c783cf0e3928561998b3888b70cf42ed874309e2188426d830f0c7e2d2c1938e850f761de422d8a1f0a0628525a5c74309e2172631d85c8955307dc8e74a9b82c23daa502d21d1c7e2d2a4cbc13905bd1dce3b98f3c8e872814554863915361d0c60087b71d361ea4781899d132e262a600cc010e85301e3db8e9b17f63e92600ca05061e18fc344863906663f1c4b049978c3e18744cb4bfb82c23e723a1ca050e8618e44bb4a9b940a1d0c31c8977140a18e44e3830f15362aa407e8bf98c422732502c33d061e281431f85db0e863e6419683331fb625325f6caf11d952816187874315362aa407e8621140a2fb45fd830f067a176c31f8bf9065a3e625fdc9cd12e50e461c8843297f33b2c31687b8940b28145f6caa9061e18fc7af87431f8e25b2502c30f067a176c3a18a9b155203f431f8fc71f3218fc3118621065a475c5b3879712ce389c50249cd89be1df60b989cd248918b63a7877d061e0cf4311861b0c5a46f47a34bbd8a1e2b4a3a1c31b0c724814554865106360cf43a18bb18c72262a3a1c36d0bba17b430f861d235e09a43a14aa995420c6c4b48639135a0c3c31f833d0bb63e641998aa88b17162c0ed4a9b95360c3c31f833d0c72187c5d883330ebe12a43db89ad12d21aa42ed8ee7064e296c4be8923238a268a5d8ca9b061e12a459cc96915533f1c4a94a9b861e18e418d84a91359275e199875e932f08948c045c9879e11642f5843309d20b5476145318e820f1c54d85308a33172454d430f97f625d428c8997061e0cf45548f670f4a1d7411289ab0c3e18748c0922d24891e6671487651f7d14664e28bfb09a625d2187c9e3132e0c6c3cc8975061e27140b986210a320f644cd451989b214644cd479997621e6491f8b388f3326ac4ba833d132e176c7b387ad0e8211e4187898913ae2712187cbfb17da2ec419e89970bb6188c30d830f0f322ce45fc8fa2861f0f2c5de8b1d09ea0c3c7b381611f092fee18d899697f313c41ee4bed933626ac4cb8bed06762fc618d897497db2ec44e7913317b3128c4dc4bb1932e0cf430d869b21021a4474884f10d3626ac4cd89c51e061d8c3bc832714ba24ba22dc4e908b52e6634d9080971f01e45c5c07d033911f6234836d08f92e1607c81411fbd16a61e484690bba0db4330855315321ea43b187610ef21d042e5873d172a0fbc1f585fb08fa07e41d980d9029a16a25b5c6210c36125a5b4c4a317d12d463108b66956b191c7844aa9867a18e44f085db1c6e266a4ebc6211ee5265e31c89e0860b0c14338498588d2176c849479988d213d4849468588d2489219ec63b13ae18ec4d38b3d155218fc55a833d0c76188c30f861b246a2dac11286851dce3f1c8e18313235605bc0b58985132e0c9c3cc4997864e28e24c2c22d237e1e640188b5f07a23a22342c63b156a0cf45548685132e2614569c6212121265e31d8ab5155218fc5698f55132d2b4e5548b6b0f4a389c112863f15a617fc742832d1cd52b4e31d84d317151a163d28e270f561d3c31f862309e23d7c25286850d1217fc19691d716a20ccc5694b518a1e142c5ea4ae382c220e2554c33d16a212a407e8aa906ee3d6a554c4a901fa2d44288863b130b12944da4839a3ea39fc77347999eaa265c4c2900b12551a4e311862102e6)) (q (ReplayFast.packedGroup 6 0x18c416e8251202d2fe68558c9697d7082413481c88d27174c2e68692970f15842af8b8697b7346468683e9185d2f062e6861f1e9d2ef662d847b19c12ec62e6861f030e19f25cdc18708012e668b88d3c97230ddc5e843eb8aba157c1f54b8782e23b225b3cbad16fa13fc5db4b658c4a18c412a825305b52d2e0818f1e9673091c0c18b29a1f6327c1a58c9a962708240e44b099a060d346574ae7997e15946884ae38ba6156c2e6855f077a2b86203837c95bf041c87a4ad395a6273a55dc3c10cb12ae655e8ab90b362aea56bc5d10c1d2b4e07e8bc0954303f44e74a679b6214bc70a4a1b877e457250ac9431c7111ae2359006939b384c6b784131c1526de6b684191c11266670b8e0f082635ca4c0cecb12e52426029804d079e3b12326c5ff1435108e32692348733173c211860c805b00b41cc49078c920ccc77d48d7809e014c25048a782063e3a452c1571f850be613a82e52329085e2fd82170bca0be22c2c6871d261612400c3b907391e362cc864a8ee719ac92484d88e871914346470f88d23b7a349c0b5081119662ae855b0b6918e67738ef11fa9187610681c887a30f4432145c9840a3ff22c8c219055a0aa41058f828a23025401845078cd6487a27ccb3d1806128c5f5445b843200fc01e82aa88072e0427c43ef843201c401f803d00de3d3219ec95104f2259a187c59112d508661878219094a0fba118c27912c1086611883ef061e08642238b3c8433100c4aa861b0c720c3c11883ef080608642888ea30d2213c419e8279095203f47488b991612261422d421987de08641bb85068b2309e44aa45078a0e0fba2c7c96d04f2255a288cae71d4609e4594445b95c23a8c13c8b20801300240da44158092260a201c30f07de100c07e821906ee1e241184403861e12a41f7caa107de0c6c4b443efa47e08c610c8231135d0fae1dd839a871f17b47d6423188b60e3c1188219067a3d9c3d68779172a26321c7c639071e08644f28225063625e21c7c2190c3e18748c0899f067a116c2ed830f043208c430f861d23020fac59e84590bd6188c4e488010ffe3d9c1e583dd0f5a1e9427891710ef21d748e7856717fe06c41b48161062625e413c896309d215248e884010806060c1c743eb8c3e1c3a1c7d22f1d290afe1f58b9484630cf422d838f0b920c3c10c8511057e0a444d785db0cbe16942d185990aa611a41b68ee7094a20e43d687ab0f4a1de43a0873d0eba3f5432c917f1fa211f491487a902020364043814d07de045446b86d71f6e1b0c45380a9082a08c453345118b4a166c2d1829116de24244838bcb07df0db423485db1dce20e43d687ab0ef21d0439e865922fe3f4423e810101b20534794438f867a0c3c2cd8219071e2f2c59e833d061e166c10c838f17fa18841f78b6717350fbe22d833d061e166c10c85c9071e2dbc1f78bca871f0e3c288858f0b32086418785911f6e12945ed4591871e14442c7845b0b920afc10c83ef1721163e2c8850b0b1d16465fc861b0b3248d42c8845b0b920afc10c830f0c420fbc5b388a5162609e48c98ad68b1f116c2e482bf04320c3c28484a507de2e1a288c38f0b3208641878621176e2734288438f843218e42838bb70d3e0c3c2e482191782186c2cc858f071e129c5d6462d86362c7a1c7c5991f6e0e3c31685ed1456134c31dc319163d18b6306860f01e6118a2e4c219135e0c3c2cc85c9212e2cf22e4c2190c72228228cc377135d144658f8793207a2b7a283cb3d061d136e26f8bd288b7086431c89e487df0cf41b683e30bb60864187863b0c7222847b387ad0e82490423c80fd08b6137c1f7445b8c760cf42ed830f1ece1eb43a0924108760f8c1b6847901fa086431c88a107de136c22d854c89b70cf410c85db09e20f744e4445b867a0c3c7b387ad094a086431c88a1087a03f41b685db0cbe18ec14886210c3614dc22d849705aa381420a831b0111116e206917107ba2f6a1f7c40d1c060b541be837f1c1a00a403c8413019235c215fc2bf0432263215fc97d057e2ec41f7833d0bb60c3c70e84f107ba12944bd851b12fd0afe15f830f12ca09e44a743ef861e2cf410c830f0c36116c1f784a516ad116e1bb9080857f18e44c58219057e26321f7c51106ee1a4215fc33b12fa3e2419e85db061e468c27884a512fe260489983dd12f50866283874309e218e415f82190d2625da10cc2bf061e141c22d874309e218fc19e86390c42074c19889610a3208644ce8d4b0bfe03f474284db0f76262c3bc83ee84330cc410c8519857e0c3c283845b0e860cf431c862113be17244cc42198e8613c43108639057e424410c89ba857f0c6c15f43efa46e2e5215fc30f08b6141c3a184f10c420afc26d8b3c857f0c3c19e874309e2116c28383ef1ece1eb43bc85db096e14641b68f3d172a3f542cc85a30b4a00dc15f84a50c5a1d0c27886210ee640f484889508ee725547e3896a8a33141c3a184f10d2625921f7c74309e2141c310830f08b613f407e84db0bfe18fc330833d05223d9c3d687a51c4e3a14044833312ca3f1c4a742bf89520afa10cc45b094a0c3a0d1c7730d0d02263a087790bb6154c1b683c70f1a2e547ea83ef034614642d28089036a1bfc10c45838b36160a4ccc4f1136e1a1c3dd87791e7a1294254899912fd26de25289b69333136c07e462d8d26) (ReplayFast.packedGroup 6 0x33425a9cc990b0232b2569c3e306f92ae603e8d62952b176c8b48f668c5b32e48868ccc89f315742b090a085eb34342b28cba816302c427c82a30b9a18b417a4a4d909a0c9c18d8d4a905311ec62b4665985a11ec60d462d8c5a0a8c318855b0ac2187c17b869f02364044058862d0d3e0a8c17b85cd0c3e19f40ad829d031247b471486648c5b02c4316869d1a0118b605884f90546173417ac60f23da056c6b9855b0aba30345e240b185460bd47f880b085eb13e403b820f19d60d3c6568cfb1c9102c627c8d15152a02c42ae82a30ac207a427c8a4d0baa173487382f502b6319c23d8bd1145618b217ac82905e929362ea804d08d920a62e685d521ce0204138918b1962090a058ca9509f20a8c526815b05ea00f42b0855b039202c40408829122d02c601e80651456047468180b11c15293627c85610ab607245268d14952b0a8c318855b0ac2187c08d81c91ff92936318861f055a3f94633847b1529292673b8c5490fb2fe465648298baa1734193831b105221f47078e23049120a62ea86310b9a0c4c0be8828945717543188c0289f3157415182130ab63fc42da42a389f20a8a31dc5cd0c3e19f2151c2a314922b4c515863b1f8e0c645a0463b967a3f1c31d4a2b823628aa27cc4f90546046c5898a4d0d3a181c5698ab91457293c2548a2a9573330c2ad8b531572302c0d98abc95732b4c2ad8ab909522f1255cc1b315712d4e66186310b9a187c81b82ad0472062461b4ab989522a52526c4f90546173430f867509da29342af855b06fa2b4c2e682a3023615747d88d1715722f145e78bcb14562d4c54a4ab98aba2ae41b68b7314262dbc53c8b538c8241e255cc55b0952302a526cbc10545292634e85cd0c3e123c5a98612891f17343078613091e276e1098aba8423084432c44f98546276c27c8bb11c661a743058a49205e2b4a524c11b16261754318855b0aba187c0c0818906260ab455c8a4906462932719c5cd0c3e19da27cc2a313b6173430f84f91c07182c33b44f98546156c2af84f906fa30562e985cd1d5d13e62e9855b0b9a157420284f9182a2db227cc2a30236276c589855b0aba13e47e38a49149a15946b7c239185929265248319167d2c4e2ad85611625276e15189db1c0638a42ae82a3023629342ad85cd0ac240dc6b74e298aba046c526855b0abe13b460a8c0d06fa0db467082371859380e2e682a30c3e166430889db1c0619f26b7cab9039a35ba701c55b0aba157c1fe8c15030e30341be836d1a0b33845b3c34f1945276e2ad89da8ccb046c2ad8a490cca32cc423c2371845199608d855b149208e41198c2689f332f461183e919710efe1198c9a85470a8c33283bf09f235021dfc2a31a0a211c2ad8561042642bc55d83bf16ce3f9c3038e031ae62f42701c6310c3e06247258e0296cf084c55d85cd0c2619965c8869e8547341442384f90cca156c2ae82a3042642bc2da806b1c450a8e312862f0c6217342ae855f0c3e38a403f8069041e0a8c308860f0d3e2284227853907361dcc24b8b671a7138a60ad85d50c620bfc18d8e2310fa05f41894e238076175431882a30626383c059811d1d1d0efe2ad855d04260efa332c6651a0a00ec27c86310ab617342b0861f064a0c6c1938d4b055a3f9c307861119d61a7c2a2834f1959352e2e986310b9a29b4427917b13f119964238d0509f2084c17186310ab617342ae85610c3e42bc55d82ad03623f9c30988a1178a2f2c3328bce9a0b15842ad88471f8e352c1788d051c2b0e3c0e44d059f8e37a46828e0f86360c9c5054e0b986e330c11c8a510636282a1dfc3bf0b6938162ad855f1ac60df42748ae29c0731442a78ad29bd317542e682489ae739e46344d4b908e17542e6857b0492352a332c665239d35be0d98cbe9a0715842af806d1e7520a61248829104e45e25ccc2470391211e4238b99091e22844d74b99908e13e45cc8cad0c0e32ba5ccc34d19fe181c68148478c3e211c3188b99054e09a47e38d4b93ce3416528831916852e662e9862f0b9a352c3098d051ade150429d8f0109a245d45cc4d6f8c4a175431882df02aa0674071825c9a971a7c2e688470baa090c30f8631054e3f1c4f38b909a6701dc03d819c9a4301e403b86589a0b156c2e6855d0c26183c1e082070b692fae6738cbf046a30ca59cc1f703f632ca423c4f9167240547c685cd108d2ce62ad856117d618c430f82a909f217542ad85cd0ac2341459c861c9a0b33fc1a58cea908f183c34f8847195a33ee2e6860f0a8a1842658c03f0baa173412381c301da0202640c55b0ac200fc1048ed703913046658856519992ffe2e68bfe89f313e4608855b1816166467d90a2982315746828c1109f2320482f4d058b36278a60ad10b16e5304e2cc85cd1902183a27cc5990b9a157427c860f182a304a526ca4f0b362932609c5990b9a13e45ffc60f0ab633ea27ccbff1a0234142ae8c130b32173430680f3041e17542ad8325063613e455c82c91cd625cc2cd8b40975b0ef46b144f9990a16642e6860d0c4a18bc318855b0aba187c1928ab905e624a40408ee507721274690848509f22eb2682c5991a022ffc2ad82d3064e2922680c55b190233ee4508bc49903157460ac8a11819304e485859b122530365e5859b179d300e8bc831297ff156c2ae8c0d1826166c60a4bfd8c4a))) (q (q (ReplayFast.packedGroup 6 0xee425a459d81be037467085f9194515460628c790dbe03e431286310c56157430f90a51e4e12d68168d0c88cf31e42ae855f07420b9c4ed8d15075234341ce847f0f050b9e2ad855d0969031606282e719c10996066913a818b055c1598ccd009200d42ea855d0abe09940f7825d027604d4012855108ce01e406280e301ce0e6c6518d0f1a1a052485944678566055c2ea826504ba04ec09a80250aa233340f78049006a156c2ae859d1946052435883a108cd16760ab82b30baa099412e8135004a032409d8551199a07bc02480350c4a06742878e21029a10a435883b11a1d154631280cb01be0324687842b0852388225ad12321ad0b9e0ab91ed056733340248707006a18942ad85cd0ac20ac4159804f0592055c17386951a2e12d468a83b503e607540d08cb9007e082c0e4811b0d3e3b9468786111fce053461680d90d6112d668b85d50c0e096a173c14d059234241588707006a156c2b0853105ce34541da801b03aa068465c803f0af6082c0e48f63096a311406880cd0aa112d6027855d0abe2b7c646830312e61604686843109220e7a173c4b502ae013c15880490e0e0b9c109855b0ac200fc0408abb0742343c35880d901be15466168fe719c114c60f781f319c22bd468a44b582ae013c03c84b503da07bc65c8c8119c112d606580790092156c2ae86b108cf0ed48918d1485cf454465c42b385621b7c15942b7859a0ac4159d0ef18f1006e02481f30d61003e0248047199a0b3463c400582a22b24002801b03e201242ad856103ae2c4c7f3822d185a00cc35886a51a461aec0ea800f0151075e0248cb921b206847a14005800a0ac415a88a718f1006e68b86070c16435a002c00519460b8c17782e7056a31e415b82b318be32e414c81a10c62187c155814b219607c40e88049182e154456482e91a2e006c35886b50d4a018c4c186fd0e961aec396862d03ae181c2ef8d150b0234342ce83b91a1e14bc25a8a6b155e1d64222846706ee14c430c459d8aba157c1ce847f0922344c295875880370ed43038d14800b0b8c17782e7056a31e462f8cb9053206840a590cb03e207440248abf0036007c07b8155149a045436886d70d761c040eb862d1592001475f8e430b3a3452177c6310c3e0aa480a42e798be052c86581f103a2012465c81a10532075438386bb0dfa1c6431682ef15922bd435285a31a2900160778ac905ce0012526ca4d15eb181c68b471b8742084486b40059a1e07c402482ef0e321c6c35d81d5000a068475f8cb921ae0e9401f82091c9e3432173c0ef03e2012415a82e7157e31e400d801f01ee040c62f90cb022a1b5c75f83a11d62435a564c34b19c229b462280d310ce343a55fc2b1056a3dfc63c4a6d84aa0d046844a4d8cb634524fcc5d30b9a2e6c07048678c16345a413c14902291ffe27c820319e611b61a88ce0865f08e47f542a3819e036c620424f840e2aea097cc730206316a058c24f025e0a8c058884d040627e2058c46d065a17541318867049e209c0588631065e1ffc4a5831505ca2b7c63a82b91991219e2ea8ed4849f11b419682a30baa15741278e4704b609a4589424f816218c430f82ab104e11b419682a30baa093c028820304be245418a832e849f02c4318861f0556209c236832d0baa096c131804d122a093c197c32f12f104be08d8867104e11b419680b10baa18c42ad8561061a2cfc505812f039a2f2c536412f8baa18c430f812f054e2c4c12d486788da0cbc413c2a3104e2b2457f4827904e219c3038e3290cf219c23680b1068233fa433c2a30aba2be42ad8afd15e9209e151855d15f2156c57a846d0162209c57e8cff068e33aa413c46d065a0a8c2ea884d04b511b641382a308da219443385cd0c3e19dc55f8afe904f2d0c151846d10ce156c05886310ac2187c5268aff023618741538826949b1664151855b15ea203c0d8860714992d0e151855d08da2be42ad8af516862bf62cd8afc96870a8c2368b4315fe046c0588cff054611b443386310c3e209c1a58bc5054d2d0e151846d159321944338abf863628ac5644abda1ee3282526c2a30162175431885cd0c3e090c1538a010652297a101c55d0ac2080c0f448bd917a327a4fcc0b10546478467f8c1317fd245601e85610abe026c082803090df22845e7484f90de2af2426c55d0ac2081c0f4445b8c62156c2b0861f08b60a9c1548fe7169511b6058855b08da213400f80671e16213c0908294909b11b4413c9150236209c42689f9063228ac536482786460c5c4138a2b141524565268915157e0c5c5158b42949b0c945264a5198e2320c2c08c7a88db0a8c2ae861f016218c41538e470baa156c2b08a5100d2013423681c894a302c4318861f055217545e8831314a2383c711838e94a318c42ea8bd106260a8c2ae861f01620a9c7238a511686046c5898bee94a32f4405886310c3e0aa415385cd0632294408d867d162606145944a51816218c422d861f20e63a3c151855d054e391c15485d50b9a29440598f1f048e09544538cf119960ad463b48bd917a32625e8c0b10c62116c30f82a9020a3a3c151855d054e391c04d82a30baa45e419f826297970b940d98cb4978b2c4c6754bc18ab6157c90b837c96df2dbc68c4b5396a63292058c0b1054641246b14b89876a3ffa5b9c55b0abe2e225b7cd290b02) (ReplayFast.packedGroup 6 0x15cc1f18179191e0ecc069923b088116762a885730ba602f421a8618868f156c16a8d1881df00142fc86bd175a03bc0c181850b3903be5c98bad1a520ea41c080bd0baa318c07783470eb2098c10182b1059a31f480686df1a461d323acc0bd0baa097a1a3cd0b0ba60e0405e843519f21d641a38ce48eb333e46318d290c62156c2ae861f05de32f41558299150229fc2cd8a8281df318c2e980bd086a18c42ae861f0eb209445b780ef19f20bbc65e82ab05322a02077c0ef0ab6157c1be8d2509d239223acc0351a52011405e8ce521c207f40a686b50d821d362ad855f06fa34941f183ff22aa30c238cc1410f3d1c1e0aa819c8dfb0e9c8c646bd975a329a32cc2cd09f117e600285f91952034c2ad855f06fa0f8c1ff901b184117e62fc80048c5b121463f45f98ba60e0405e843b086a156c2af85f906fa18662ce817b030a0f8c2748c151ac601f403f862d0c32469460d462d8baa1e1c75946198ab615840e4861f0c620ab42ea83130b460a6c8d28c228bf3174c2ea86310ab6158430f8179030e2ec40c1831318ca15cc7ac90130ab615840e68cbf0536168e5318a85064227aa2cec5d30ab617342af8ae08ae7156c2af837c8aa3156c16a4531856a215a288c53d1a5512d66968d1b090e31fa173cb7f0ae50b6669384131a390abe16c8481090631ea133c04f020e099a062c5451a69025620b84191a31003e80e80a8800b34440028c5f030a328c0a7800518be06146518189185a05fc646800f21ca348c37980d5012a149c0cb4095800a317c06282e708fe0abc0a981030922343402583a71a2205fc0c28189191a328c616814f0066035400790e5026a1b043ab86b5000e14bc6878d17012a33cc86382cd0c0a3be2236c0d51dd10e86312862f073b013c029849c869301a4035865885cf001462f85c7055f31e4688800518be05fc0c28c8d055e328a15bc04d1c610abe0a180ff000a317c0c48c2d010e003c87286c10d7a1b8437f86e9024a059c1588317069a1ffc6798ccd218e3fac65c41b582063a3a062cd11018a344c0028c5f0a5606d2062c00518be05fc0c28189191a328c616814f018908de0268914846b15742af8800836b061465140c5a16a003e1168239046e32e45898ce0800f12bc59e84b2800b00140078cf3022607ec0fb8ce105de32e2002c0051a1e003c679814b000e31e407c82af022a1b5c062870101be0b9c6708ccd17fa080a062c0f9008e343c0078cf3029600d42ae855f0da21b5c36e8ebf0742435c1d28d0d073a11fc09482b1056a21346664007800a343c0078cf3029600d402783b1018a1b5c15b8007188a011435886fd046a32e414c9119022a323407b8013036a35bc133c5610abe00ec2884235800a343c15b83b1001e001c62281130c62187c154800f02260bbc670804519e6052c01a855b0ac207341168266800f031436b804f001e33cc0a58007197200fc56f8c8d01f60a5c08a4007818a1b5c1a48ce1000a343c15b83b1009e003c679814b006a0a6488c8115191a001c0098adf0d6200ec37e8c2d046a06d21a4c04f001e33cc0a5811305de32e414c9119022a323407b8adf00de2d9409a42b7801e33cc06f80d319c229b462240c5800a343c38080c501be034c1738ce1188a094c66640c5800a343c1d8800f19e6052c01a85cd1d7e012c02480451a1a333462280c50776094c30840c5806a001468783b1001e33cc0a58ebf008a31140258d0d0e9a15742af839b081a10c46898529088500160078cf3000a328c23680051946003c67982b7018a311215bc34904aa3422062c0051946031464680fb001e33cc0a582af022a1b4436480cf220900160078cf301e212d40028ccd04062ff40aa82b7033912d6670800f069633ca157c00f052e33ca062c0c5055e328a062c00f19e60d241a88d0919c209440028ccc812b07fc0fd80c4801f003c04a8d0488cf10341c443eb810a02a204ac2af01290ade2a28d16801f219c0074095812a3232062cce10c12345204ac14d01f60314369809483af053408a4095822a0a442bd829b1971003e04a8ce116ce025467080c50dfa003c66682e71a46075c61681871a21075e0eb90e3191a0abe0bd8d1083af156c2b0822d046a403c65c4095818a1bf40078ccd05ce348c0eb8c45012a30b404280a9045a2c4c1f58cb8812b15842ad8fe71972075c107800f199a031437e86d302261754318861f055a0a6c775822d056e025464680fb022a050463c82af04c50ade2e985cd01d610040c08187191a328c07d882685670a6c08a41d7801e333406286fd05ce119c15982b71946052465c81ed04aa34240eb82b1057231e40ab91ec88cf013410780c51a46156c2b0803f0af607247f38291045a30b481890e30282323456f8c78856f031437e800f199a32e415b8c2d07d708e477542b7856e27e2173cd0f0ab6158406f80d301b203746708c45185a328c7f389f919720ade1168eea801f0acc687800f01be034c670825318890ace1d082e6801f0acc27c82cd18f2050400782b1006a3afc37190ee8567156c2b082b30dc61b3c15b8ce104a6311489d80c3185a10342098fe71a1a32e41f581f91a290ade27c82c706863422062c6df018a0ace15b84f8818b1b7c01a8ccd00920acc0628c79028214c423386b1096a167468744b5818a31e407c85510dbe)) (q (ReplayFast.packedGroup 6 0x434a22dc0050ab60b5404a8005015a2dcc69480dd218a053c5c48d1f0096116c61b80330ded116e00280ad04b3156c2af90ce83f70014056855b0abe07ec12c845b219e30da2a8c0fb0d6d116e00280ad03f6096404a8b730ab6157c1be83ff186230a432d852f09d2273a0fdc6250baa18c42ad85cd0aba15840f581fb03fa07fc0fc81f319ba32d466481cb03920bbc028825308b643fa0fdc1eb0ab615742b08cff03f607c40fb8ceb19ae330c02881e904a6072c1778bfd08b705fc22d425984b200140568b73171215446948cff012a035401980050ab6157c1be82d507c6347c02586fd0e9611122a8c005015a2dcc3168cf904b2025406a8033029e2e242a88cf5207e1d2c2b9474d98c605fc648462d84b20294002865b1c0a273a12cc095000a02b45b990c50c5a4304861852701aa00cc312814f17120104317855d0a5e33e432d81ff068e13243cf8d19009640fc35880630d821b4c39687b509461d346b18c4900d601fc56f8259093a2dbc5f347b58ba640d42588c7d08fe013c56f84350a3d1e7e2a88004868f025400280ad16e603548788347010e00cc2ad855f207e1b0442b462d812a0354019814f000a02b45b9855b0abe0df416a83e302fe43c404380ab0d8218b481f852f1a3118b629784068bf3084c76045df8aba15848638ef9197607a424282cd18dd168e61190c71851101e0ff81f919f2431c65e41b5809e06d2056c0050ab6157c89f8005175a02b2061c0db01aa309a056c095000a3fdc5c48983122a101c38680c3015a30fc2d1814f006e07e40318723189215ce2ad855f06fa0f8c22240ad812a053c04a81930bbe153c2a4800513062454203870d0ae62e247fb80410c4a174c31787b50bf23be402884f9170e358c16683b7086a127405645f9800a260c48a85f9008a02547fb86f68bf300dc426886702fa3222061c095080e1c340028ff7189a053c0cb86f10d92358c06183b70bf1177e04a8ff70c31139e0258049199d10fe3168d1a880f10fc2038005009a260c48a80410c62156c2e6855f0c3e28ac4f382ad06fa04745868e8e880f15cc00289831ac601f443d840713c110fe3cf8004880f02542b98005088201346b1807d00820b8c4c189151fee064c31285d30ab617342b0855f06fa101c7ac8b0d0c3200c42a484f10bbe21ec273890301623b2c3dc874f113212947a38be5087e406244cc4f1170e22645f6855b1472156c1908a2b165d240e347920d2031226632084f11ebe0dda43dcbc105fd139e2e985cd080e157430f861109ce1a6c129825505fe02c477c8fdb023a25cc4269019081a0cc418d8d0b120629aa2efc6190abe00142ad837d0b9a157430f85df0c22139c5e4825505fe3f6c44c45df8abe00142ad837d05c6177c511855b0c3e139c1938bc28bbf21ec2ef85db0d3a28a230ccaa1134915ce0028983122a18642b9498380fe358a48ac5d30ab615842af81c91eb20df22b9c0950e1a053c5c48ff7000a15cc6268c43187e07fc01b86f70b47012c2a88c468ae702540a78573012a1c345c48ff7000a174c2ad85cd0abe1ed42d1817d15c1219e01b803318451ed648a80948b47011464a8c8b191207fc01b86f68ae702543868b891fee00142e9855b0ac215cc0a78f591ac60b54035807f0392312c0228915052a324c42686310c3e0aac2e680050ae62c340208e8f01ee174c7ac80950e1a45e433e88670f6a168a48acedd22091c3606e870c90cf1ac477c90f904a243ea2d1c5d3086a30ec6308c630826168a426c035006e315a413cbbb0b362ee23ffc9cf01fa2a2a35ec25521f1186604a85cd21f2095430842dd992a34a464182d92425096631286310aba15840f4825905b90b668808d1e815b1a6c2924095800a0b6405680950c32038c2e9855b1572358c16a83bd15c640648a584328c3302b416c8543000a1af404ac0ad05b202540028c4b0a861862355c0ff0f2102b604a80050ab6157c61e913f175a2004653855b0abe02b406c8827184102b63ff8c9704a632644268237195a329c1d981f9006e013402085610abe02b46108093006203dc0818c6d028e1aaa056cc990092321c6568ca70766325c0fc80370ab6157c04380ad0d62348c42bd14706f902b664380871932051c636857307c639ec1488239015921366568ca7076631544268c2101b220040a687ff192e094c64c8049195a07e401b80410ab6157c3588d2310ae321c569913490af094c64c804d0ac2157c04d8adf006231b407b86ab8d560ae615c825519410ace6508c9704a6326407b8c5518da0ae482e86d1056521362af855b104f0df41ff8ca88fff32b43ff8c9f03fe2eb465383b30ab615842af815110023f9c5898c21045a0df416a80d907c6329402587a29003173430847ff995a2eb4653855b0ac2157c105857b218e07241488c55029a1e7c8678035045a0ecc2ea85cd1842091c06c90310036094c64c479f8ba63d642b947598426399216cc00517260b6422046bd81c62e2c6b144418b9a183216ccbad000903be2e682110c250256002855b0aba157c077840d1cea11046b1837d227e0ef404a82d90d7a14f484b46bd800a18665c78d628bf334a42098d1e8b3b103427e8994888315742068e75194a104c35e40ef800a156c077844105aa3292220c005175a00142ad855f227e0d1c2a88d1f0b3a) (ReplayFast.packedGroup 6 0x428c5728485055e311c21580c285472ff410188bd05461e1a0f5c6250c5e07ac24e42a397fa080c304807d02b24294177823505aa0b7400286310ab6187c6418c5318de31d4151867885bb0b7418a8cd7056a33fa18ac55b0546269a16ec0050ab620a423d8b3d18ce42f42b28be285ab0b54318861f0556156c2ae8ad915b6295c0ed88b485ab001423d8b3d217a2b9214cc259025e035c06680d9015a032c00286310c3e329c63e8c4919ca094c6688e4919f22ff415a819d02b2318c17782ab08f632f414c8a56854700141b4856518221f0415a8c6e84b304bc06c80ad0c4a18bc12c849d0936143c0ca8511194d096609780ad0546096416e82d518da150463f42dd800a0da42e985cd0812150429f8cae85ab149c06b80cd015a016402e80050ab615741668c3d19363294304825306ae12145a9838d16b22f8439b836d0ea612ba166c5450a8234d212cc2a30a4e04bc06680d9015a00141b485d30b9a10146538c7d1892349429b8d270866017406582591e5e3242151c527025e033406c805d000a0da42e985cd0aba157c11a913d073e101463e8c491a5210c4693848304b2324411b8c6308f6433212cc483000a156c07f8791136a0db44bf41fb846a07ae1dc90a4825f02b4610812f03d630bc2ae855f03f630d412c823505460e7a12cc00506d2199460d825918390a8e2188c3101a6306212cc47f01f2016481041fb83d630bc60e805d0c4a18bc278849b183603e400283690aba157c89e8c370cca120c15141eb983a07ac0fd8487183600141b48665204507ee0f580ad184230d412c8c19059a30c406f8c2704a6309416a81fb0a6e30ca16acc1b183a00141b486310c3e05741778c2917fa199461182ab053243720fdc0ad03f63082166cc35015a308412c8c1903d6016402e82cd07c6307460d80f9000a0da43329060859b14ec60e8c1b01f20e0400283690c4a18bc8c183c10cca127461b848505472e9c3aa4259986a07ac60e80ad1842032c06980d11862309c29d8485033a182461b8c1b0c62187c03e815d214a0bbc61482ab22ae308a0fdc0cb033907ae0568c21025f061461940c3809a00f4312862f0a7606145c3849d0a3d02b602e800501aa033c05680c321a630643048253186e30940728c2f06ae16040978c1d03d6307c07f81fb071a414485441fb81ca121461741eb800a03946178357046e464460d8c35090e409c3c1412f81aa030c05690d30c1230dc0678c1904a630940728c2f0b0204bc0268adf03d504be002855b0aba00fc09788f483d7030c06a80ad019e30641298c2521a6182461b80e5185e16042ea86310aba307c189897306060954615412f8aca308a061c0dd018602b43868255068a342a061c0ad019e030c3058c4e81cb10a40ca40c3825e060402682670076024c74780f701ca030c63f40e5815a024c07241db800a0da417a8581182104be04980ad025e03920cac55d0abe45ca097c0ad0c1204bc3058d40825f1584056855b1fce1824206842b085204bc318861f0c4a18bc3b9825300b600141b485d50aba095434a831501620654608856505ea447465b85810e7625cc382833503b50656214842b0c4a18bc2ad89c10a02125c4da412f815a094c002855b0aba33546608d1d1a7215942c089d482470d5c1c440c38246016402e8005081a10ac21484b51a36049c1ab86e30e720e22056c0db01ba18bc31882a301863394026809300763a3c056812319ce06040c48110815b02b40978ce719da14fc4d2412f809a00ec0498e8f025e044c0028369177902b66398e6304ce18c430f86250c5e1dcc2938ce707fa038408d84ee812b07ac0fe81f905a9017e1d28ebe80230ea475f4005800a2e4c00280ad0ab6157c867801104b207cc0ca81fb000a02b45b98095059a3344297805e859b0654008825903f207ec0f581fd05aa016c32c82cc85ab17542ad85cd0ac22e6465942cd89f20ac412982cd18ae308c6378c3f227638ec87742cd8ab6158470a405f80be016c0f5855b0ac231646128ef90af60724148822d05a909660ca801100be016c0f581fb000a02b45b980950ab615848628c6704b215ec0e48291045a0b3461b82d5a0624532166c19518ce025405681fb002200145b990c504b2156c2b08fe7069e33aa12cc05f00b6025477c84f905620b3446d8c82832b00440fd8005015a2dcc04a855b218e0b5477c817f09f20b340ca90c505b906568638ef909f20b3402d81eb03f2101c2ef8c6f191214bc77440338d8e1c8c2224011812a09640ca809504b207ec00280ad16e62e243cf84e708b6053c2ad855f006600d435880631a461b4c388837d000a02b45b9879f012a14bc68c90c30a4e053c02086250c5e0f8c1ff8c31068e02ac8aa84c9001a004462491a7009a2b7c251849d08ce147a019c09504b214bc0fd8005015a2dcc5c4879f09ce053c171855b0abe433c1be874d006630c41f1915b0d610966002855b0abe2b4c00280ad16e602542ad855f0ae602b40028b73171207ec3cf84e7012a053c17185a304b200cc31686b100c6348c391913516e611143a6462d89ce02540a782e30066018c391862c84b3096400245a3815a00145b98b8903f61e7c2738095029e00d435a86f50b4518b60028b73088a30c22d1c197012900ce01a80370066168c60d44e789ce19648534573a19e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125a068c5051361028e01b8fd88113086414282ac80e72cf455084a3164d01c60a3812680df089c06380a280db17dc12082470356072a020c019009e3bba01fcd49047236e201ec2191c7900ee0238718803300ec1938efd046a1fcc31f806f00da00fc020807100e600f400c881b0af2414c2cc85ad1006207417584ad0cba20143cb80d1211d006601e8efd01ca08d401d87f30c7e01bc036801900e201cc04480d106363d7c5f6881d03ce201c40c855d1dea089438980c8811300ec77e80e50fe6201413c880705b20c94401403d9dfa039411a803b0fe619842f385eb007a202477384a5057e1eb43d588150b32166c38b881d207a3edc7c5880505aa074413c85ff120e0222072cefd102100f677e881a807700f40728305036600f407282b303f601c403782ff046a18fc17581db101200f440880e5046a00ec02081eb10321a6416a8a0504c61a7455041fb9dfa200a072c03d1dfa209201ec1fb007a0acc424403d846a07ec0d98889121a230433f806f007a0104038829105d60bfc12c80e50d3d07ee0d9832303f507ae2fa803b008207aa0fdc06f00da00f401d82b3105e13b40c88f05033907ae1e984e1081106ce3fc81fb0fd60a640d98efd104106ce14c81eb05260db4038806f05fa00fc02082a5054621140d98dba854b00f401f82a485330a4c1b6807100de07ac17e80411dfa0a6417a880485330a4c038806f03d60bf401e803f054a0db4038806f05fa010414c882b05eb0ba46f5869d16790a6601f804103660a646dd429383d608d445d885303a621ac16c88311dfa0c8c40841eb85263f1c0f5886b062e20c2149c07100de01b403980d103f60bd40f583151f8e0cd4186807100de01b403980d10f521d8439e87630ef211a411a863f0cc2154c1b685dd15323cf42b3847d1dbe1664149831e866b20dc18b886c863f40f4420431583f623e442288e1153206cc182c1db10410bd60fd81db03d6139417a8b3d06090c3643a8317107d0c1601f804111f22084422836d036636fa17ac4e5007a010434e835285730ae416ece7d1dcd0b6614083ee85ab3bf440542b989fa193215bc5e70af90ace0f591c285470a6442282e510bd0a6617482eb105508d6037806d00e201cc11a912a84c700f402082599afa11ec6f54235846a09643ed87f30f9e1e2413c87c884b31fcc3ed869b167908d63ed823506760894037806d007a00ec01f8041061a0c4475b872b0c4605840b984f104b219bc77e869b033a2a840c884ef0bd615f4131830509522382131c5db0bc6206a12cc6970ff108d67e388c510ca244411a8714801f0214066800f227508d6488886507de1e4c140887881cb13a478240d181ca02042788e1d01a244ac11a87db04b21f7c25287f284b323b43fc8fc706361f3a11ac7d70a0a1f7c23884fd0fce13c411a87f909ba13442e982030f8e3f1c18b87ce846b13f43f385050fbe1da427e87e70a0a1f7c3e784db0ba6080c18f87c68407195c10c827f0a0d03462788e1d01ca02043f180d12256140c3eb80e501023f1c3f184f10f66387489587db0fe21f3c2aa864503d61f1c13b91dd0f6e0cc434341fb8c6e13520f5c21904fe24a20edc21b0bee439a072c4f11c3a0394895419580a2013c319862705c104be028804d0bae098a072c0e5025e1f8428287d8825f014c02784f10cae128423887d90a061f92072c053009a13c421b843907b21f9427b844f0fd1034689587e30a021f7a061d069203e446202cc28b0221004e056801300b231b40c38c7e814f339c0688c4a814b18fc3ca865c80b7109c0ca4059802602b402c8183031232a202cc0130186029c02c8187189618c400980c3014e039402c862f0ba6061c26b861f0ac2156c7f38e4b1762034c69285610026156c7f380a503d608d43048c65000a0da42ad847b00b6347c65d82f521bd016e07c848500b501660568059000a315461e847b01f2034c08b8ca70da207ac11a86dd205a3292072c5610ab63f9c00283690c3e02b4318817918aa325c61e82ad08f60a6c0698a8d194e182443e40a78ac2004c2ad8fe7015a01643178631014e04440bc82550565030e317861f0026029405686310b9a030c64d8c5501a2037c07c8c3d194e039405381eb194a04440b68485030219f402d40c38026174c3178631030e05e45d884d70222029c06181db090a04ba0edc47f01a603446728235090a338a061c0c3025e0344673412f9882311c0fd90e0818718bc00980a50c4a0e0424e8ce701a230ec07c80df00b5029e01d85610abe0ada02dc059000a156c23d9061174a2eac5d085dd0ce23a2c9194013815a016400283690baa173409780d7053207ac11a801319c6326c639848519ce061462d8bbd048e03e483080a71439004e12c812f019a02b406580c300260ac41018e4918da30f415c8c988027030c12c812f019a02b4065801304a6392461e401381860a6430481eb046a0964056805900ba016c065800503b6392464c8b53194a0d5c242838d22861cec009911683b7030c12c80ad0196392463640c3853218240f5823504b204bc06680ad0aba2ff410182a303b6030c6418c7514a20b520edc2dd193d030e5fe82030c1207ac11a80c303b6182c85141db8ab615745798af715ca076c16c42dd8aba32b45a982d58cb62bda061c2ef17fa18240f582350c16) (ReplayFast.packedGroup 6 0x1e7405d47df8fbe26dc4cc457d837e15f242fc0d301be357a42ec0d701b23772429c8531b91106620c8d6a8aa7154c1564857819e03546a24853856a362a270c61f0c6218bc2704321864225ca426c29b1b7120161a68df2844f089c4024849899213ba422c4010312101226ccf1709b1210672381ad054910062e685d3080110262e685d308110446318862f022120fe73982de906f173c7c3483185ca2b52417c9e7141108fe11f9152905725d418e892e903b009c40e482980524822412c0050482309c67587c11965208685889ce903b00ac0ba41118222135a40dc09f006120662b28815846624aa408c0490f45202e07187068f8f14ac3e340cd81b203346b647f981ba1fe21f5cd4f07d635b2404c3031ba90cae19580a9010a3592403d125017520166ce834d1ba1200e4018e1907523822401c3b3074a38423fcc0cf1ad9043e1de810e833306640cd8080821f03b40874227869e0d2c6d2409d844e027412e47f38ca6391a2a8c0f90251043e892810e88930d3c6da4011809600421b7c5eb0891002e0a490290aa21b5c005873306dd1dae3b58b8c8fe31a3c34f44058b9a174c20240eb847a03aa37ec0850df91fae82081ea8fd307fc9214579850e15e23f3c4690ded00565ef847b001a005437e47e39abe104c6ec47df9332105c2088d688fb7354c2098d80807f351c01f47d78432157432a907c8f9f057407882348f6b086c2ad85f30bb11aae34b8c04847708ec0d581c6896703fc1d886ab167a12ca060c5d308690006023916f0182000435244fb80a60eec3ac41e981f242a20d6c1ad03d1114633f84f308a228da279c4f309ee13ec51644f3947e13cc51a45178f6a145c4e947c980a2081c04044038a4e100a228c501145d112e228844b0101145e28b89be8f8f14bc70b47c18472159449547b58f6a272427989bc8f6b13ec27b89b08f5f0a6c0fd447d8ba23b52173cb8105cd100e23e84f713250b9e173840317e516ae2b283af0b551e7e12b8f1b0bb11e063ae87808f2f113c2a647358d3a42621c9c1d11d4d0d9e1c983668ad31cd43a785690cba06c417182a68f1f142c2b9477b9cc21d8472347639f8e25ca3b0c5ad0ae91d3610e916a8e87021c0b3473b841e082c12047398bd21a5c3064723819a438a38cc147074e121400344b3828e12cc77680708e1f0c4c8318631051e168a386c4e51ee11c162e085bd11dd1bf689b83e920991bde2ac84f71ea11b962ac84f710e11a2627b85590d121a2c3b28fc08d1b07fc55445c384fe0a9a2dbc0cd1dba0992104c209054d16a632485590eca13dc3308469097617042e2868d0f1e1eda2acc55909ee1ef47e787af0b6d15662d484f70f7a3f3c2ac82190e321a2c2e186890c8e1d7c3b786670dca1c341128fc710ba1c1456e46e5862e251a2d4c6fd0b5213dc3de8fcf0dca2ea45e3876f0d122dec3d98adc8b6f1a2432386e50ede1a2c3af85b70ce21bda37ec4f70f7a3f122d4c4f70f7a3f3c37287af0e1e1dbc344875f0c8e1bdc23487bd09ee1a2434585c109761d8439e92290b86191c31e875f0ede3f3c3bd871909da2acc37e8723168a2e5c44e85a88dfb2b3443086fc8e4740f43d9859917c62e545ad471989ee3f3c37289dc8def1bdc607470f9f7a2862386cb2716221ecc56347058bd22b5457288611cb2341c56686fd8b522bca37bcbe915f61ecc5ce46e58bf61d0a363c3c9212a3b9a04bc09701751ae6795821f05023e7c2f981c5240516262c48e468d6b02e49058f588d3337146e085811b6d192e3258e931d1919e6192831b14c106d6775829b0e021b5c1864019803206d2332c01915bd198e00c8a2a8c5b00645c34617803228522fac0191eed177e00c86e48b4700647cd422b803208aa2cec019128515ee00c86b88af3006479145738032473222ac01908a915be00c91ba8ad700648d5456780323b921bac01906e9154e00c918482e300640b844c58032131229dc0192351144600c8f968a0f00647fa44f980323f22273c0191e41138600c8f2489bb006478f436580320d9226dc0191d55135e00c8e8e89ab006472a44d18032393a018c0190061020600c8080896b00642f69070895f02841f044ad8aa61e3a250c5271679017e025805e8927198c38742a382ba0a8a0acc1590f0d105601b84148807149c201448789ee185a23ec67f0b39119e2ee91f288b70864726430d82820c3221cc0fb21b5048e1d1812280df0f6c037442f83da45421e8c55f07a110a62398aca85170a2c91744078432491a1f7c2191f010f4e10c8f6c854f086415342ad84320ab2154c21905510ee610c9032871308648f842238bce2a7a0e7c223039d0d4e10c8e4a868f2cf42b543358bce29f218fc0391e950c5688f852d1db90c3607c8114860b08642b7405f81ba017a170c36d14c90b6e903813786360c9c48e410b85c20b6c085813685eb1fd459e87dc85b3194c91a42d58b9e10d2162c61b0c421272159c7a921062e52061c1a101850aae21785d8854b086415542a3a176067214ccd43000d0a4e1498b3d17b2273a149c9a51342129c4d5428584320b2417b4263843239ea09dc0e31c9104d60ab9113058a04d409d849320cd0966206859d132a13d44e442358032292a0fdc56508f62a320f5c35707460dca0edc20b053a426c82a41b39e321e9a072c6570a46)) (q (ReplayFast.packedGroup 6 0x46627586790f5e05fc54e8a9f023227de3188b13054e27da553c60716122a7e33190c71bd20b6a54ec6790cc613ac2ea85cd048e0b6a54cc2a90db220ba3d7c4eb0cf2198c3d78a91871e26644174a69871e15b23d7c5d50b9a091c31887af13cf0aa441747af8baa173412386110adb18c42ad85610c3a0a9615690ae814718c4152856d014519e627484eb031206044f382e18c62156c2b08fe7055a198c41786310ab615847f382ad0cc60014059811116660a543d7867914d20c6c17049e789d606240c086630c62156c2b08a9113ce20bc30e8a93947e0aa2548c5d50b9a02cc121811121d22ca42ea820b1ff2096a467c2ad105e18c42ad85611fce0ab4059811116662c2218accad1a5234e418a8c4c855f0abc46740c399ce33f46698cbf18ca324c11980c2951b33f41a58ce68f5f00142ad8a9314ee0db455b4353800a18c42ad85611fce060c1a98cbf0f5e31923e0c0050ab634e461a87c119812a2e20284ee848b17542ad85cd048a2fac49541ff951607fc0f98cc8951733fc0f88cd6950f43e46508341193d02d605a818102212a0e331882e9503431c0c48a499bd221f6002855b1a8230e43e08cc4908f31a414d8cc4902b17542e68243000a0da42ad8ce71a6232fc57388148dc708cc42346bd8ac2157c2778171031507de1a68cfc82331b6408e86bd09b904560f881ef19b9002652a8005007202b486090f114da03ec08a86d70da61c0400481f718d5002600486b0814731546438a4910660462024ca550092004c65f8d3118fe346c05186e320590efe64b887d077e24aa53fc825069e292a53ed0c50f8229b2525cde9000a156c5254a6d8a5e32f2535c1810ab60d3c4124a65815a00041a78c4085cf45d41734a63909206042024045a1fa3082000c045000a00e435286c900023fa2530cc3d0a5e312252bceb309dd28fe00283690b9a15841058f9281bf02b465380df1935233e002855b110622ac1b688ce93ef17543188313105d279e31882ad0baa1734121882f93ce20bc4fb41f5947e2ce40fa8cb48093053c0244a55875a0012362c14f0d8900561d58014949300141b48a4894a308341534a4d986234a43e08cbc9497325c61087c11959291e0a8814f193d28fe59c8cdc94733a744bf4049828e31b2023c049008e31c2413c9cf01fa209a51ac99b11c22542517c9f101ea134421a4a2b8b022342511c5cd0c1e276c309486190c2293a205c40b2082413a50cc413143123864b381d3133d19ae2f38e6085970b2c19f44cf8cd6133a41bc241106e3a0c0e548dd958a237232dcdfb0cb6379a2c6c3fd0b1922c64708b749043195c16f42ab9cba0e6a12bc257055500460f980108d17391403644f585ca208427a868a8ba3174430948af8dc201c21fbc3f706b920c624c849b0ca60e6a283c49900a6141a20cc61b0c42126a084c9cf01fa22bc45881088823104420c468b94461a2c41844118822105c6b34a29866619247708a0c82130ec40844a238d162a0a500ca011edd28661d28ed8942b0ddc5db49dd9a7608a426d42e585ca29641748aa68c8f191c4ee4a0b82c21b1a172c2eb05c9277632489dc94130ddc5aa4a0586ee2df2172caa705ca2ba2500c76513f31ef432649eb8bd21a7433a49dd8c7e2b924eac2730aad0d861b084ae90e71ee43db887309250fce1f988288b9f09a48ed43b98b9e18321ccc399086906ae0d583b893a7180c1264405800a0da420249bf85d60b944af49b7936e12a45b449b79b062f324dac35b2241269e10581c6933318c458982ac932b374c1a58de693072c742538b149287250c25484a31539250e54384a7152122f645e890386360c9449b42ff8e76090414e82fe8f8f1f1c48149298632438a2d9c5b30b62020248ac3bd23cd24460788e488cf717a433d490d84fe0aa2014c24b00524522481cdb30a5236b2013c0eb047a009c8cb4791869e0d146ea457d81f21e421bec5f30af9000e1bf837d00fe4452000d16f00021a94366800320010d1e1a38bb491f303fc81648f5889a114c73248ef843241f2476c9a1061e26e243cc5e310f123865828b7103a62b3a46dc63f20de197244ec89d13c123164b4897106da259245ec977062e2522183c3071dbd16ae2d5852b117916ae6d785291b51115e22e8457010107e60fc85aa9183087401848bd8a5e384a45dcdb10a56386a37cc5210a2e386a221c6f908851d6e4f189790eb6258a45ac5cf0c2522764bb81d312c103be2e680ef0c192266002836901721022414c6010bb120766c58d910b02361240dc81d1052041c40d41dd84c2078c0ee8f408d170ba41758a548b831e643cd85c10f6e1a2a444c04d00a610da10bc3c9042d09b6135826d010121ee1378271010116a619985a890f3176c495424d849a176243ac9cf01fa2d32438c08b062921b61ab83a3071921ae26d843290cf44bc6af440387fe44e2093c6f10de61b746919025024d096612c89950806267a18ac0dd0629042e319810a8adf137c2b740d18a0603422a8c1410aa106de0f681b68ccb05543c34429809a19921ebc3d708511a162ee8684823300d408c456f8cd615ba432c5d104b913ce2eb81af09b5114622884f3148d21865058793140114165cf85050a0614045c14505971a14145eb479d8f3a037406d8dda8f3b366c06f8daa8833106470340bb81c2) (ReplayFast.packedGroup 6 0x2c42ae8044808f18c430f862f00021894009817f0ee606140c4801b0232011c30586090c4a1a440378609041e431c47a8de905ce1f02023c0130312011a037d0a3016a273a00dc013030a004c00d818901e9006e00d811b0002046431285cd0aba187c15080b109da139433186770c0a32ac022c9cf01fa3c1c58c8875175e288410b8bba8037004c0c280450026006c07a40458036011c3028044808f18c430f862f00021894009817f0ee604645454045803617542e682470ac2156c30e86630c62288c1a1401b8312004e00081190026011400d818709ca05ec08d8b131de60a542e6861f0cee181c4cc878702aa07ec5fe811100de13d43e0401b808a004c08c801b0cc63bcc17784fa808b004c08c86310ab6011408d8187008e002441282ad0dc602ec14a89f513de12a44f640bb8236037a023c11903ea004a022c5d50c62173400d8247008e002402240478baa173400d82470c62156c2b0861d008b0ab4541401b830e004e00081190026011405d801b02362664589855b0aba011c65588271fca1ffa00dc1190002004c02285610abe062c0b8801b0c16101435e401b8176039431286910176001401c8d3d195e31a46a08c390a2e02b40a483af08fe292480a8b13052208b481886df003607a466c8659190903961778a48817700141b486250ba618bc2ae8609042232ac20283bb139e03f45dd8875092e10cc5ed8ba3070e2de205acd3d0a5632ba022c01300020464312862f0c62173430f81810ee6011430583fd0cee13ba022c1190002004c2ad85611fce011414a8631055a32ac3ff40458c62187c31780010c4a06043b98013023201141fe804709dd011608c80010026060405d855b0ac23f9c0228631055a15745998ec7016a044409f80e1010632ac4138314817718c430f862f000218940c087730232004c2ad85611fce175408d877509dd011631882ad0c0e182465588470ffd004e2ea855b0b9a004c0228247001229fa022cb290026000408c86250c5e1754318861f03021dcc05d8045001102ee2ea85cd0486004c30883fd01da18c41568253000204642ae90b90b1a02ec17b862f0002189424d82c903fd004e07285610ab617542e682470c3a004a072c0010232189431785d50c62156c2b0861f03021dcc009861d008b046c52b4013965218c41524001823200040098045030a061c3058ef305de37a4304887c808b011400080130c162c22022c00100261824023860b15020112023c5cd0c3e380a022c001002618243058045008e0e3c4cc4047a02a0392022c0010026182c33186310ab615847f38181119d004e0098187030a000408c817b1de60bbc33186250c56199408884e100de095427d877109ca148a009c001077e004c2e6861f0cee13943318119150e1a3c2918255067e1484060849117f9004e1df84e50002046431285610abe004c0c4817f02b63b1c08e803109ba09543b8806f0a45004e2e6861f077e19dc000811b1626156c30384e509da198c002811913323b1c599813f0d2e004c52580450c31004e58980050ab6060407080130c32231417083031579004e009800506d21c6c01c82511df2011c29186190d4a103417086a114c10efe1df80010232123c22087f1150d13ee31882a71bd220ba247c00506d2181c628848f0312211443a90ad1a55123e31882ef05520a543ff43bf8232000433183bf03122a7a1dfc55b0ac20efc7f38a6303150efe2ea8631055a3a7c41742e1a1e2321a022ca7d0089039636c887c800300040c4818501ca03d61df8b2881cb000417085cd0c3e19dc0c2818909ca046430284e3165215842af90af01ca047429180c70061039607a85d30c5e056c10982fd09f628bc072851c85c300040c28b29023200040c4866305c20efe2ad90c714fd0b862ea85cd0312091c318855b0ac2187417089db06870a9c41742e18b9a184c3f881ff19420d0c64d42538baa1734121800506d2156c1df40098c62156c2b08a930399000608c85d50c62156c2e685610cc600040c382470012037c15481cd052a07d4412834b03f700142ad8c5d19fe07ec65a41f58ab615746998b8f0b69037e31880df054628fc15640098baa1734123863113ce17342b689110c21000659480090232037c0fa8631023628fc15684ed0ab60bdc85d90b908c6460c2068001030229fa000ca550d8a1754000825e83ff0d141a78cde80030ac416482c70026331c0008a65187907d6004880101bf046c2b64009965200242ea85cd01be06041238a3f14d6292a06fc00904a604640c586250baa17343f8869f0c220ff427787270147406412f40098d8a094c08c800506d218c43028a5501be298c17082a91f1a0a540fa80a30ffe002453681ff21e208cc07d8bbd10661ada170c2530232156c2ae91230baa1a7c2b690491d66290c27742538b9a183c2e681190c262aec03b807b033a123a0ffd0c118a90466170811903fe03cc304853f0c4a14cc34885cd08be3bdc57691752146137c12942e1823214fc2e6861f0cee07fc170866315210b8608c853f0b9a187c33b81ff0c12425c0c082e084a7141469e41ff823214fc2a0848e823318c42e684eb0232150c0c281870cc618345348a9882332a743d7817f0cf213ac52a8005154e2a7c52389f7045a1b6408e84dd04a607fc08c8ca71842326406c83e91021))) (q (q (ReplayFast.packedGroup 6 0xc7e4a6920f07d90b5e05a82d683c711d40f18044862b11a47b480bb09e21e5c51a42ef8bc2176c5af42ed82323c6c76942e78666255a170c5e30bc2283a16bc31b162d0b463c485351c390b365ab84a516c50b0e3958230855f137c4e442ab9eba42441cb8fe108ea136a152cfb712890a864f1871512c50a6610c8281022214442328a0a852b11b46a44005866609d42348005167509e64b2894f04f2262213ec5130a9909b631b86550669099e13a8872846325dc4f082311359095e4cd84ff1371094e11280f6849f03444c9424d85be057c3e440e781ce3cba123c5031339000600084ce848b000412b423f80020fca11bc00113a508ce00082d0842f00044144211800246b2101c00111dd07fe000881a83fb000412641fb80020b5a0fcc001047d0276000809c83ef00043cf40978002025a09ac001026906ce00081b283eb000432141cd8002080a0bcc0010c2d05c600085a282b3000438e413f8002272a04fc001013d04760009256823700043894119800246ba08ac0012301044600083d2821b0004212410b80020432084c001058503de00087a681eb000424a40ef80023f8a072c0010911037e0008e5a81b300042ec40d7800218d2062c5e30bc2284a061ca391321030613f88208177140c50040b58b1e2712058c9e1016226743b2850313f102c64d68f6f133902b60998506814f0d5c1c6409993722ad44d540958bfe2832049c64105da168432e406f8bda087c004405b937614044e3405793ca27244c68ea51379012e4a089271ef62702024d03d12e5011e1cc8436808b2224435403b8c4e042a019c09907ed006e1f889148033053c14c4013800a27fa004c66d0e1d00162df8704800301bc00c8001000a0da400484010812060c0bc8049008d002600080330032015c698800903060564000801b218e2a32004c0330002015c6988005075a319423d8045001230cc1f48d250026182c673809501ae00ec63f801902aa00cc83b4009800234c401980190b9a05e40258611102a0024059811102aa41da02bc0130c0e00045468d211c920062024c0010c12276c55d824f041a030a023c0011a6200141b4840908020f8c00c85d30b9a15742af8c6508f605341b782ab1a36004c3058047014e024c13e4033800202b42938019000a0eb40248d3119f6012c619805b02ee324c043805707d2036401991368097006400083528093001400083ad0a4e00640248d25016230cc1f480d9088a1d2c3a487311a46012a058c55d000a00041d680190a4e157c0c1817918ca324c23d80fb1cde11fc89e8d1b090234b429e8012815b0064000800506d20b34200405b800200640028c6508f601141f48057818a3492025c76d226e319404381771925012616680188073159447b401980de006200dc001000a0da45738244803300141b4800100720f8c00d855d0ab602c4413902f1a6a015c2b08ca9015a053c2958d2d00b6346c025804708f6319444c869309ae006407b811d039a0122023c001000a0c7c30581fd19cd00e6000801b0aba156c0588827205e015c00286250c5e1734654852b1a5a016c05a80bb023600e4251847b167a0db46328be3008e127201cc0050002006c2ae855b104e40bc654852b1a5a016c68d83570096053c0568d35075e00e41b4860b19ce07f4031872506e62b9c51f87848177000400d855d0ab602c44138ca90a56001405d8b3d06da30247bc862d17ed02ee0028001003615742ad80b1104e40bc654852b1a5a016c68d83570096053c0568d35075e00e43058ce703fa018c388872506e602ec23f8fcb0b360e3205dc0b10002006c2ae855b104e32a429589b7219a3a943168346816b000400d855d0ab6209c8178ca90a5634b402d8d1b0096053c05680050072011423d8b3d18ca07e465f90c703ed02c602b80011a61015e000800506d2015c058840080af000402b80b18c0a34d202bc01b000240bc43a8a550aba156c2af8ca91a4a02b40a780b100ae44f41dd813908fe08448918cd3022a0422058c0010c75015e000801b1952053c05682990036273c07e8001177e00142ad8bb906d632a40a78d1b00ae0fa4619843f04ce3b247528bae8037006c037c3a10692014c028804f000215746988cd31a3610fc5154047a06e39ea022c55b0aba2d3a00dc013000232a400d860b069e339a00dc0011952053c00283ad0a4e34942a4801b008e01f4022806f18fe040c8b0406f815a0004002855d0abe01bc1cf847f1dd2324c0be8c3307d2049c0cb406f815a10342214045800232a4056800518ca11ec022912d18fe041c8b040478c4a18c4315855d0abe187c793850f0735006e00085491952053c00283ad00261a6c29383690b9a006c02381531cf60a440378611078609b2037c0ad0002181c673835119fa431c32c8cbf19a608cc20a4047800218b405686250c5e31fc21f849d1dd2324c11b80c10a49006e00280011a360d5c69283ad0a4e319423d801b008a10a41338c4b0dfa30ca022c0010319006e000800508f60eb463f843f0af9004e69a80018002004c1d0829280270004029804f0c4a18bc274801311ae0aba009c00100d614d429980ee8003189431786310b9a187c08c80010026006c0c4817f030a198c3b98047023619dc2768b130c0e292c305811b0f820014312855b054201142968a4c808b) (ReplayFast.packedGroup 6 0x35ec6998ff91ba2052c0658d5f20061b3436a8112805b357c20684170fc6378c8b0849100590216055880b1abe37541a48d7b02aa02ac0ce80cb01d23524042833d1b2603ec18181670dde1b3c05f40ab9bc213ac0558d9d0a8205ec0c381851a9235ec42e814d01c1044e9158439053637448798db881c3364c07d8d4901c21b54915843905220a6c6e888bd1b72082c831832a81c31b0437682a08157149c0a780e11b2606046a4833501c2364c0c984df0156361c544804f1f8e0012070c14f09d6137c274852719de044c85a8d49031235ec07081271abe406410d844f116a0842093c14f0a4e044c85a8d49031235ec07d81930156361c02780cf011623340cb82970de23744374816706063754164800481c3352449189271262247c0708ee71ef2357c3d681270e8248ca089c16109d602ac6c3804f045a044c6bd82630206054c45385c71cf639a413f851105b5044e274822d0292053c29381131199052606a80cf1a9203846af411381f608b40cb86f10dd2044c6a480e11abe0c741524113822605840c99222824f052443840ab824e37840558ddd0a66378c2418d9d0286149c14a8d7b03d21b7c36e86d30de240d40cb88b301aa025c6a4429582fe062414a8d9281570d1c6f081891a920d1c0938d9d01ba050c29381970de21bcc36e8d2306a244dc0558dd707c644e46ec8de102fe23e46c943519bc2021c0bf8d92868f049c6ce80dd1bc2050c2938d7b068e35240cb86f10d921b7487782b104ca357c0268004868f049c6ce843b1bc2149c2a683470302364a1a3cd7b01f2037483586f11dd239c4364847f090a22cc1a38dd8824f049c19e8d9301fe378429b8de3090601c436f8d230dd60d246bd8351030e35221a8c0ff10ba021c8718167063a0aea1a4c1851bc10d1e8848f311abe217c8a7434382ee35ea19ec17b1bc1049e2a08de08153092c6ec400d829e352406a81970dea1d5c38c8dd90de21b241db835b001a11fc798910f081a219a006c14f1a9203540cb86f50eae1c646ec86f31a461bc436e8019024e01c41da83e3001a37944da803f01510cd62db8d5e86570a4414d8837134e36e2194c0dd01aa033c6ee8d491cc6357a18fc1811bc10c561138119a3fe1e4204bc3fb077a479c67780ed07f60ef408c80970bce0de2187cf1b02320382066c0cd07d6033419542f98a4622ea147c28f02d63d12177c84f14bd0b9e2f486971f610b5e3248a5a859b01ac8c442b38faa1f743f282b30fd90b0e44788c711ce0acc47f42af80ba065a152c08b02cd0a86494874284fb357415a8d5484f300142a542758706167c7f94267800a152212bc04f1e1d0886199891a80af0884460401380261e2402b40c38bc20b8417786b914e1015e02b8533002619bc7e385cf05b5015e26f854d089e034427480130cde3f1c02b8ad1018611ac04c424f8a0224fa0e7c99f13923c0c4d740d1a2e2093c8b880d10a02264209bc21f1e8a06042dd40058026095c00240b584324702009c005039e1a6c22384df09d2004c4d1813704e9004e26f84e9016a1cac009826684eb25f475289a084cf3de413c40df8bda037a05ac72b0169095e34d84eb0585073e34d844f04f904de4c784ff134101161938918807b26c425289c48027095c47684ff06790016275804513ca011427589ad008a13ac4b0804509be13ac78884e9039e001400985350a7e099c123898b00b622747ce816102fe05ac0b7803d026e06c40e0846713b1099e19986490eee1d7c60388b0802713ac27484df1e22001400984f10f2e091a009c4eb066611a444e8f9d02c227cc25e400588d20ccc324852705ee00142278267129226fc02d89e104ea004c3b385bd13be0e4c17c426788d219243bb875f04ce29da002c333048e11a432488f1168e001454241cf808a06b626f84eb138d04de26d83910061004e324827508d2004c2808e8514521ee43db8493098232749098cf6808b01144d78045026e137c27481cf035a1d6a0e7c98d054220e40b08f9d064e218209bc2af008b13a409b82cd008a073c1998952839f0cb4199894f107205848b64045859a137c274804515ba26ac3ca897d039e16648d08952839f178474e8fb91d52287c4d48fb7131d0116166813709be13a423482d70c7e11ac05d8f690b7213c413982a512aa25444a7844f0bc220e4754816112ba3e747a286531a0e0e5c84881cf00890a9631f85b90f2a02ec2358275035a46842cc82a512f6247c4bf85e31f6e3aa44c342a58bc220e475481611f3a24ec152893e85af257c32485b9131209d441c8bfb128d0b3626f82e709be04dc4e282cd035b087c2f6866d04d204641c791b703023e747a280090067188c1c782690bda40640198b371ce6397c3b081ac859b137c31f879509d20b8475486711f321e947138e850bfe255c1668b77143e2d745d942cd8c7e137c27482e10ce21e947138e850bfe3e642788ea90f2a264c22791a1094a166416b82191f3a05fc1f7803d209206c48ae85750ef60c3c31c871f05990c3e5ea8f8b17e90b5e16b8fb714760ca455242d7945a0ca454b4223864a29c209bc4df09d20b5c09b8bf121da18fc19a83150b720c3c13c82730f2609dc7738839126a1eb43d5816104461d0439e868512b50c3e31f879508d63d5418782791d5a0c7a19ac9690f26254a022c4750089)) (q (ReplayFast.packedGroup 6 0x460068d5900c2351400a8d6100a635a40288d5d009e355403380211aa600646ad801100523c2c8c78e451aea16043d0859510860c944824029804601ac1bd8d53009e3554148830d0dae1d440288d5d0032356c0298d690ac615c46ba81f30b020ea42d34011809e35540288d5d1a8a00640088291005100460278d5500a2357400c8d5b00223c2a014c0531ad235941d1804f1aaa050400a830d0da21b5c36d87370e661cb4242847b081612c405382c103d5006611c81b4802335940278d55028203e40298d690ac611ec3f58116801b014c6b480511aba013c6aa802100d2050c008800d1ab6071c785822d0ac600646a2885715de354c0148d6506ae00b40f981ef209635d400183e90c1235b2016c0531ad235941d1804f1aaa11ec266402980a635a40288d5d00aa15c46ba81f307521e8c1f182cc803300440068d5b00d200840e3823d069e000a006c011009e35540a180531ad201446ae806700d200dc0f680291aca00645778d53036a003411686d7021e017c6b6401980a23574008804f1aaa351411c81b5003100a60288d5d03da00dc0278d550286014c6b48055074600a46a2885704721ac40da8d231aa635c4872817f1aad00a60148d5300222bba014c0511aba07b401b804f1aaa050c0298d6900ce0194034806b036a003411686d7100e017c0168d6c802301446ae804f1aaa019c032806900d600a46a9801110ae036c3fc8003006a356c0da822d005a201a01ac01d01d600b61fe8d7080230a440278d550052354c18686d70e661b0c36980350286014c6b480511aba008c02a80111aea00fc6ad802d0d6240ac6b2805d0ac611ec0f5405d80a235740f78003004201a40e48fe7045a351430480cc805b014c6b48023074600b201fc291009e35540148d53061a1b5c38080350286014c6b480511aba019c034805503da068419781b900be3afc6a285631ada0e8c8c38d6480530a440278d55028600546b080531ad201446ae802300d60a746ad803f0052351411c832f082a1bfc1d186c11aca4514057403f90ae00a60c48d70802b01440278d5504fa00a401f805d002a354a02ec05d00c306146b8405d869a356201fc03f052e354a01fc29115dd00b68158d648053013c6aa8053090a35a200ccaef1aa500565c28550801b0a6c186400b86460c94498400784c6062a001cde1000636740168d87001a12146ec800b1bc605ec6c98007003200543654007800636740c38d4902f6364c043802d1b0e00342428dd908fe002c6f180071af601e40a380ab0a3e3cc425b88b302d2458c08b4019886202fa00ac0031b3a061c6a4817b1b26001c6bd80790da61bac0eb83170e8500360038d7b0006367403c802d1b0e02ac3c182bb0dbe37840bd8d230da61bac0c38d931a9210e43a18dd1063a04ec3918d5e8017001c6bd80031b3a00b46c380ab09061e0c36f8de10da605ec6c98439010a37444888ddc800f000c1a48d9c8007006405589cf000600a40c9852f1bba001c04b818a800f000c6c98791005235ec07d805d0032001c1948dd711660eb43aa847f1ff6002c6c38083011612140548d5e80070c7c02e80290326064400384c9005235ec0068ddd007e000c4268060801b35240148d7b0032001c055852f002a1e446eb91ff001a361a001c007099200a46bd80ab007e018414881191b0e408c45983f92236000a030c0291af60aec08c8d86807f02ac23f88a50a3e361c21384851bb100a601480711b2500a66f0814f032602ac01481891a9242d401f8061053a089a030c8e9216900a62978ddd0326062401482271a921e44030829d1b0e090401f80ff21ca248c36084a3115d00a60c48d490f22053c0c9822702b601846c380ff00520c043a186ed0dde1b84361812521ca0ac43d0803e8053062445e84ed1c8a06940ed8dd7048200fc46283171231006602e80191b2600a43c84019803235ec038c17f1bc100a600c8d7b01562cf40308d87134a03fc00c8d7b094e378403881890dbe352469186eb00510186081915e803302ac59e8007065233bc02e87910032364c07d8e71094e408c6c38285026900660558b3d00ba47fc00c405d8326089a014c0d5054100666c380f92046129c738400b800e02ac07d90290da21b243748169096e147c206842b2006357a003c00708fe378c2418d870b8e12046ec852b0326002c6a480ef1b262294113400b9bc614ac0a7800708fe12046ec800b032e1bcc36984831b0e171c6bd831f1b2640a445984031bc1002e06e80cf1bba00a46af40079bc614ac0a780ab001637641d38019000e037406a80cf0ea637746a48d5f0e6e025c80c8dd7081a048a005cde30a5602ac6f0814f032603840658d8700160c546c9400b815626cc0a780e10196361c24680e91af603ec0778d490016017406e8e6f1bba025c459400b815626cc0a780e10196361c24680e901de35246bd80fb003239c403088b3001644e2077cd7b01f6053c06a86bf1ce20f8c89c88b281d302ac67788a702fe098c07782331b2620244b740cb852a032a070c6e70dba1cb437882af000d032e3c18d7a817f357c20684272006217c6ee4085890614a4259400b87c60ff41ff81891bba375c4598d7b01ba0ec40054079805a361c07f80f90686364a016c02d067a364a016c1550156202c042870700f241dc6ee802d0692) (ReplayFast.packedGroup 6 0x1942f48fb1007239140908f0b06f635dc0388d891bf2371c6fb8d7f1b7a37d406983a501f205040d081ed06ae1adc03186b114321a8c38883e506da0f9c046838b107623fa038c065007217a4029804d025e056421a8869066222a2032c04d00a6021c451404780420184026800d00a6011c03285cf025e11f408e87c506321f4a032c06700ca01a4035912b025e11f40ac83310fa5011e6fc84131bed00e6722806900d6108c2da873880430184010804d00a613c421b87df0fb10086010808b00721f6403087f5008e1e243e54047809a0034033805300d20ac417e82e9015500e6010806100a601344448909086a0f6401c808b0a36028a01cc04d00a610d41ec80470b322424034806b0ffa391416184230b6900860308021065a2224484804d00a610d41ec803900e2243c45f88e31ef2221a038cfcf0f6e3a6c038809711023a1c4564097967a129404e4071911623943d488c280730134029804705aa0144034806b1c8a16d48d9859680430cb403080210072227c4488fcf0f6e3a6c33d84ed09ca21fc3d48894807301842f48fb11c8a3c2c035802306f6007c0338121009a003402980510086013c01c80d308261f6c6c58dc91bfe37040a080f9075607b423d86b6807301c4011806b06f63c2c70080391b8501c6026800d00ce014c034807105b20bec06a80aa8073014c704804d001a0144034806b0b6a3864067803880430184026800d065a0144027806900d602a43b787bb0efe02bc05f80c1004223f404b84131b1a372c15a886300e216d40668904812f014c028804f10a6160c4318071120900863bc8061009a0034196805300a2013c034806b0042025c2da807105b2035420983b11b92214c0f887bf019503560298051009e38246c68dcb090a14c204bc05300a2013c40185930fde23dc34680cb1b1a372c15a885b14ba0cdc04b40cb809a003402980510086013c06984131b16372442981450b1500863bf866100c20134006805300a2010c027806900d615fc13a8f370b6a20740a280cd0f86032c0678e0901a6103c3f486b30d9a1c0c06a8061009a003402980511b921854010822d036e1a647f382651a9903560298051004201a443c81c9125617f41178698819f104c2c08dca8197032c7f940cd8b36160c065c4131c310306060890e817f0cb43b787b70d521ee43a785ff0fea014c028863f017e236c2cc859301963d1c3f640cb9ece23da05fc05300a223f432e8f470b32164c48240af865a1dbc3dd877f00c202fc48780cb00c2421448285e700a2013c17182e905d6218c425827f104202bc3c688d4817f018484280bf1202032c17182e9064e0bac42d881f10ee210a065c5e70bfe389446d40bf817e030603085cf064e208a05fc5e7065a1dbc3db86a90f721d3c3dd877f00c202fc2ff88db0b3202ba05fc0611e6e0cb413a86450bce42142b1804d001a013c05785990c963fcc2c28413070a05446c68a33056a02fc6e191411c0203043978ee706e1030636e86bb208e04a205fd10d0df610ba057c05300a2185466d83b903f902ae6f884131bd902a645183270b9e2032053c2251da9028e3f087d51d4a1f9204bc321103d021e097843480c3018417a4079803a008c0ca802c80c3018434e87fc80c3018403c808309e23b2c3db8087012e027444985090fca1e6c448409d8a16143c46489091d0e220a04bc06100f2020c2788ecb0f6e1aa4773808700c2025c285887f1eea0c9c406409788fe0184041867f0a4a24243ea408780f2018427880831d961edc74d87bb0e8a17ec29380871d3a0f2c04b864b070e106c84f841f0766034c22287470d92441204bc08300c201e404384f11d961edc3cd88bf00c201e4041808709e23b2c3db879b00c201e404184f100a2013c1938325106a025c17182e91156030442a40979d961ee43a785fb1e8e236c2cc88b7027a204a043c4f11d961edc35480850fca142419388171eea3b9c44140858fea12943ee40838d36020a03cc06100f21a6c041869d09e2014c028808500e2164c2d68599010e227c42889d71fda4682043c4f10a162424159408591362414285850f1212237c4688a25110901e6030808700f22404485869d010a2412043c06109e2014c02884230fea021c2cc869d00e216b42cb8629012e18f404185ff0c9a236c3dc82eb05d2216441685db0ad1025e48b88630bfe0ba446d408780a601442c94085917218fc2528f5511a2142446f40798cfe108c1bb88b880c3018434d808680c301e404e80a300c2021404b8709156a269204bc8f30946231a042c06104ae0214465406180f202740518097014e095c029804d11b23a744bf84e900c1029e03c809d0146020c55a87dc8147095c46a88c3094a243a04ec7dd013a095c25187e0813b2a8404b87e500a6013426f8060812f013402984370fb1022e033806500d201ac895407980f2021e30c808580a6013c24c8085117e129c4554085967a128c469408386ee231a03cc4eb009a014c21b87d900a6013403040738a463a9c290407180a601448cc40618822273202fcfb71d4e081c12b813108960aaa02ec0fd134901560398982807f086c13480a3071d00de2f68269166e06a41214035879e0562016c657073a05e2014c09d0191006633385e902e100560838f7e802303d424f400d801a356400881871ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x13c4057c0af12f625f405d8988815f3de4600409794ce153c30c408d81c2280a045c0ed011901e62ff84fd083901de2f5803480e707d41e882251fa60cdc1ea816b0c9e008a02cc50f212100ce039821909c626bc0398735134a268c01987651e1a1562019c9a300e61cd402c921717f600ca039c007127a0c8c491406d865a1bda02cc4f70c31015e02b869b00b1017629b800480b325d402c84a512d1016602b8e9712d5015e4ba804f80ba12a44b44041866225d201bc2c70b8500ce7d284bf079225f2003c007001100b6128824280130c2430c4007800e0b4c00380090a4e17dc3338697005a09bc4f8803303ee077c59b40338d2e149c137803313e100b600480070d2e149c333838f005a09a417689f08067199c176402d8ca21a5c2fb8667043634ec134824313e20c3c00d8037166e3ccc88181cb058e009c7b8401d9de624444f84007800e181c00485f70cce00742038f61005a00cc074813308e6010c0598096806709fc10c85c703f60b3c154402d8c0e17dc81b827f1ec203ac20382190cce009c01682ad071e149c05b80b303f21344019810900860a4a019c5271da6444424c8292805b062417f4027921a06241c7401d800e0024293801d004e00b40208292805b002400386970c0a181c00e8027005a06041c7402d8a4e00b42938292805b195c016807f0b620eec036849d016618cc02181e105bd00b602084ed005a0e3c02081890065010632b8f71053e013a019c0b3016e195c019837f00823dc4027c623132e0b12020c65709ca061c291824d07ae01e2019c0b7053e032c0c3815e805b195c20c849909362bac7b883630c6611d402b82df0b7604e40c48040804f181c30286970a4e17dc33382a3217242ec0458027005a06340c584ed0ce602cc0198fc7009e195c24c849b0082141c1b181392246087475383e101b1013e4a1831700a9010613686570516013c47540338166022c2908523051600cc10d85f701f2090a019c5230a420dfc89183d700e60794011402d8a4e0a8c85c90bb0116009c2fb821b0b76090c0c08f71053e16ac18280732245009e29385f70e1a139430d86210c6e06342d58293224605b4000849d072a015a00ed12900120074386861b0c421ec200ec0070c0e149c00e8155033a02dc10d85ba803b199c2fb80071cf6009c05f86070c0a1a5c0048527031a062c2768673016e02cc016801d00660102027c5f7143617c41be82b704760062020c34b1b3614a46cb40338a5e14ac1a58dda805b148429181310916032c01683df07ad007600e8d9f0a52368a013cfc70011001e00480070782173a003c527000e391410980270116448c0208269004e3eec31085f71d7639145208c050cf6199c8ed868b08c6060402c80332076090c1b38056806706ac02781f8800f009c7e38006804f301403b8271016e1a2a003c5f70cce086c06c8fbb0c4219ec2728e451d763014019804f015e001c0c48181004d013e8ed8243084239cc10691990b69009e13780af004e16d4144804f025a0162019cebb0a4e2ab42e740078c46186c124883f02aa02fc003400981f619fc29385f70cce086c69d838f01fa274414780ef019a00cc0048031030200dc7b88293048a10b45b5403393a209a469d903b071e086c0199019026e097414f8e72819b09a469d903b043603340198f3e81fb0e3c05b82691a7640ec10d85270bee199c19f825b05da3eac72f8e470352184480c91110b5e00642c485df0d5a0a4a07dc0fb0d2e1aac8cf82f704d20e3c0c3822681f7278c25089ae81f306fc00c40ef8bee40dc1408269026d03ae17881c30b8503a632b820280ab149c02a40e193fa074c51340dd8e42010a067c5d1019e2b5a06bc28104323f1c112866d0bda037c134838f236a3d8401880392032035c3f9825c80bf0e5c287805f0931036e59e897c801b003413340d5801a09e200cc00d0031034e006829880af003402b4005801a0012009c00d002501be006806e819f00343e740cd801a2772065c00d0b6503060068456817f00340ff40af801a21ea055c00d09e502a60068552814f00340cc4009801a0022051c00d0f1d027600685f8812f003425a408d801a08d2045c00d0eb1021e00685f4810b00340b84083801a15da040c00d045501e6006859c80e300342bd406b801a15e2034c00d0ae5019e006845480cb00342b74063801a15aa030c00d0acd014e006837480a30034262404f801a14ea026c00d0a21011e00684f8808700342734039801a0d92018c00d09b5008e006803080430034040401f864e203c495401d8a5614bc6f7400d810a1f8401082f5003a003401c825709e214cc28785090fba1f943ec87fd07961e6469b801e80430bd40068023004200e629c8256804702143f040218bd20bd42758053009e0b1433a401f80a6013c162832d066601e43e5401d803a020c00f891311e612a4463401f8042007434b8042803b0bd40458039008e00740b98042803b011c0068459089e19a400f801d00460f840ba825300a2013419d8260808f3f5c01c80438ffa0c6c3e9403989d614342f784230cd2003400e802300d201ac22784590bd223741f080d90b6a08dc56b4021867604bc23e811c801b014c0268021008e0034053812f086a0c6c434400d808e0084030806700a60144021801f00460134027806b001a) (ReplayFast.packedGroup 6 0x13c041408f93a2001c0478097809e20aa047c72913a2001c48c8319126d020e02089e280ff1ef44c040718b32166c024404f86120c5c038804e80fb0c2459e40718612274459e8032807b001c499403b8d0e24b2012cfc71239005e4e88032802309fc3eb8e1f03ce004401d4005800a14d4001400580e2005c012800309d6150c002803d00f747ec4d6403d89d600f404c886e807b00f47e3831b12d500f62358518804b005c26f803d1345005e001807b089e1034275807109be3c442748543000a017c012807d00fe146404180171f8e0c6c044c9651d5a25ca00bc68106621a0c00b85550ec5005e198832d1f8e1f444b487cd12ca11a477385e1079220e43d687ab0b963b7c10a81a7011e040412d825f002e078406383550045020e4f089df16a218fc4d6898b0d0e068c3dc89d90e9e179c308859914363fcc51983d70702252421983db010501fe2a1800509be13ac57889c680fb149c6cd8ddb0f3a0ec40a7844280f711fc27584e900e2149c00185430a7e001432b807b19d2376c1d8807d00fe28145048b910bc23de4849846508de03a424d8e6f1cf635e203fc0af016101f603d8ce90a86001426f84eb09d228544e380bf0f6e1aa477386711ece2d7c111835f05c101ee2a1800509d6137c274807515e21464281898f12f620e40b08fd30636259a03ac9c7048e2792038c69b000501861e4818f107101460e68015802a142426f908d00a201ea00ac0150a8a022478d853f0a2a142423b80750c1611c4846810700e21a6c3b4833f03b90056284807d00c2003428480150a8639b2030c07d0a120144030407d80fa111c3b4833e80fb01f454784df012e4234284847717a602840bb807f0bae11c412f91df04d620c4596841910821da44f588bc812f142403e8471107a038c8b384d880ff3e0c17b820b015101f6284800c80f7142423b851508e22c0c24c91730a8d01d62848471160612648b9800c80c3137c7364051802a035201cc2771dbd00be05c82f723fa02b2015c2830e4206f41538205016900860bb801d8502164200cc32512790006140924b05023dac7ed9099000219b4185802b0032025c2648523022a212200cc0010f8e00ac30c40018502006491f801d005e00e430180f301960894189805105520a4c22f80c501aa000401040518526047c0304039805e007400c82810432089c01c8ad70626014414e91b722b201d4001834f0892365440c8da680eb056c1de8293089e118407384d504b90146156829315ae113c073860f148a19ac12e4039803a00bc113923f00320f041498461018a0354002802100a21df2017c01d050200bc22f80a7019601ec1898ad7019e2942017c0f120ee3924070401da47e006400e85390d3e2744290401d803a00bc29f923f089e134c00c80d10c16377c1a78dae805f0064149401d8c02181491f82810432151434f867d030a007415440218a42113c292401b8b2205dc7b540198502492c10c80750032008484c802f01d604fc060806100fa186483b8453003500be0108019050208941898075005e0fbc08280d6805f23ec17e4021803217b41408225062601d4336860b042e46dc7b085bb038600e4076817d004203a482482a880330a0411283131cd601d410c866d00321184229845d005e180410b869f0cfa132c2918361095e126423982331c8100be112801901e21184229845d21320a04189861902e6006e29184ef1175006603a8281003201f4017801b054e02d48f682131669006e00c807d005e0a04112831300ea390404d909905020c4c10c801b0ef60974065817300fd01f684c8281044a0c4c03a82190cda03a409f803700fe06ec03e407f8182018401090770c3213bc22682f8806f19b40748281062639ac01b81af00fb05bc021402f8cda089407b8281062601d472080d90136219406680ef0169006633682250c02182c14083131cd601d40fb801900c2033412e40198c02027c10b860504321a7c33e823f005e113401080cd00fa02ac0dd8018805f132c23184af06ba01fc0bf802f1f260ab2044c00517a501ee0bb807b08b501f6082808900f7082c1544075844a0a0418980c900f619b47e380b501de047c07c807500fa0aa40ae81570136097407b81b304d212641fa878b0321026e8c8809b0496126207ccea71f16039c304825c81df3f1c14083131cd6086433682510352391c44b86530392042c06b40c980ea01f414082190cda182c30080e102b6031415680ef044a0c4c04f80c904ba06a472380431f2903be14080e102b60ab403a807d018a1804302860b1f6e391c112866d021a0972070c11f07dd03361028201054d032e1078208818b0bc41798020813b04f404e8f7a817715542fd8645060e172a056c73b05f9016e02d89e48057153c009854c804b00940158657015902de49989270a02249202ec6570099004e02e82d1002602dc27589e48027004c05b85350a6e032c05d84df09d213c4062897d1dce1e943ae81ce818b3de45a483dd130a03145b6831b064a2c1c35c8a78802714dc29a850f0025032e22380128177137c05b85370a6a004c22389c8816f137c27485370a6a13c405b80bb0026143c05f87b70d5219c4773831b064a030c58040bf938a19344c940bb835a02de05b850f0a6e14d400984eb0a6601747e385cf240d02de27580b109d2)) (q (ReplayFast.packedGroup 6 0x252a00ec325064e007448c86190006007c00e80c7000a0c9c4938ee701a61e943c08924803f00740008327123d00760008003064a087c014801d0622058449c8003018e1a542788325000a3b9c3d2875d1c56250200ec33b000500063288003007e48fc01f801f0c32029c001832700020074822401f8c32000c336803f000a029c37c804101d2119432b828104320c9c00f8a3d008e293a00fc0a7000600fc1408219000a19b419386f908fe0104158865701d201ac01b804d08e611d40d8816f0046067c0e081a91256007c6e68a950b4a166c0ec870b0e2221b470680e51c36045412c40419f3a00860108000807f0c941938651123100f62438a7514a6176c16b402f9f8e000a00cc325064e00a448c80290ca2001419289410032000c1928939107205848fb4029a47e000a013c32d0666422449a400f864a0112002c00309a60c9419389190006021c0b98081098e037a001c057063625e400186190636015400284f712d900160018619008202fc481831b001e001424385c112ca2c7402980711f71003e18d805712f10016001831b00aa268c59e8b308007010402a80bf00ae0c6c0018027000a00bc4b28ee7007a1e9402f8e27001e27243b580951585003e00788e11581003e2818978800b0c6c4818057017e01540208003004e09fc203800509d2259477387ad0ef200f4014819b030a027415681b1001d00f62f0803d007d00a602a831b00ae240c05f80410006009c00284e912ca3b9c3d28e2700be00a44e48b0b0c7e395a014c7a50eba1eac39e87ad0e82178413f80291d5201a42818973242a2c3a014cb1f08d247d42ab81610d0a2cfa002c2e30052013c4b280050092017e5988b410a062c42027c0eb080e02e40338b230d6901262f08005007f2cc458e83dd1621001677387ab0e9e1eb43a085e1007a13c40028ea90c7e38b402440059392001458f403d8bc23ee44e48f79163d00a6075819b007e3fe416382cb007a14940688d2f04d2013c2f68028807b1c84203805f0a7a00f202fc50701660e3a013c027063602fc805896500aa000c17180571206086432f8ee70f561cf43a7896900c227245a084691ef212942788b2b00be25cc7a38faf13aa2cfa030c31b00aa010405f900b12ca17844b4802700060b8c754897300c22cc425280a520ae2c82030c2e3017e240c10c85c1156a13c402f89b9014a166422782bc80bf3a9c1cb805f1cce1722013c31b017e402c4b289030362071477387ad0ef2003e4b48fd512e100162f080608007000c00280bf0bda003c11385410c25003e13480be80070014001800f002720146d8400380060d2c6f9400f80ae00144818041064e37f419f82550196003a002c90300ae02fc009834b000a0d34020831b004e0cfc134838f121a060c6cc4027932a181c32d8974800b09a400240139206010405f805700ca004c29f8543004e0032032cde7067e09a41c7890d1b9e060c6d0400f801e35c2020c31b06820cb405f8057120643b410d804104d22aac75991e312ca25cc74f81b1058225c2020c0411681003e0078d5080ab015c481831b00ca022430c90ed039a0152044c32d017e015c48190ed23b2028c01f406580ca2fc2038c5db1635019618d806512d101a613f863f0f5601c42b4406580ae0194481831b094a2cac0288b3c80cb02fc481831b00ca04f402985ad0111019603480bf0bda240c18d8b3d111a01444b28b25156201945874069817e240c18d8b3d0bb622344b282bf03463ee42cc84f100d2012401540578636015a065c1831219005e22780168193031c34d8ea2818f18a492540759eaa25f2003c00700e9016e003805a818b001c78a400b800e002a060c007046102c600380b0817f001c16d40b5800e2282056c0071e2502ae00387fa8153001c3fb40a7800e1a7a050c0071375027e003899c8133001c4b04097800e2782047c007138d023600389ac8117001c4bb4083800e277a03fc007129101f600384ee80f7001c4c5406d800e24c202ec00713b1013e10d825d058e0cfa01ec38f05a6022c2e74033800e111c03d401780b23a9c1cb850f03c500460b78f4480132794003c009000e004403e892e802300440048007144e013c17389ec802302640038309001200445188b3d143900461848619002e0c0401e80110012001c33383310ab21d94019805d242e25f40468bdd08ca03a202ec009006601740038a2680bb001c02789ec806700f4008801706620c24372831701420c2490b806c802f00240038309002e281c59e8a02802f3f1c008803d002e020c03f8009000e00cc575862300ba002400382208107002400386e506663f1c48d407f8012001c1849217167a284478686e4807b0024003808f124d00ce4fd85a913d1004601e8009811e0024019831912d100260049217014d0026004808f00fa2712004c0091f8e02a2004c09f012e0024008807f01061b92008c09f01520024008807f812e0c2459e89e28023086423486670dca13dc5ee832d06621d94008807e812f01f400382e7012e251a054c0a705ce027c00480a7015212a44f140a98cfe1b9478690ec814f0c2419180a1967a251a04fc30900db2cf44c4405d95361f9a00ec281043206140bd805d0039011e026804702c201b204dc4a5134502660048007011e129c2518033144e0c6458e4083a192) (ReplayFast.packedGroup 5 0x5e00b8082803b030435c807f0be6087c33680050132002419986490ca20a3c010807b010a000c2ff8e850f721c5c483801d00c6023c00387770119007600480990c920ccc2ff8e850f761d141e38619087a01e405e826903a2030410f825c801300140044019800201b2009c4b70002004c047801900a201fc3b483170115006605084a50119004e0008096802303140288006801f2cf404b40058066025c59e808c8007027c000c327000a00444938003001e00440008327019224ca007c011064e003c0098f550031004e31f892e801f000c007816b0cfe00440028325064e0c6c009801d123200941408fdb123608841c489d7007613c405b83970931007600781610f6e12ac00cc011064e248a009c011064e2482007c01100063e740074011803e000c0378325003a251c00880130002000c328821f02c2009c00c8938803b007c0178003051e087c336802b0039007e00880130006194400f8f2b02c202bc281897b1072263a00fc011002619441928947003e18fc03a8a6e803f0c9400880131d3a24ea008c02f00261944002832500222964111801f14f617fc16e8a0c803f004c0028325005e004452c833305ca251c000800300462a8c00f8fef152e005c5524023851e19b401080310f6900862f9821f051a08a40df802d0e99007e00283250022026c4a34011800600bc147821f0cda00ac008801d80620842008c0031ec60cb40028281002200bc01583250ca2030c009801d008604443298ea9138500760018f63065a00141928651018600bc009867f0c8e03447cc40198bc23a743638fb91d521194127894500b224ea009c0031f8e006400980b5135d004e001801900460c941774001864e0c9400180050002007400f8029014e004c4a38a7314e229e431f84f70d5e05847a28e2f00de0a1c19683390079004e0018327000a000400e801f0052029c33682811e563d8c008801300fa1be401b80208053036c508401f803a029c00080050006007c01480131f3900a619380050052000c00f801d1fb60b8c196803f0c32121c499403f8bc2272451b8a3d0c7e0ae47dc8ead0f2a285c2288b61147500a60148003000a000400e80a7003e3cac009828100221ae47b1866d064a0c9c03e89a30df200dc824837f1e6a012a01bc21902120b1c06e402980060014000801d014e007c795801302c23d8c10c866d0052042423286c680270fbc03e8177002500a6001801d003e029c011c0211e55007e00e80a7001e1864192800512820c9477387a51c4e000c01191b1065a007a011c003043e0bdc011832d068a0d041888da502f637ca011c3251dce1e94713801f8d12))) (q (q (ReplayFast.packedGroup 4 0x38d404784690f66020c2aa8faf1e7a02ec01c827300ba179403f855700d900460468097001212a430c80b1000e47940474003812e02340b087b90f6e001c23f80090c7e001415880ab01521714048801300f6004410c81cd04fe023c8ee816307960f3425c827b00061a8c36f812b167a143c2748f1d1b1e34bc07a4013800e0f1c1e480031c6a023a008c08d000e002404b863f00fe09dc249800fa0da023a006c007000a00242ff85fb00061ecc04140078142001c046400b8bd600d40394005811a00140508007894a025a002c08d001e0264060800b0bd6007c3db8e9b001a001400a8077011e000c00383cb0025002e046800b00ba0264004833300f6004400a8097011e068c00b80b0802301ec060800d011a026400483330c321b94269808e801b0234005805d01820264004833300fe00342328469011e1da430c8f7312b201ec00185dd08f21cfc69f400d8012192433084ad06461edc00c85ed003d002e04c80c10bce007c3db8e9b003a002c03f8159078a003400880138182004c0478f9d02c2130c234808c8023030400e800b00fe00140538040801b03041128009001a186405684fd0236000a006c4f1018200140048011089e0a0400d800c803f00241998a0d0ebe17fc001815907b202b4002800906661d7c343805b000e) (ReplayFast.packedGroup 2 0x584008807b001e0024058808d08d2000c3db8e9b0976058c0b2808d08d212dc008807b0006025c3dc874f0f761dfc3db8007000a0ac40048661015602a427880ad0f663c74274808307020dbc7d7858701260da413d81d506b21a9a008c003012e02340b087b90e7a1eec3bc8007001218fc00286610022)) (q (ReplayFast.packedGroup 1 0x14001808b1fa605843db8e9b1ca6002c007808e8007001c04780030f6e3a6c18c806d0ca2003e03d91f50119001e0028007039a0c5c03f4003800e) (ReplayFast.packedGroup 0 0x40028fc70012025c31f800d00063a14198808a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27049 : (runProg 6 (evenMask 217) (s27049,get4 s27049 0) p27049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h58 h64 h78 h79 h87 h96 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27049 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4120 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),Z5101,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,Z5837,Z1971,Z1971⟩,⟨(R u120 Z2899 120),(R Z7807 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4476 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),Z5368,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2194 44),Z6222,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3230⟩,⟨⟨(R u1 Z404 1),(R Z4700 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,Z5524,Z1447,Z1447⟩,⟨Z2413,(R Z6529 u64 64),Z2413,Z2413⟩,Z3493⟩,⟨⟨(R u78 Z687 78),(R (R Z4994 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1765,Z5718,Z1765,Z1765⟩,⟨Z2623,(R Z7157 u64 64),Z2623,Z2623⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4178 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R Z5150 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2004,Z5970,Z2004,Z2004⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z219 65),Z4546,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1330,Z5390,Z1330,Z1330⟩,⟨Z2241,Z6314,Z2241,Z2241⟩,Z3318⟩,⟨⟨(R Z490 u106 106),(R (R Z4910 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u30 Z1509 30),Z5551,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2450 u79 79),(R Z6650 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3596⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5753 u106 106),Z1818,Z1818⟩,⟨Z2675,(R Z7440 u46 46),Z2675,Z2675⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4294,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1123 u94 94),Z5172,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u56 56),Z6054,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z303 u15 15),(R Z4582 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1367,Z5420,Z1367,Z1367⟩,⟨(R Z2320 u46 46),Z6390,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3375⟩,⟨⟨(R u4 Z548 4),(R (R Z4944 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5585 u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2495,(R Z6710 u64 64),Z2495,Z2495⟩,Z3675⟩,⟨⟨Z899,(R (R Z5030 u15 15) u79 79),Z899,Z899⟩,⟨(R u68 Z1863 68),(R Z5773 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R Z7551 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4359 u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R u87 Z1180 87) u119 119),Z5328,(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨(R u120 Z2076 120),Z6142,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z361 68),(R Z4638 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1393,Z5473,Z1393,Z1393⟩,⟨Z2382,Z6462,Z2382,Z2382⟩,Z3425⟩,⟨⟨Z599,(R (R Z4964 u15 15) u79 79),Z599,Z599⟩,⟨(R u65 Z1698 65),Z5682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3737⟩,⟨⟨(R u87 Z954 87),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1919,Z5802,Z1919,Z1919⟩,⟨(R u53 Z2761 53),(R (R Z7684 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4088 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4142,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),Z5113,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,(R Z5860 u124 124),Z1975,Z1975⟩,⟨(R u120 Z2904 120),(R Z7822 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z181 1),Z4506,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1276 121),(R Z5374 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6238,Z2226,Z2226⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4707,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,Z5533,Z1473,Z1473⟩,⟨Z2428,Z6570,Z2428,Z2428⟩,Z3505⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1787,Z5725,Z1787,Z1787⟩,⟨Z2648,(R Z7264 u64 64),Z2648,Z2648⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4188,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5155 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z5986,Z2010,Z2010⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z249 u14 14),Z4552,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1337 u94 94),Z5396,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 Z2254 44),(R Z6334 u46 46),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3331⟩,⟨⟨Z517,(R (R Z4914 u15 15) u79 79),Z517,Z517⟩,⟨(R u30 Z1518 30),Z5557,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u44 Z2459 44),Z6666,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R (R Z5758 u106 106) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u56 56),(R Z7475 u46 46),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4306,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1127 u94 94),Z5182,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2059 120),Z6078,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z329 u79 79),Z4592,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1373,Z5430,Z1373,Z1373⟩,⟨Z2325,Z6406,Z2325,Z2325⟩,Z3382⟩,⟨⟨(R u4 Z557 4),(R (R Z4950 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1612 32),Z5662,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2502 u108 108),(R Z6828 u64 64),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3690⟩,⟨⟨Z913,(R (R Z5035 u15 15) u79 79),Z913,Z913⟩,⟨(R u53 Z1879 53),(R Z5781 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z7617 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4062 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4380,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z5334,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u57 Z2089 57),(R Z6166 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z371 68),Z4651,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1401 32),(R Z5485 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u78 Z2389 78),Z6484,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3441⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4969 u15 15) u79 79) u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1712,Z5688,Z1712,Z1712⟩,⟨(R Z2582 u58 58),(R Z7021 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3753⟩,⟨⟨Z967,Z5076,Z967,Z967⟩,⟨Z1937,(R Z5814 u124 124),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7704 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,(R (R Z4096 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4150 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z5135 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,(R Z5867 u124 124),Z1982,Z1982⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z7832 u64 64),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4516 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1288,(R (R Z5379 u106 106) u124 124),Z1288,Z1288⟩,⟨Z2233,Z6270,Z2233,Z2233⟩,(R Z3258 u119 119)⟩,⟨⟨Z436,(R Z4726 u124 124),Z436,Z436⟩,⟨(R Z1497 u94 94),(R Z5539 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2433,(R Z6614 u46 46),Z2433,Z2433⟩,Z3553⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5003 u15 15) u79 79),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1802,Z5731,Z1802,Z1802⟩,⟨(R Z2661 u119 119),(R Z7292 u64 64),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4274 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5162 u124 124),Z1082,Z1082⟩,⟨Z2021,Z6006,Z2021,Z2021⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z256 78),(R Z4563 u106 106),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1341,Z5401,Z1341,Z1341⟩,⟨(R u44 Z2266 44),Z6350,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3351⟩,⟨⟨Z529,(R (R Z4919 u15 15) u79 79),Z529,Z529⟩,⟨(R u32 Z1557 32),(R Z5563 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6694 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3635⟩,⟨⟨Z864,(R (R Z5021 u15 15) u79 79),Z864,Z864⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z5762 u106 106),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u120 Z2704 120),(R (R Z7485 u46 46) u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4328,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1160 87),Z5192,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2065,(R Z6100 u64 64),Z2065,Z2065⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z340 4),Z4604,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1379,Z5456,Z1379,Z1379⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,Z3412⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R (R Z4955 u15 15) u79 79),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨(R u32 Z1623 32),(R Z5667 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2507,(R (R Z6880 u46 46) u64 64),Z2507,Z2507⟩,Z3710⟩,⟨⟨Z917,(R (R Z5040 u15 15) u79 79),Z917,Z917⟩,⟨(R u117 Z1903 117),(R Z5788 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z7642 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4067 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4395,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u120 Z1224 120),Z5355,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2121 121),Z6182,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u68 Z378 68),Z4670,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1422,Z5493,Z1422,Z1422⟩,⟨Z2401,Z6498,Z2401,Z2401⟩,Z3469⟩,⟨⟨(R u78 Z634 78),(R (R Z4973 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1735,(R Z5705 u124 124),Z1735,Z1735⟩,⟨Z2602,(R (R Z7033 u46 46) u64 64),Z2602,Z2602⟩,Z3763⟩,⟨⟨(R u4 Z978 4),Z5082,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1951,Z5821,Z1951,Z1951⟩,⟨(R u117 Z2785 117),(R Z7722 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4102 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4158,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u23 23),Z5141,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1995,Z5954,Z1995,Z1995⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7842 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u65 Z208 65),Z4528,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,Z5383,Z1302,Z1302⟩,⟨(R Z2237 u108 108),Z6298,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3293⟩,⟨⟨Z464,(R (R Z4905 u15 15) u79 79),Z464,Z464⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5544 u106 106),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2441,Z6630,Z2441,Z2441⟩,Z3581⟩,⟨⟨(R u78 Z797 78),(R (R Z5007 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1813,Z5745,Z1813,Z1813⟩,⟨Z2666,(R Z7430 u46 46),Z2666,Z2666⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4285,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u30 Z1093 30),Z5166,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2029 u119 119),(R Z6026 u64 64),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z274 78),(R Z4572 u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1358,Z5407,Z1358,Z1358⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,Z3357⟩,⟨⟨Z543,(R (R Z4940 u15 15) u79 79),Z543,Z543⟩,⟨Z1592,(R Z5569 u124 124),Z1592,Z1592⟩,⟨Z2488,Z6702,Z2488,Z2488⟩,Z3647⟩,⟨⟨Z888,(R (R (R Z5026 u15 15) u79 79) u124 124),Z888,Z888⟩,⟨(R u68 Z1851 68),(R Z5768 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),(R Z7511 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4348,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1172 87),Z5319,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u120 Z2070 120),Z6118,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u4 Z347 4),Z4620,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1387,(R Z5467 u106 106),Z1387,Z1387⟩,⟨Z2347,(R Z6446 u64 64),Z2347,Z2347⟩,Z3418⟩,⟨⟨(R u68 Z583 68),(R (R Z4959 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1680,Z5675,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3729⟩,⟨⟨Z941,(R (R Z5045 u15 15) u79 79),Z941,Z941⟩,⟨(R u117 Z1911 117),Z5794,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7672 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,(R (R Z4080 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4418,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1248 57),Z5362,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6202,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u1 Z389 1),(R Z4682 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5502,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2406,Z6510,Z2406,Z2406⟩,Z3475⟩,⟨⟨(R u78 Z680 78),(R (R Z4978 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1761,(R Z5710 u106 106),Z1761,Z1761⟩,⟨Z2609,Z7115,Z2609,Z2609⟩,Z3780⟩,⟨⟨(R u4 Z986 4),Z5087,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,Z5826,Z1961,Z1961⟩,⟨(R u117 Z2789 117),(R Z7786 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4114 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R Z5105 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,(R Z5851 u124 124),Z1972,Z1972⟩,⟨(R u120 Z2901 120),(R (R Z7814 u46 46) u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z175,Z4480,Z175,Z175⟩,⟨(R u121 Z1270 121),(R Z5370 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2196 44),Z6226,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3231⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),Z5525,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2415,(R Z6530 u64 64),Z2415,Z2415⟩,Z3495⟩,⟨⟨(R u78 Z689 78),(R (R Z4995 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1771,(R Z5722 u124 124),Z1771,Z1771⟩,⟨Z2634,(R (R Z7169 u46 46) u64 64),Z2634,Z2634⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4180 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5151 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2005,Z5974,Z2005,Z2005⟩,(R u121 Z2934 121)⟩,⟨⟨Z225,Z4548,Z225,Z225⟩,⟨Z1334,Z5391,Z1334,Z1334⟩,⟨(R u44 Z2243 44),Z6318,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3319⟩,⟨⟨Z493,(R (R (R Z4911 u15 15) u79 79) u106 106),Z493,Z493⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5552,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R Z2451 u79 79),(R Z6652 u64 64),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3603⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),(R Z5754 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z7441,Z2680,Z2680⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4296,Z88,Z88⟩,⟨(R Z1124 u94 94),Z5173,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u56 56),Z6058,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4584 u106 106),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1368,Z5423,Z1368,Z1368⟩,⟨Z2321,Z6394,Z2321,Z2321⟩,Z3376⟩,⟨⟨(R u4 Z551 4),(R (R Z4945 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5586,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2496,(R Z6712 u64 64),Z2496,Z2496⟩,Z3677⟩,⟨⟨Z901,(R (R Z5031 u15 15) u79 79),Z901,Z901⟩,⟨(R Z1865 u108 108),(R Z5777 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2729 53),(R Z7556 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3950⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4364,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u87 Z1181 87) u119 119),Z5329,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2078,Z6146,Z2078,Z2078⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z365 68),(R Z4640 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨(R u78 Z2383 78),Z6466,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3427⟩,⟨⟨Z618,(R (R Z4965 u15 15) u79 79),Z618,Z618⟩,⟨(R u65 Z1700 65),(R Z5684 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z7008 u64 64),Z2560,Z2560⟩,Z3738⟩,⟨⟨(R u87 Z956 87),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1924,(R Z5804 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R Z7686 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4090 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4146,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z5114,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1976,(R Z5861 u124 124),Z1976,Z1976⟩,⟨(R u120 Z2905 120),(R Z7827 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z186 1),Z4508,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),(R Z5375 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6250,Z2228,Z2228⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4708,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z5534,Z1487,Z1487⟩,⟨Z2429,Z6578,Z2429,Z2429⟩,Z3506⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5000 u15 15) u79 79),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1788,Z5726,Z1788,Z1788⟩,⟨Z2649,(R Z7277 u64 64),Z2649,Z2649⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4254,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5156 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2012,Z5994,Z2012,Z2012⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z250 u14 14),(R Z4556 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1338,Z5397,Z1338,Z1338⟩,⟨(R u44 Z2256 44),Z6338,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3337⟩,⟨⟨(R Z519 u15 15),(R (R Z4915 u15 15) u79 79),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5558,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R u44 Z2461 44),(R Z6670 u64 64),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3620⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R Z5759 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u56 56),Z7476,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4308,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1128 u94 94),Z5185,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2061,(R Z6086 u46 46),Z2061,Z2061⟩,(R u57 Z3013 57)⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨Z1374,Z5447,Z1374,Z1374⟩,⟨Z2330,Z6414,Z2330,Z2330⟩,Z3384⟩,⟨⟨(R u4 Z560 4),(R (R Z4951 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5663 u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R Z2503 u108 108),(R Z6838 u64 64),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3691⟩,⟨⟨Z914,(R (R Z5036 u15 15) u79 79),Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z5782 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z7622 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4064 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4382 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z5338,(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R u57 Z2095 57),Z6170,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z372 68),Z4666,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1407 32),Z5488,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u78 Z2390 78),Z6486,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3443⟩,⟨⟨(R u78 Z631 78),(R (R Z4970 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1718,Z5691,Z1718,Z1718⟩,⟨(R Z2585 u58 58),(R Z7023 u46 46),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3754⟩,⟨⟨Z970,Z5077,Z970,Z970⟩,⟨(R Z1945 u46 46),(R Z5815 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7711 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,(R (R Z4098 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4152 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z5137,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨(R u120 (R Z2909 u119 119) 120),(R Z7837 u46 46),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4520,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1296,(R Z5380 u106 106),Z1296,Z1296⟩,⟨Z2234,(R Z6278 u46 46),Z2234,Z2234⟩,(R Z3259 u119 119)⟩,⟨⟨Z440,(R Z4728 u124 124),Z440,Z440⟩,⟨(R Z1498 u94 94),Z5541,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2435,Z6618,Z2435,Z2435⟩,Z3572⟩,⟨⟨Z758,(R (R Z5004 u15 15) u79 79),Z758,Z758⟩,⟨Z1803,Z5736,Z1803,Z1803⟩,⟨(R Z2662 u119 119),(R Z7342 u64 64),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u30 Z1087 30),Z5163,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2024 u119 119),(R Z6014 u46 46),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z262 78),(R Z4565 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1343,Z5402,Z1343,Z1343⟩,⟨(R u44 Z2267 44),Z6354,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3352⟩,⟨⟨Z535,(R (R Z4920 u15 15) u79 79),Z535,Z535⟩,⟨(R u32 Z1560 32),Z5565,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2482,(R (R Z6697 u46 46) u64 64),Z2482,Z2482⟩,Z3637⟩,⟨⟨Z882,(R (R Z5022 u15 15) u79 79),Z882,Z882⟩,⟨(R u4 Z1837 4),(R Z5763 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2705 120),(R Z7487 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4330 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1161 87),Z5315,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u120 Z2066 120),Z6102,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z341 4),(R Z4612 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨Z2344,(R Z6434 u46 46),Z2344,Z2344⟩,Z3413⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5669 u106 106) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3725⟩,⟨⟨Z932,(R (R Z5041 u15 15) u79 79),Z932,Z932⟩,⟨(R u117 Z1905 117),Z5789,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),(R Z7656 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4068 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4396,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1235,Z5356,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6186,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3196⟩,⟨⟨(R u68 Z379 68),Z4672,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1423,(R Z5496 u124 124),Z1423,Z1423⟩,⟨Z2402,Z6502,Z2402,Z2402⟩,Z3470⟩,⟨⟨(R u78 Z635 78),(R (R Z4974 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1736,(R Z5706 u124 124),Z1736,Z1736⟩,⟨Z2606,(R Z7035 u64 64),Z2606,Z2606⟩,Z3775⟩,⟨⟨(R u4 Z980 4),Z5083,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1952,Z5822,Z1952,Z1952⟩,⟨(R u117 Z2786 117),(R (R Z7729 u46 46) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R (R Z4110 u15 15) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5146,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1998,Z5958,Z1998,Z1998⟩,⟨(R u121 Z2930 121),(R (R Z7850 u46 46) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4536,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u30 Z1305 30),Z5384,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2238 u108 108),Z6302,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u120 Z3298 120)⟩,⟨⟨(R Z466 u14 14),(R (R Z4906 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5545 u106 106),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2444,(R Z6638 u46 46),Z2444,Z2444⟩,Z3585⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1814,Z5746,Z1814,Z1814⟩,⟨Z2668,Z7431,Z2668,Z2668⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4287,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z5167,Z1108,Z1108⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,(R u121 Z2981 121)⟩,⟨⟨Z277,(R (R Z4578 u106 106) u124 124),Z277,Z277⟩,⟨Z1363,Z5411,Z1363,Z1363⟩,⟨(R Z2316 u46 46),Z6374,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3359⟩,⟨⟨(R Z544 u79 79),(R (R Z4941 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u87 Z1594 87),Z5570,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2489,(R Z6705 u64 64),Z2489,Z2489⟩,Z3649⟩,⟨⟨Z892,(R (R Z5027 u15 15) u79 79),Z892,Z892⟩,⟨(R u68 Z1854 68),(R Z5769 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z7514,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4352,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R u87 Z1177 87) u119 119),Z5320,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2071,Z6122,Z2071,Z2071⟩,(R u44 Z3072 44)⟩,⟨⟨(R u4 Z351 4),Z4622,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1389,(R Z5468 u106 106),Z1389,Z1389⟩,⟨Z2376,(R Z6448 u64 64),Z2376,Z2376⟩,Z3420⟩,⟨⟨(R u68 Z586 68),(R (R Z4960 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R Z5677 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3732⟩,⟨⟨(R Z942 u23 23),(R (R Z5046 u15 15) u79 79),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u117 Z1913 117),Z5795,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z7675,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R (R Z4082 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4419,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),Z5365,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2151 44),Z6206,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u1 Z392 1),(R Z4683 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1444 u124 124),(R Z5506 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2407,(R Z6517 u46 46),Z2407,Z2407⟩,Z3488⟩,⟨⟨(R u78 Z682 78),(R (R Z4991 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1762 u106 106),(R (R Z5714 u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,(R Z7117 u64 64),Z2610,Z2610⟩,Z3782⟩,⟨⟨(R u4 Z987 4),Z5090,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,Z5827,Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z7792 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4115 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4130,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1004 68),Z5108,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,Z5852,Z1973,Z1973⟩,⟨(R u120 Z2902 120),(R Z7816 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u1 Z176 1),Z4496,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2198 44),(R Z6230 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1453 30),Z5530,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2418,(R Z6531 u64 64),Z2418,Z2418⟩,Z3498⟩,⟨⟨(R u78 Z691 78),(R (R Z4996 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1777,Z5723,Z1777,Z1777⟩,⟨Z2635,(R Z7226 u64 64),Z2635,Z2635⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4182,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5152 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2007,Z5978,Z2007,Z2007⟩,(R u121 Z2936 121)⟩,⟨⟨Z228,Z4550,Z228,Z228⟩,⟨(R Z1335 u94 94),Z5392,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u44 Z2245 44),Z6322,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3323⟩,⟨⟨(R Z514 u15 15),(R (R Z4912 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5553,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R Z2453 u79 79),(R Z6658 u46 46),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3613⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1825 4),(R Z5755 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,(R Z7443 u64 64),Z2681,Z2681⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4302 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,Z5176,Z1125,Z1125⟩,⟨(R Z2056 u56 56),Z6070,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u87 Z317 87),(R Z4586 u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1370,Z5424,Z1370,Z1370⟩,⟨Z2322,(R Z6398 u64 64),Z2322,Z2322⟩,Z3378⟩,⟨⟨(R u4 Z554 4),(R (R Z4947 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5660 u124 124),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2500,(R Z6730 u64 64),Z2500,Z2500⟩,Z3684⟩,⟨⟨Z908,(R (R (R Z5033 u15 15) u79 79) u124 124),Z908,Z908⟩,⟨Z1871,(R Z5778 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2731 53),(R Z7566 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z4052 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4366,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,(R Z5330 u106 106),Z1182,Z1182⟩,⟨Z2083,(R Z6154 u46 46),Z2083,Z2083⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z366 68),Z4644,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1395 32),(R Z5478 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u78 Z2384 78),Z6470,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3428⟩,⟨⟨Z619,(R (R Z4967 u15 15) u79 79),Z619,Z619⟩,⟨(R u65 Z1703 65),Z5686,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z7015 u64 64),Z2576,Z2576⟩,Z3739⟩,⟨⟨Z958,(R (R Z5056 u15 15) u79 79),Z958,Z958⟩,⟨Z1925,Z5805,Z1925,Z1925⟩,⟨(R u53 Z2763 53),(R Z7687 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4092 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4148,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R Z5128 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R u120 (R Z2906 u119 119) 120),(R (R Z7829 u46 46) u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u1 Z187 1),Z4510,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u121 Z1279 121),(R Z5376 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6262,Z2230,Z2230⟩,Z3237⟩,⟨⟨(R u65 Z430 65),(R Z4722 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u94 94),Z5535,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2430,Z6602,Z2430,Z2430⟩,Z3521⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5001 u15 15) u79 79),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1789,(R Z5729 u124 124),Z1789,Z1789⟩,⟨Z2659,(R Z7282 u64 64),Z2659,Z2659⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5157,Z1076,Z1076⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z253 u14 14),(R Z4560 u106 106),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1339 u94 94),Z5398,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u44 Z2258 44),Z6342,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3339⟩,⟨⟨Z522,(R (R Z4916 u15 15) u79 79),Z522,Z522⟩,⟨Z1553,Z5559,Z1553,Z1553⟩,⟨Z2463,(R Z6690 u46 46),Z2463,Z2463⟩,Z3623⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z5760 u106 106),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u120 Z2693 120),(R Z7478 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4310,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1157 87),Z5186,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u120 Z2062 120),Z6094,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z335 4),Z4599,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1375,(R Z5451 u124 124),Z1375,Z1375⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,Z3385⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z4952 u15 15) u79 79),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5665 u106 106),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R Z2505 u108 108),(R Z6868 u64 64),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3692⟩,⟨⟨Z915,(R (R Z5037 u15 15) u79 79),Z915,Z915⟩,⟨(R u53 Z1888 53),(R (R Z5786 u106 106) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),(R (R Z7629 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4065 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4390,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u120 (R u87 Z1218 87) 120),Z5339,(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨(R u57 Z2100 57),Z6174,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z373 68),Z4667,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1412 32),Z5489,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u78 Z2394 78),(R Z6490 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3445⟩,⟨⟨(R u78 Z632 78),(R (R Z4971 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,Z5697,Z1729,Z1729⟩,⟨Z2600,(R Z7026 u64 64),Z2600,Z2600⟩,Z3756⟩,⟨⟨(R u4 Z973 4),(R Z5078 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),Z5816,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7717 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,(R (R Z4100 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4154,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5138 u106 106),Z1023,Z1023⟩,⟨Z1985,(R Z5872 u124 124),Z1985,Z1985⟩,⟨(R u120 (R Z2910 u119 119) 120),(R (R Z7839 u46 46) u64 64),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u65 Z206 65),Z4524,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 Z1299 30),(R Z5381 u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2235,Z6286,Z2235,Z2235⟩,(R Z3263 u119 119)⟩,⟨⟨(R Z461 u14 14),Z4730,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1499,(R Z5542 u106 106),Z1499,Z1499⟩,⟨Z2438,Z6622,Z2438,Z2438⟩,Z3574⟩,⟨⟨(R u32 Z778 32),(R (R Z5005 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1805,Z5737,Z1805,Z1805⟩,⟨Z2663,(R Z7410 u64 64),Z2663,Z2663⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4276 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5164,Z1088,Z1088⟩,⟨(R Z2026 u119 119),Z6018,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z263 78),(R Z4567 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1349,Z5403,Z1349,Z1349⟩,⟨(R u44 Z2268 44),Z6358,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3353⟩,⟨⟨(R Z540 u79 79),(R (R Z4937 u15 15) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1566,Z5566,Z1566,Z1566⟩,⟨Z2483,(R (R Z6698 u46 46) u64 64),Z2483,Z2483⟩,Z3641⟩,⟨⟨Z885,(R (R Z5023 u15 15) u79 79),Z885,Z885⟩,⟨(R u44 (R u4 Z1838 4) 44),(R (R Z5765 u106 106) u124 124),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R Z2716 u124 124),(R Z7488 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4332 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1163 87),Z5316,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2067,Z6110,Z2067,Z2067⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z345 4),Z4616,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1384,(R Z5461 u124 124),Z1384,Z1384⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,Z3415⟩,⟨⟨(R u68 Z577 68),(R (R Z4957 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,(R Z5671 u106 106),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3726⟩,⟨⟨(R Z938 u23 23),(R (R Z5042 u15 15) u79 79),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1907 117),Z5790,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z7659 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4076 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4398,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),Z5357,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6190,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3205⟩,⟨⟨Z384,Z4674,Z384,Z384⟩,⟨(R Z1441 u96 96),Z5498,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2403,Z6506,Z2403,Z2403⟩,Z3471⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4976 u15 15) u79 79) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1744,Z5707,Z1744,Z1744⟩,⟨Z2607,(R Z7036 u64 64),Z2607,Z2607⟩,Z3776⟩,⟨⟨(R u4 Z982 4),(R Z5085 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,Z5823,Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R Z7775 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R (R Z4112 u15 15) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R Z5148 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z214 65),(R Z4543 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1328,(R Z5387 u124 124),Z1328,Z1328⟩,⟨(R Z2239 u108 108),Z6305,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u78 Z472 78),(R (R Z4907 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u30 Z1505 30),(R (R Z5548 u106 106) u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2448,Z6642,Z2448,Z2448⟩,Z3591⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5010 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1815,(R Z5750 u124 124),Z1815,Z1815⟩,⟨Z2669,(R Z7433 u64 64),Z2669,Z2669⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4288,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R Z5169 u124 124),Z1114,Z1114⟩,⟨Z2032,Z6042,Z2032,Z2032⟩,Z2999⟩,⟨⟨Z281,(R (R Z4579 u106 106) u124 124),Z281,Z281⟩,⟨Z1364,(R Z5416 u124 124),Z1364,Z1364⟩,⟨(R Z2318 u46 46),Z6378,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3372⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u87 Z1597 87),Z5571,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2490,(R Z6706 u64 64),Z2490,Z2490⟩,Z3651⟩,⟨⟨Z895,(R (R Z5028 u15 15) u79 79),Z895,Z895⟩,⟨(R u68 Z1857 68),(R (R Z5771 u106 106) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R Z7538 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4357 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R u87 Z1178 87) u119 119),Z5325,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R u120 Z2072 120),Z6126,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u4 Z352 4),Z4624,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1390,(R (R Z5470 u106 106) u124 124),Z1390,Z1390⟩,⟨Z2377,Z6450,Z2377,Z2377⟩,Z3422⟩,⟨⟨(R u68 Z589 68),(R (R Z4961 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),Z5680,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩,⟨⟨(R u87 Z944 87),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u117 Z1914 117),Z5800,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),(R Z7677 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4420,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1256,Z5366,Z1256,Z1256⟩,⟨(R (R Z2161 u46 46) u58 58),Z6210,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u1 Z395 1),Z4688,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5507 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2409,(R Z6518 u46 46),Z2409,Z2409⟩,Z3489⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1763 u106 106),(R Z5716 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,(R Z7127 u64 64),Z2611,Z2611⟩,Z3787⟩,⟨⟨(R u4 Z989 4),(R Z5092 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1965,Z5831,Z1965,Z1965⟩,⟨(R u53 Z2818 53),(R (R Z7793 u46 46) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4116 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R Z5112 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,Z5856,Z1974,Z1974⟩,⟨(R u120 Z2903 120),(R Z7819 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4504 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1274 121),(R Z5373 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6234,Z2207,Z2207⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4705,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5531,Z1464,Z1464⟩,⟨(R Z2423 u15 15),(R Z6532 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3500⟩,⟨⟨(R u78 Z693 78),(R (R Z4997 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1782,Z5724,Z1782,Z1782⟩,⟨Z2639,(R Z7237 u64 64),Z2639,Z2639⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4186,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5154 u106 106) u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2008,Z5982,Z2008,Z2008⟩,(R u121 Z2937 121)⟩,⟨⟨Z244,Z4551,Z244,Z244⟩,⟨(R Z1336 u94 94),(R Z5394 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u44 Z2248 44),Z6326,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3325⟩,⟨⟨(R Z515 u15 15),(R (R Z4913 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5556 u124 124),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2454,Z6662,Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z5756 u106 106),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R Z2689 u56 56),(R Z7467 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4303 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1126 u94 94),Z5177,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,Z6074,Z2058,Z2058⟩,(R u57 Z3011 57)⟩,⟨⟨(R u87 Z323 87),(R Z4588 u106 106),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1372,(R Z5428 u124 124),Z1372,Z1372⟩,⟨Z2323,Z6402,Z2323,Z2323⟩,Z3380⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨(R u32 Z1611 32),Z5661,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2501 u108 108),(R Z6805 u64 64),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3689⟩,⟨⟨Z911,(R (R Z5034 u15 15) u79 79),Z911,Z911⟩,⟨(R u53 Z1874 53),(R (R Z5780 u106 106) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z7604 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z4058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4368,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5333,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u57 Z2086 57),Z6162,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z367 68),Z4648,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1400 32),Z5479,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2388,(R Z6478 u46 46),Z2388,Z2388⟩,Z3430⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4968 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1706,Z5687,Z1706,Z1706⟩,⟨(R Z2581 u58 58),(R Z7018 u46 46),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3741⟩,⟨⟨(R u87 Z961 87),Z5074,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1936,(R Z5808 u124 124),Z1936,Z1936⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7701 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R (R Z4094 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4149 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),Z5130,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,(R Z5866 u124 124),Z1981,Z1981⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z7831 u64 64),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u1 Z192 1),Z4512,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u121 Z1280 121),(R Z5377 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6266,Z2232,Z2232⟩,Z3247⟩,⟨⟨(R u65 Z431 65),(R Z4724 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u94 94),Z5536,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2432,Z6606,Z2432,Z2432⟩,Z3550⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z5002 u15 15) u79 79) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1799,Z5730,Z1799,Z1799⟩,⟨(R Z2660 u119 119),(R Z7287 u46 46),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1081 30),Z5158,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2018,Z6002,Z2018,Z2018⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z254 u14 14),(R Z4561 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1340 u94 94),(R Z5400 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u44 Z2264 44),(R Z6346 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3341⟩,⟨⟨Z523,(R (R (R Z4918 u15 15) u79 79) u124 124),Z523,Z523⟩,⟨(R u32 Z1554 32),Z5560,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u44 Z2472 44),(R Z6692 u46 46),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3632⟩,⟨⟨Z859,(R (R (R Z5020 u15 15) u79 79) u106 106),Z859,Z859⟩,⟨(R u4 Z1834 4),(R Z5761 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2698 120),(R Z7483 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4312,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5191 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u120 Z2064 120),(R Z6098 u64 64),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z339 4),Z4600,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨Z2336,Z6422,Z2336,Z2336⟩,Z3386⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R Z4954 u15 15) u79 79),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5666 u106 106),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2506 u108 108),(R Z6873 u64 64),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3696⟩,⟨⟨Z916,(R (R (R Z5039 u15 15) u79 79) u124 124),Z916,Z916⟩,⟨(R u117 Z1900 117),(R (R Z5787 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R Z7639 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4066 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4394,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u120 Z1221 120),Z5352,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2102 57),Z6178,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3158⟩,⟨⟨(R u68 Z377 68),Z4668,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1418,Z5492,Z1418,Z1418⟩,⟨(R Z2395 u106 106),(R Z6492 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3446⟩,⟨⟨(R u78 Z633 78),(R (R Z4972 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1734,Z5701,Z1734,Z1734⟩,⟨Z2601,(R Z7031 u46 46),Z2601,Z2601⟩,Z3762⟩,⟨⟨(R u4 Z976 4),Z5081,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),Z5817,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),Z7720,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4101 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4156,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),Z5140,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,Z5923,Z1986,Z1986⟩,⟨(R u57 Z2921 57),(R Z7841 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4526,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u30 Z1300 30),Z5382,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2236 u108 108),Z6294,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z462 u14 14),Z4732,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5543 u106 106),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2439,(R Z6626 u64 64),Z2439,Z2439⟩,Z3575⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5006 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1808,(R Z5740 u124 124),Z1808,Z1808⟩,⟨(R Z2665 u119 119),Z7428,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4282,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u30 Z1090 30),Z5165,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2028 u119 119),Z6022,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z268 78),(R Z4568 u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1350,Z5406,Z1350,Z1350⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,Z3355⟩,⟨⟨(R Z541 u79 79),(R (R Z4938 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u87 Z1590 87),Z5567,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2484,(R (R Z6700 u46 46) u64 64),Z2484,Z2484⟩,Z3642⟩,⟨⟨Z887,(R (R Z5024 u15 15) u79 79),Z887,Z887⟩,⟨(R u68 Z1848 68),(R Z5767 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R Z7500 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4336,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1169 87),(R Z5317 u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u120 Z2068 120),Z6114,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z346 4),Z4619,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1386,Z5463,Z1386,Z1386⟩,⟨Z2346,Z6442,Z2346,Z2346⟩,Z3417⟩,⟨⟨(R u68 Z580 68),(R (R Z4958 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z5672,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3727⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5044 u15 15) u79 79) u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 Z1909 117),(R Z5793 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z7666 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4078 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4417,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),Z5361,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6198,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3206 u94 94)⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5500 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2404,Z6509,Z2404,Z2404⟩,Z3472⟩,⟨⟨(R u78 Z679 78),(R (R Z4977 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1760 u106 106),(R Z5709 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2608,Z7087,Z2608,Z2608⟩,Z3778⟩,⟨⟨(R u4 Z984 4),Z5086,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R Z5825 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2788 117),(R Z7781 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R Z4113 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4172,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R Z5149 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2003,Z5966,Z2003,Z2003⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z218 65),(R Z4544 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1329,Z5389,Z1329,Z1329⟩,⟨(R Z2240 u108 108),Z6306,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u78 Z478 78),(R (R Z4909 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u30 Z1507 30),(R Z5550 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2449 u79 79),Z6646,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3593⟩,⟨⟨Z811,(R (R Z5011 u15 15) u79 79),Z811,Z811⟩,⟨Z1817,(R Z5751 u124 124),Z1817,Z1817⟩,⟨Z2674,Z7438,Z2674,Z2674⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4290,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1121,Z5171,Z1121,Z1121⟩,⟨Z2045,Z6046,Z2045,Z2045⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4580 u106 106) u124 124),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1366,Z5417,Z1366,Z1366⟩,⟨(R Z2319 u46 46),(R Z6386 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3373⟩,⟨⟨Z546,(R (R Z4943 u15 15) u79 79),Z546,Z546⟩,⟨(R (R Z1602 u79 79) u96 96),Z5576,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2494,(R Z6708 u64 64),Z2494,Z2494⟩,Z3671⟩,⟨⟨Z897,(R (R Z5029 u15 15) u79 79),Z897,Z897⟩,⟨(R u68 Z1860 68),(R Z5772 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2727 53),(R Z7542 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3914⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4358 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R u87 Z1179 87) u119 119),Z5326,(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨(R u120 Z2073 120),Z6138,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z353 4),Z4632,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1391,(R Z5472 u106 106),Z1391,Z1391⟩,⟨(R u78 Z2378 78),Z6458,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3424⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4963 u15 15) u79 79) u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1694 65),Z5681,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩,⟨⟨(R u87 Z948 87),(R (R Z5049 u15 15) u79 79),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u117 Z1917 117),Z5801,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z7682 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4086 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4472,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1265 121),Z5367,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,(R Z6218 u46 46),Z2189,Z2189⟩,Z3211⟩,⟨⟨(R u1 Z398 1),Z4692,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5508,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2412,Z6526,Z2412,Z2412⟩,Z3491⟩,⟨⟨(R u78 Z685 78),(R (R Z4993 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1764 u106 106),Z5717,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,(R Z7144 u64 64),Z2613,Z2613⟩,Z3789⟩,⟨⟨(R u4 Z990 4),Z5095,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,(R Z5836 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2820 53),(R Z7802 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4118 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27049 ok27049)
