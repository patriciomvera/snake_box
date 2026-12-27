import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s34941 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 127557308317776) (lf 90117)) (node (lf 12416524453) (lf 1135039056553410672) (lf 12416524453) (lf 12416524453)) (node (lf 1513271053890756624) (lf 8412724223781565628506) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389501029) (lf 107761669537806) (lf 8389501029) (lf 8389501029))) (node (node (lf 1384601) (lf 3506557) (lf 1384601) (lf 1384601)) (node (lf 131404458746023) (lf 8855473077860397006892) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609976533143) (lf 1022413881966198798) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 87970996813846) (lf 2007219) (lf 2007219))) (node (node (lf 151734014066692) (lf 102266661453831) (lf 151734014066692) (lf 151734014066692)) (node (lf 136901614280873) (lf 102266661453878) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025195735) (lf 1022431475763118118) (lf 123710025195735) (lf 123710025195735)) (node (lf 1007707) (lf 91270202834976) (lf 1007707) (lf 1007707))) (node (node (lf 1319065) (lf 1008923973335646294) (lf 1319065) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 1026940568519524406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 90169349013516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277079) (lf 127554489745446) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3244381) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 9150368781461153497132) (lf 11745452195) (lf 11745452195)) (node (lf 16174948497) (lf 9372081016405773746266) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 10066509844) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 98967590330412) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914660876304) (lf 1144013273076580398) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691900407449987498008) (lf 15235268628) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980582645) (lf 855785094336938006) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893719) (lf 136351522422789) (lf 5972893719) (lf 5972893719)) (node (lf 102816351084699) (lf 1144016572014116922) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 124806918537272) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105000128748) (lf 7674737335355692335136) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10773096719422698307588) (lf 1035947770123173978) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416069) (lf 1135033558256894006) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 122055186694156) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 127555160834096) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 1026915279751790636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 972874282441244692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140973581) (lf 1035922481221517356) (lf 1140973581) (lf 1140973581)) (node (lf 3691405331) (lf 8855274920576303972398) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930329) (lf 1022439171270885398) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800663) (lf 999881586957320214) (lf 8523800663) (lf 8523800663))) (node (node (lf 6107389979) (lf 125353386082358) (lf 6107389979) (lf 6107389979)) (node (lf 12819308705) (lf 1080987067951743072) (lf 12819308705) (lf 12819308705)) (node (lf 827491) (lf 15235416144) (lf 827491) (lf 827491)) (node (lf 3293443) (lf 999889283538452516) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 1117015860944044037) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107521091) (lf 8412724206189379584058) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803241) (lf 82472901722126) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 13153894460) (lf 3506487) (lf 3506487)))) (node (node (node (lf 598033) (lf 3391859) (lf 598033) (lf 598033)) (node (lf 11142328842871013457958) (lf 8412697176895033917484) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 52232641372183) (lf 1022401787203895308) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919390896) (lf 14898937876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 981880385204600878) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 9150593962542034059310) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453652033690) (lf 1022431475360464928) (lf 137453652033690) (lf 137453652033690)) (node (lf 13872496543863466164280) (lf 96767358402586) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214813711) (lf 1008908577555300357) (lf 2214813711) (lf 2214813711)) (node (lf 1459205866317692932) (lf 1135043457619820664) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9003074085041039229092) (lf 6124958620587021942796) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 101166210285606) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 1135032459483644004) (lf 1384489) (lf 1384489)) (node (lf 14966988943) (lf 9298276008120105762874) (lf 14966988943) (lf 14966988943)) (node (lf 614443) (lf 8191093037137563779086) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 15570813032) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 122060286967896) (lf 155655)) (node (lf 15637881001) (lf 1135043454465704056) (lf 15637881001) (lf 15637881001)) (node (lf 1843409) (lf 9298167939321234718810) (lf 1843409) (lf 1843409)) (node (lf 16980517101) (lf 999877188910809102) (lf 16980517101) (lf 16980517101))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 9372026947921477763116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191327264458147414166) (lf 124804099964942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023603) (lf 6494001593950499291158) (lf 2023603) (lf 2023603))) (node (node (lf 5838675991) (lf 119858848129114) (lf 5838675991) (lf 5838675991)) (node (lf 1116994424494424216) (lf 131953475846198) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114603743) (lf 16845684774) (lf 17114603743) (lf 17114603743)) (node (lf 2056411) (lf 8560081971703559094304) (lf 2056411) (lf 2056411))) (node (node (lf 15100813465) (lf 1080981567239487574) (lf 15100813465) (lf 15100813465)) (node (lf 15503794375) (lf 1026943867054456886) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755045) (lf 792710506405560332) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522847) (lf 101166881374256) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 963869287847215148) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 9298185957018279116896) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 828750296124751892) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988683) (lf 963864884028997637) (lf 11610988683) (lf 11610988683)) (node (lf 11879702673) (lf 1008901980485500974) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 124809468690452) (lf 14564384969) (lf 14564384969)) (node (lf 16980549861) (lf 82469546590230) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825475609) (lf 138550545784956) (lf 3825475609) (lf 3825475609)) (node (lf 1126002723126591642) (lf 1117010367412633686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 2056252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832141406) (lf 10738171936) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 99517145063587) (lf 1117012563415990362) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047094345) (lf 1144046255204073526) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659657) (lf 720654007852498958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457325) (lf 107764488110136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1144008871808253996) (lf 95119232770189) (lf 95119232770189)) (node (lf 134154915823812) (lf 9298240002412830916708) (lf 134154915823812) (lf 134154915823812)) (node (lf 13577312605488242360368) (lf 972878680487821332) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 8486466139891008454702) (lf 12148170899) (lf 12148170899)) (node (lf 51133398278219) (lf 1022413882771505178) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 122055857782806) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 131950321729590) (lf 14698111115) (lf 14698111115)) (node (lf 12752191664) (lf 1035953270701211748) (lf 12752191664) (lf 12752191664)) (node (lf 1859779) (lf 124809468690524) (lf 1859779) (lf 1859779)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))) (node (node (lf 56628540203047) (lf 1135030259721961477) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027366541) (lf 9298167921729048674362) (lf 14027366541) (lf 14027366541)) (node (lf 9150634525732254580904) (lf 8191048001141289992206) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227961) (lf 13959299132) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 9371927868729675431980) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038389123694614) (lf 1022413881831981068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958547) (lf 7231817313704694988822) (lf 958547) (lf 958547))) (node (node (lf 7674638256168252850316) (lf 1026916381612605486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512780695877238806) (lf 8855464071760653877294) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 191323345518685) (lf 15235022880) (lf 191323345518685) (lf 191323345518685)) (node (lf 136905775325369) (lf 104463940157466) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612431) (lf 1035930177802911802) (lf 6375612431) (lf 6375612431)) (node (lf 1614019) (lf 981886979388424246) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 738667307118788620) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 882809991709884454) (lf 3162383) (lf 3162383))) (node (node (lf 7046766631) (lf 1080990363466727526) (lf 7046766631) (lf 7046766631)) (node (lf 16040648847) (lf 9371927891819419615318) (lf 16040648847) (lf 16040648847)) (node (lf 2056429) (lf 792711603769704462) (lf 2056429) (lf 2056429)) (node (lf 3260741) (lf 114362497499206) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3293529) (lf 127558247841886) (lf 286739)) (node (lf 3959791659) (lf 1144052852877934716) (lf 3959791659) (lf 3959791659)) (node (lf 16174948553) (lf 8855473103149164445786) (lf 16174948553) (lf 16174948553)) (node (lf 1941733) (lf 122055320911886) (lf 1941733) (lf 1941733))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 963869287981432878) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 16845488142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 7674593214670058078230) (lf 1859795) (lf 1859795))) (node (node (lf 83573018345606) (lf 125356406251620) (lf 83573018345606) (lf 83573018345606)) (node (lf 11585104750433446281258) (lf 963872586918969402) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 17114587351) (lf 1022431476434206768) (lf 17114587351) (lf 17114587351)) (node (lf 68726792364093) (lf 8560118000500578123808) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11208532131) (lf 1135024762902249558) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1144037459110920246) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 999876089398919180) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277089) (lf 12752126000) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 33538124898341) (lf 1080962878159061036) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107586579) (lf 9298194964217533874272) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 10737680404) (lf 17114718439) (lf 17114718439))) (node (node (lf 1417357) (lf 1008900883457245228) (lf 1417357) (lf 1417357)) (node (lf 11879686289) (lf 1116988373153005614) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043081) (lf 1022405086409916438) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443547829) (lf 12751912982) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 102263641554998) (lf 12416393367) (lf 12416393367)) (node (lf 173731159187514) (lf 1026940573888315482) (lf 173731159187514) (lf 173731159187514)) (node (lf 123710025179345) (lf 16845930564) (lf 123710025179345) (lf 123710025179345)) (node (lf 140203773386943) (lf 747687702123823140) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229469349) (lf 1144034161180262490) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270279) (lf 8855401027962940342330) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 5682272792713718054926) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440943) (lf 118759604551736) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 9150422824656682041388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16376283332) (lf 9372026979807314968678) (lf 16376283332) (lf 16376283332)) (node (lf 132507191877809) (lf 1556500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 1135001673158066220) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 8265123225404600696878) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961290) (lf 1022439171539320858) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783975) (lf 8191075029336124031002) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797005) (lf 136348368306230) (lf 10805797005) (lf 10805797005)) (node (lf 4765294659) (lf 1144039661758300260) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 14898978910) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761))) (node (node (lf 96218610196643) (lf 1035953265466703877) (lf 96218610196643) (lf 96218610196643)) (node (lf 13960249484) (lf 9298185936127558189114) (lf 13960249484) (lf 13960249484)) (node (lf 893027) (lf 855771899660337166) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 14898937916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3473785) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 9150593961442522431532) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653084887) (lf 124803965747212) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 6125039690877872898070) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1116988374160179246) (lf 1812127763) (lf 1812127763)) (node (lf 1405154423445192728) (lf 9150620984139798331438) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510338139) (lf 124805576359972) (lf 6510338139) (lf 6510338139)) (node (lf 1121531563521933528) (lf 118757591285786) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375530511) (lf 1116994971095728186) (lf 6375530511) (lf 6375530511)) (node (lf 15369576645) (lf 1080966172666970166) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 6124994649384040972300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178773) (lf 8560181054193896308774) (lf 3178773) (lf 3178773))) (node (node (lf 3825606697) (lf 1135033558256893957) (lf 3825606697) (lf 3825606697)) (node (lf 130855843971214) (lf 9371954913417183887446) (lf 130855843971214) (lf 130855843971214)) (node (lf 1958059) (lf 8560117990604973473806) (lf 1958059) (lf 1958059)) (node (lf 3227975) (lf 13288308806) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 7895990184446622285868) (lf 11745468587) (lf 11745468587)) (node (lf 15101206729) (lf 9298239996915272777818) (lf 15101206729) (lf 15101206729)) (node (lf 1941677) (lf 828744798566531092) (lf 1941677) (lf 1941677))) (node (node (lf 11476787339) (lf 783720902222528556) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 1035926882019491886) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 124805575901204) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007157) (lf 792716003963699222) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 126455917879398) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 1035930180957028410) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690051153) (lf 16845766704) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852565098911132447113276) (lf 10737909792) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013854883) (lf 1026940570734198874) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1135032458745249846) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 107761535320076) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 114361021104176) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3424613) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 837764092583657516) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728659) (lf 9298276029010826690656) (lf 1728659) (lf 1728659)) (node (lf 17114718383) (lf 11006148628) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448974183116652550) (lf 1026915281966759980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8855234388183685070992) (lf 8043618181331607306286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101272217) (lf 124807321665558) (lf 15101272217) (lf 15101272217)) (node (lf 8121147495) (lf 108861718052886) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 119855827861558) (lf 14564139161) (lf 14564139161)) (node (lf 17114325167) (lf 1135026964945403994) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976446263456) (lf 1044959921408114758) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555359906676926) (lf 792723700545093668) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8412526037914533249156) (lf 1035951068523839584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 8486484160886587736122) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 7231799294908138962958) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260721) (lf 122058139484216) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598023) (lf 3457393) (lf 598023) (lf 598023)) (node (lf 1062944631225090188) (lf 8412679162496524402732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587159) (lf 9372081028500401651824) (lf 48934106587159) (lf 48934106587159)) (node (lf 132506789224625) (lf 13959299092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 98967724548142) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296319140) (lf 9298140893534214635566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825607806998102042) (lf 1022408385615937568) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2039929) (lf 8191102050933888303130) (lf 2039929) (lf 2039929))) (node (node (lf 10738679948) (lf 138547525812278) (lf 10738679948) (lf 10738679948)) (node (lf 13356277955) (lf 1144040761269928038) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 15571116136) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 96768163708966) (lf 3293449) (lf 3293449))) (node (node (lf 8486285992611741450374) (lf 1080989263955099748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966988999) (lf 9371981919621785370682) (lf 14966988999) (lf 14966988999)) (node (lf 909387) (lf 87970459942926) (lf 909387) (lf 909387)) (node (lf 3522875) (lf 13960200272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3391869) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 8855464070661142249516) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 124804099375118) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 7231844335302459260950) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 12080685110) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262794264) (lf 9298239972726016966702) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364451415) (lf 16845668388) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531562716496056) (lf 122056126218266) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1288081172219478030) (lf 1144016568994218042) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 56630687899719) (lf 1035945568885194806) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 6125057699778824273932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293461) (lf 118758396592166) (lf 3293461) (lf 3293461))) (node (node (lf 11879653543) (lf 1117024657909678192) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 9150666042126304673878) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 9529950222) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 118761215164496) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 999917870841036888) (lf 155653)) (node (lf 15637749925) (lf 1144046255204073477) (lf 15637749925) (lf 15637749925)) (node (lf 12396716473473078722576) (lf 8486511200076538052698) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7315693613) (lf 108861181181966) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646745) (lf 3539325) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 9298194935630231552044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804653068439) (lf 1022418280012775438) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056439) (lf 6125057705276382412822) (lf 2056439) (lf 2056439))) (node (node (lf 151734215417860) (lf 117659824857174) (lf 151734215417860) (lf 151734215417860)) (node (lf 136901614280857) (lf 119858847760438) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321435) (lf 124805710577702) (lf 15101321435) (lf 15101321435)) (node (lf 1007675) (lf 6789194540624220913696) (lf 1007675) (lf 1007675))) (node (node (lf 15100813465) (lf 1026938371710943318) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504451858438) (lf 1080983764853276726) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870067985174806694) (lf 855775198061051916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408159) (lf 7674674293757002055728) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 9297942734051098345516) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353737) (lf 8486529217773582450784) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 720660604922314772) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206988890263601156) (lf 94566925910060) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702701) (lf 837765192095285294) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601495359512) (lf 124807857881108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114405) (lf 7969822184643240591382) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797333) (lf 136351522529400) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078634) (lf 981902378591273046) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800609) (lf 1044959920468590648) (lf 53332555800609) (lf 53332555800609)) (node (lf 2089087) (lf 108862389141536) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 1080983766262743130) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 1144040757645852726) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 127552744914956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309863) (lf 12348522552) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 1080958476085542956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 9298194966416557129828) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 96763197653012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731791) (lf 1035922481355735084) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 9150422825756193669166) (lf 3959840803) (lf 3959840803)) (node (lf 9150593986187843141784) (lf 1044959918186889238) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800631) (lf 1044917583902113814) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 126450682740741) (lf 12550627475) (lf 12550627475)) (node (lf 12819243169) (lf 1117015864970772576) (lf 12819243169) (lf 12819243169)) (node (lf 843875) (lf 16846028880) (lf 843875) (lf 843875)) (node (lf 3318163) (lf 11006345252) (lf 3318163) (lf 3318163))) (node (node (lf 56628003282983) (lf 1117015861816655968) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107521035) (lf 8486511182484352008250) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052579048063176) (lf 5903651735997144842254) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522871) (lf 108857825738812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598041) (lf 3424627) (lf 598041) (lf 598041)) (node (lf 11142328842871013457934) (lf 8486484153190006341676) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 103367511432038939215151174) (lf 1022405085738827788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367650955440) (lf 15570108436) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879587985) (lf 981880385338818606) (lf 11879587985) (lf 11879587985)) (node (lf 11437512781245968695334) (lf 9298167915131978907694) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1126021967331868826) (lf 1022439171941974048) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466033208) (lf 8191183115727181119514) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375612443) (lf 1008908580172857402) (lf 6375612443) (lf 6375612443)) (node (lf 11953940559313576148996) (lf 1144050656874578040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8707908163813707907236) (lf 6493893502061884063756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260685) (lf 104464745201702) (lf 3260685) (lf 3260685))) (node (node (lf 2751782949) (lf 1144039658738401380) (lf 2751782949) (lf 2751782949)) (node (lf 16040730767) (lf 8265123247394833252438) (lf 16040730767) (lf 16040730767)) (node (lf 109412288176133264657432618) (lf 90169483231246) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3547567) (lf 13154091076) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 127557845188696) (lf 155659)) (node (lf 8560118009301034123428) (lf 1135043454599921784) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1974481) (lf 9371954915616207143002) (lf 1974481) (lf 1974481)) (node (lf 1974509) (lf 1044913185855602702) (lf 1974509) (lf 1974509))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 9372080991117006307372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571222) (lf 1022439170734014478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056419) (lf 6789149499130388987926) (lf 2056419) (lf 2056419))) (node (node (lf 5838659603) (lf 123157382692869) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 136351522422838) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 1022418282294476848) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 96767761055776) (lf 2056379) (lf 2056379))) (node (node (lf 15100813457) (lf 1080981567373705302) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 1080987063388209206) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 8191147079233580695564) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178785) (lf 96763197751344) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 981883686356729900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151171) (lf 9371972933313251541088) (lf 5839151171) (lf 5839151171)) (node (lf 17114734831) (lf 936836688792256532) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155211) (lf 963864887317676076) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 1026916379263418414) (lf 16174686383) (lf 16174686383)) (node (lf 16711885015) (lf 127558583386132) (lf 16711885015) (lf 16711885015)) (node (lf 2072821) (lf 10066821142) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 138550545711111) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 1135024765922148438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517664) (lf 124807858864198) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1720444884832075870) (lf 8560289137286418513952) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 99517413499043) (lf 1135026961791287386) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159881) (lf 1135043453861691446) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 792711602964168718) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522861) (lf 108863999754296) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 7896044227642150830124) (lf 97318390243469) (lf 97318390243469)) (node (lf 14497235140) (lf 9298276031209849946212) (lf 14497235140) (lf 14497235140)) (node (lf 13577312604388730732592) (lf 1044936275599491092) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473613) (lf 1135001672419213317) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 8855401021365870575662) (lf 12550824099) (lf 12550824099)) (node (lf 51133398278171) (lf 1022425977399590938) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114800375) (lf 127553416003606) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698373275) (lf 131948911968263) (lf 14698373275) (lf 14698373275)) (node (lf 12752191648) (lf 1080989266974998628) (lf 12752191648) (lf 12752191648)) (node (lf 1859747) (lf 127558583386204) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 118758262374436) (lf 3482023) (lf 3482023))) (node (node (lf 88858040197222780681601030) (lf 1135030260460388448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906513037) (lf 9371954898024021098554) (lf 15906513037) (lf 15906513037)) (node (lf 9150666052579047833768) (lf 84671925010446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277113) (lf 118753430536252) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 105015240155307) (lf 8412724198492798189612) (lf 105015240155307) (lf 105015240155307)) (node (lf 122610110882003) (lf 1022418279878557708) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 8191048005539336503318) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 1035923578652311557) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9150611976940543574062) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 16845635616) (lf 1826911) (lf 1826911)) (node (lf 136905641238745) (lf 999903581216423962) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812127759) (lf 1035930177937129530) (lf 1812127759) (lf 1812127759)) (node (lf 15369543875) (lf 1008908577555300406) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 891789696731086860) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211535) (lf 104464745463846) (lf 3211535) (lf 3211535))) (node (node (lf 3288670245) (lf 1117019160351539302) (lf 3288670245) (lf 3288670245)) (node (lf 16040845455) (lf 8855446079352376918102) (lf 16040845455) (lf 16040845455)) (node (lf 1941675) (lf 7674638246268285353998) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 118760544075846) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 810743601981407276) (lf 3959808043) (lf 3959808043)) (node (lf 16175079633) (lf 9298194960918998990938) (lf 16175079633) (lf 16175079633)) (node (lf 15906676909) (lf 127552879132686) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 9060139013) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 981883686490947630) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 124804636262420) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 8191102048734865047574) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 125356405981191) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104750433446281242) (lf 981886985428484154) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1144037465621479638) (lf 1022439173015715888) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675347548) (lf 101165807632416) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11476967587) (lf 1144031962022789206) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 1035953265466703926) (lf 15503909063) (lf 15503909063)) (node (lf 66527500755017) (lf 9395732492) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 107763951239216) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1116991675178090540) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761491) (lf 9150666047623862812768) (lf 1761491) (lf 1761491)) (node (lf 1958119) (lf 828752495148040212) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 1008900880973791239) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 1135002771930923054) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043033) (lf 1022408384944848918) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007221) (lf 107762206408726) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 117656670355510) (lf 14563877015) (lf 14563877015)) (node (lf 173731159187500) (lf 1035947773143072858) (lf 173731159187500) (lf 173731159187500)) (node (lf 123710025179297) (lf 1022431477910601798) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555360443678942) (lf 855775199671664676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229502117) (lf 1026943869269082208) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 9150548933142830039098) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 5903633721598635327502) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 1044936275599786040) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 9297996777246626889772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16376332484) (lf 9298276032309361573990) (lf 16376332484) (lf 16376332484)) (node (lf 132507057856721) (lf 13153894420) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219409) (lf 1144008872412823596) (lf 5436219409) (lf 5436219409)) (node (lf 101167217918116) (lf 8412697177994545545262) (lf 101167217918116) (lf 101167217918116)) (node (lf 104576584825608357357961242) (lf 1044959918455324698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783959) (lf 8560009910810986151962) (lf 17114783959) (lf 17114783959))) (node (node (lf 10738679948) (lf 136347495350279) (lf 10738679948) (lf 10738679948)) (node (lf 5033730115) (lf 1080990366486626406) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 15235530846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 6789194543922755797030) (lf 3211529) (lf 3211529))) (node (node (lf 127004935774371) (lf 1035953267547095140) (lf 127004935774371) (lf 127004935774371)) (node (lf 129756332327052) (lf 8855473085556978401338) (lf 129756332327052) (lf 129756332327052)) (node (lf 893003) (lf 7231844330904412749838) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 15570108476) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 131403519221927) (lf 9298167914032467279916) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110881943) (lf 1022439170599796748) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1135002772535476270) (lf 10403111059) (lf 10403111059)) (node (lf 1405189058262908952) (lf 9298194936729743179822) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 69825498701911) (lf 1022439172210409508) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 999883785980575770) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1288081172622163990) (lf 1116994971229945914) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 15369576645) (lf 1116994970222805046) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777063) (lf 82472767504396) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 108862791794726) (lf 3195157) (lf 3195157))) (node (node (lf 7046832169) (lf 1135033558995271782) (lf 7046832169) (lf 7046832169)) (node (lf 130856783577230) (lf 8855464093750886432854) (lf 130856783577230) (lf 130856783577230)) (node (lf 1859755) (lf 101164599672846) (lf 1859755) (lf 1859755)) (node (lf 3260743) (lf 122059079008326) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 8043564137036567134252) (lf 11611234467) (lf 11611234467)) (node (lf 16174948553) (lf 9372026973210245202010) (lf 16174948553) (lf 16174948553)) (node (lf 1957999) (lf 936831191234035732) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 98967589584901) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672337) (lf 1080962878293278766) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882073) (lf 124805710135316) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389599349) (lf 8191147084731138834454) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 126455917895782) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 1080966177230815290) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690051105) (lf 124807321944120) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105000128748) (lf 999903581619077152) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12013887651) (lf 1026940570868416602) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 1144039658134208566) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 108861046964236) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 118759067680816) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3457381) (lf 565253) (lf 565253)) (node (lf 59927477723173) (lf 963864884029079596) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 9372063005305799114848) (lf 14698602707) (lf 14698602707)) (node (lf 1958063) (lf 1044926379994693652) (lf 1958063) (lf 1958063))) (node (node (lf 11745239183) (lf 1026915279751708679) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 8264979110216524578862) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 1022425977131155478) (lf 16711885001) (lf 16711885001)) (node (lf 8121147479) (lf 8560226081394077073430) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320454294) (lf 123154228576310) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 140200551866543) (lf 1144034164200161370) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709958062240) (lf 15235334214) (lf 123709958062240) (lf 123709958062240)) (node (lf 9408965512754617893054) (lf 8191147092427720228900) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 1035951068658057312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335817) (lf 8855419042361449857082) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899593) (lf 7305586271203111387150) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309873) (lf 127555697705016) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335877) (lf 3482023) (lf 335877) (lf 335877)) (node (lf 1062946280693858444) (lf 8855401020266358947884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 1022395190134030348) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587536) (lf 14496235540) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940559) (lf 95666571755566) (lf 14026940559) (lf 14026940559)) (node (lf 134152566751396) (lf 9371927869829187059758) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245066907) (lf 1022413883174158368) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528305946681) (lf 91269800181786) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1261708) (lf 139646903238710) (lf 1261708) (lf 1261708)) (node (lf 14161600707) (lf 1117024661063794800) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 16846225512) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 7305739406784581795878) (lf 3326217) (lf 3326217))) (node (node (lf 1035920284480454790) (lf 1117018060839911524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040730823) (lf 9150666026733141884986) (lf 16040730823) (lf 16040730823)) (node (lf 909355) (lf 6125057700878335901710) (lf 909355) (lf 909355)) (node (lf 3195197) (lf 14497071192) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1253521) (lf 3416479) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 9150611975841031946284) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976631447) (lf 1022399588314824718) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 720658409925640214) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 12080701494) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 9372026949020989390894) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 1022413883576811558) (lf 6376087639) (lf 6376087639)) (node (lf 1121530463204868280) (lf 127553684439066) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1318945) (lf 981902375437156438) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 1080981565829988406) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 7231862344203410636812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326229) (lf 1044926379995136038) (lf 3326229) (lf 3326229))) (node (node (lf 12416524455) (lf 1117024657037197319) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 9298239994716249522262) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194661) (lf 104463134851086) (lf 7584194661) (lf 7584194661)) (node (lf 3244369) (lf 1044949469739319376) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 1044953867785830488) (lf 548869)) (node (lf 12416589993) (lf 1144046255673950320) (lf 12416589993) (lf 12416589993)) (node (lf 12396716473473078722576) (lf 8855446081551400173658) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389500973) (lf 114358739402766) (lf 8389500973) (lf 8389500973))) (node (node (lf 1646761) (lf 3359103) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 9150666019036560490540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 1022425976594284558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 8191093041535610290198) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 117659824873558) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 123157382692918) (lf 16711622825) (lf 16711622825)) (node (lf 15101321431) (lf 1044959919260631078) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 855780696961450016) (lf 2072827) (lf 2072827))) (node (node (lf 1319057) (lf 1035945570965700694) (lf 1319057) (lf 1319057)) (node (lf 13490512067) (lf 1117012562409111606) (lf 13490512067) (lf 13490512067)) (node (lf 1908841) (lf 7231871351402665394188) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 8191183127821809025072) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 98967589666860) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353681) (lf 8855464099248444571744) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 10334978068) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206988890464952324) (lf 94567060127788) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 132503030849709) (lf 963865983540707374) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987383320) (lf 124808529051668) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2040053) (lf 8560117995003019984918) (lf 2040053) (lf 2040053))) (node (node (lf 3825410069) (lf 136351522422791) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078618) (lf 1008923976355545174) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 15235219512) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902529118) (lf 114359947362336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773348921001831055364) (lf 1080983766396960858) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028805) (lf 1117024657037197366) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 675618010907705358) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375405) (lf 999903583229689912) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3539303) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 1116987273641377836) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564352197) (lf 9371981942711529554020) (lf 14564352197) (lf 14564352197)) (node (lf 13577312605488510992432) (lf 999895880608120852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473615) (lf 1080958477629521964) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 9297996778346138517550) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 15234940950) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 10067083286) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 126452897726518) (lf 14698111123) (lf 14698111123)) (node (lf 12416589985) (lf 1135030263480287328) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 15235481688) (lf 1876195) (lf 1876195)) (node (lf 3326211) (lf 999903581887512612) (lf 3326211) (lf 3326211))) (node (node (lf 30239724199971) (lf 1117015860944044039) (lf 30239724199971) (lf 30239724199971)) (node (lf 1486237360089219082) (lf 8855446063959214129210) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 9150666052579048063144) (lf 6493947546356924235790) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178809) (lf 13288128572) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598057) (lf 3539315) (lf 598057) (lf 598057)) (node (lf 11142328842871013425166) (lf 8855419034664868462636) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 103367511432038939215151126) (lf 1022407284762116108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085497268139327664) (lf 5903651740395191353366) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14027071633) (lf 1008901983103090734) (lf 14027071633) (lf 14027071633)) (node (lf 11437512781245968695318) (lf 9371954891426951331886) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057755) (lf 1044959918857977888) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543862660726840) (lf 101165404979226) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214780943) (lf 1026922978548154426) (lf 2214780943) (lf 2214780943)) (node (lf 1459221259681832964) (lf 1144052855897833596) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9003056068993060733092) (lf 639588116927201292) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293453) (lf 91265639612454) (lf 3293453) (lf 3293453))) (node (node (lf 3288670247) (lf 1080990361923141637) (lf 3288670247) (lf 3288670247)) (node (lf 16040845511) (lf 8855419057754612645974) (lf 16040845511) (lf 16040845511)) (node (lf 1958125) (lf 8191102044336818536462) (lf 1958125) (lf 1958125)) (node (lf 3195205) (lf 122058944790596) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 14898937948) (lf 286731)) (node (lf 1400875) (lf 1144050653250650119) (lf 1400875) (lf 1400875)) (node (lf 1712273) (lf 8855464095949909688410) (lf 1712273) (lf 1712273)) (node (lf 16175177901) (lf 9530212366) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 98967723884590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 1044959917650018318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056403) (lf 747680005542428694) (lf 2056403) (lf 2056403))) (node (node (lf 5838921751) (lf 123157382996064) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 138550545711158) (lf 33539064487963) (lf 33539064487963)) (node (lf 140202699612375) (lf 124807321878576) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 855785095008026656) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1117010364392734806) (lf 1335331) (lf 1335331)) (node (lf 14430036163) (lf 1117015860944044086) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642343) (lf 96766418878476) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211553) (lf 999895880608219184) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1008905284121002028) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 8855473106447699329120) (lf 5839151123) (lf 5839151123)) (node (lf 1974511) (lf 972865486348091412) (lf 1974511) (lf 1974511))) (node (node (lf 11611021453) (lf 981879285827190828) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 1035923578652377134) (lf 11879686313) (lf 11879686313)) (node (lf 136904298930391) (lf 1859604) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549813) (lf 104463671722006) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 139650057412734) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 1144031965176905814) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600452128) (lf 124808529952848) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14093884496544902529118) (lf 122056528871456) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229436579) (lf 1135026961925505114) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 8265105217603160948794) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 936826793187508238) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 8560226100085774745656) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3391851) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 8264979109117012951084) (lf 130304007577765) (lf 130304007577765)) (node (lf 16376332498) (lf 9150666050922397696102) (lf 16376332498) (lf 16376332498)) (node (lf 132507192074449) (lf 12348489748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 1135001673023848492) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 9150548926545760272430) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 1022431474957811738) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130791) (lf 6493974574551758274586) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 131950455947318) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752126112) (lf 1117018063994028132) (lf 12752126112) (lf 12752126112)) (node (lf 1876069) (lf 1859676) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 11006607396) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 1144037459580928096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906414733) (lf 8855464078357723643962) (lf 15906414733) (lf 15906414733)) (node (lf 9150666052578913616040) (lf 6125039686479826386958) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309881) (lf 14496235580) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253511) (lf 3424633) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 8486511174787770613804) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748167) (lf 124803965485068) (lf 119311441748167) (lf 119311441748167)) (node (lf 974947) (lf 8559982887014198624278) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1080959577006932014) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 9298185929530488422446) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690034775) (lf 1022408385884373028) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641107641) (lf 12751945754) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375563287) (lf 1080966174076698682) (lf 6375563287) (lf 6375563287)) (node (lf 15369543875) (lf 1026922976333217846) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 9395404812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 999903582021730342) (lf 3244303) (lf 3244303))) (node (node (lf 3825541157) (lf 1117019159478976519) (lf 3825541157) (lf 3825541157)) (node (lf 130856783577286) (lf 9150593984532266614870) (lf 130856783577286) (lf 130856783577286)) (node (lf 1958115) (lf 8560081961807954444302) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 999907975236386886) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (node (lf 3959775267) (lf 783720896786710572) (lf 3959775267) (lf 3959775267)) (node (lf 15101206673) (lf 9371981937213971415130) (lf 15101206673) (lf 15101206673)) (node (lf 2072813) (lf 693636807732150292) (lf 2072813) (lf 2072813))) (node (node (lf 11476770955) (lf 126452897726469) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688745) (lf 1008905284255219758) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769431) (lf 124804904730644) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 91269531746326) (lf 1728691) (lf 1728691))) (node (node (lf 117657945956486) (lf 125356406268004) (lf 117657945956486) (lf 117657945956486)) (node (lf 11585104750433446215706) (lf 1008908583192756282) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843297) (lf 1044959919931719728) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 936836688792485920) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013838499) (lf 1008926172224684122) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1080989262411497526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 12751831052) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 108863462883376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3375461) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 1135006073687605292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 9298240000213807661152) (lf 1794259) (lf 1794259)) (node (lf 16040911023) (lf 999889283538255892) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 1008900883591462956) (lf 3154255887) (lf 3154255887)) (node (lf 16174686377) (lf 1144009971319881774) (lf 16174686377) (lf 16174686377)) (node (lf 15101272265) (lf 1022413882503069718) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 891795195766030358) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 117656804573238) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 1080983769416859738) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 124807858061382) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443678910) (lf 91270471270436) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6641602578041397330052) (lf 1026943869403299936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 9298122885732774887482) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 6493929531958414721038) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211569) (lf 12348784696) (lf 3211569) (lf 3211569)))) (node (node (node (lf 139271) (lf 3408241) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 8043744281021662281772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 13288128532) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 98967724531758) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319140) (lf 8855419035764380090414) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608357357895706) (lf 15234973722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 87971265249306) (lf 16577781975) (lf 16577781975))) (node (node (lf 10738679948) (lf 136348502523958) (lf 10738679948) (lf 10738679948)) (node (lf 5570601027) (lf 1117019163505655910) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 16846143582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 8191147093527231856678) (lf 3227913) (lf 3227913))) (node (node (lf 127005338443943) (lf 1035953267681312868) (lf 127005338443943) (lf 127005338443943)) (node (lf 15839395980) (lf 9150620990736868098106) (lf 15839395980) (lf 15839395980)) (node (lf 892971) (lf 8191075022739054264334) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 13154893892) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3219847) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 9371954890327439704108) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415303) (lf 1044959917515800588) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 6789122477532624715798) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1135002772669693998) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 9371981913024715604014) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338135) (lf 1044959919126413348) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521802424) (lf 10335518746) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1288081172622163982) (lf 1135009369605242938) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 1876165) (lf 1135009369000722486) (lf 1876165) (lf 1876165)) (node (lf 128108608413863) (lf 84671790792716) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 8560226090190170095654) (lf 3227925) (lf 3227925))) (node (node (lf 7046897705) (lf 1144040757645852677) (lf 7046897705) (lf 7046897705)) (node (lf 130856783495310) (lf 8855473100950141190230) (lf 130856783495310) (lf 130856783495310)) (node (lf 2056363) (lf 936826793187835918) (lf 2056363) (lf 2056363)) (node (lf 3293511) (lf 127556637229126) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 8412499018511429255212) (lf 12550774955) (lf 12550774955)) (node (lf 16175079633) (lf 9298276025712291807322) (lf 16175079633) (lf 16175079633)) (node (lf 7584211047) (lf 999881586956746772) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 98967590314028) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1116991675312308270) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 124806381305876) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131109) (lf 8560081966206000955414) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 131953476018288) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 1116994974249844794) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 1022425979412856888) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980590836) (lf 12751994912) (lf 16980590836) (lf 16980590836))) (node (node (lf 8338730055520019054755) (lf 1035947767908483077) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 1080990361923141686) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 114358605185036) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 11811913776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 981879282806997036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 9372081019704308629600) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 11140382740) (lf 1974385) (lf 1974385))) (node (node (lf 783705509597364358) (lf 1026915282100977708) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959873587) (lf 8412553062806469427246) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 1022431474689376278) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 114359276273686) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 123154362794038) (lf 1269787) (lf 1269787)) (node (lf 139650796044462) (lf 1026943872423198816) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709957996704) (lf 16845946950) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113757855876) (lf 1080987064797626464) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638077641) (lf 9150566947541339553850) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899561) (lf 8191029986742780477454) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 12751437884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598021) (lf 3539313) (lf 598021) (lf 598021)) (node (lf 1433647) (lf 9298122878036193493036) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 124803965157388) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587504) (lf 127550328897556) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715085) (lf 837765197262700590) (lf 10805715085) (lf 10805715085)) (node (lf 134152768102564) (lf 8412724199592309817390) (lf 134152768102564) (lf 134152768102564)) (node (lf 137453853434066) (lf 1022418281220735008) (lf 137453853434066) (lf 137453853434066)) (node (lf 66527500640313) (lf 8191147086930162090010) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1310860) (lf 963872583899070522) (lf 1310860) (lf 1310860)) (node (lf 1017928977795809475) (lf 1135039059573309552) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 128108474179749) (lf 639588114242846732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 7674674288259443916838) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583082487942) (lf 1117018060974129252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027382927) (lf 9298239979323086733370) (lf 14027382927) (lf 14027382927)) (node (lf 811083) (lf 6493992582353198022670) (lf 811083) (lf 811083)) (node (lf 3244349) (lf 1556572) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384593) (lf 3441021) (lf 1384593) (lf 1384593)) (node (lf 105015105904783) (lf 9298185928430976794668) (lf 105015105904783) (lf 105015105904783)) (node (lf 118211661586583) (lf 1022407284896333838) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 8191075027137100775446) (lf 2007267) (lf 2007267))) (node (node (lf 945853788618670227) (lf 102266661453829) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416622745) (lf 9298276001523035996206) (lf 12416622745) (lf 12416622745)) (node (lf 8523604059) (lf 1022418281623388198) (lf 8523604059) (lf 8523604059)) (node (lf 1024123) (lf 90170691190816) (lf 1024123) (lf 1024123))) (node (node (lf 6509830161) (lf 981902375571374166) (lf 6509830161) (lf 6509830161)) (node (lf 12027664485213765386246) (lf 1135024762163740726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266394278) (lf 7305649320498383061004) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162391) (lf 11140825126) (lf 3162391) (lf 3162391))) (node (node (lf 15637749927) (lf 1117024658043895920) (lf 15637749927) (lf 15637749927)) (node (lf 1513271053890756680) (lf 9372026971011221946454) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389533805) (lf 999903580411117582) (lf 8389533805) (lf 8389533805)) (node (lf 3260753) (lf 13959397456) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 14496268376) (lf 90119)) (node (lf 15637815465) (lf 1144046255808168048) (lf 15637815465) (lf 15637815465)) (node (lf 1712329) (lf 9150593986731289870426) (lf 1712329) (lf 1712329)) (node (lf 16175177957) (lf 118756785979406) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767374980) (lf 3383707) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 9298239971626505338924) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571270) (lf 1022431474152505358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 90170020102166) (lf 2023635) (lf 2023635))) (node (node (lf 3691192343) (lf 119858848112730) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 125356405981238) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 15235072038) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089211) (lf 792721501521838112) (lf 2089211) (lf 2089211))) (node (node (lf 1843361) (lf 1035945571099918422) (lf 1843361) (lf 1843361)) (node (lf 14430052551) (lf 1135026961187029046) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243941) (lf 91268860657676) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490079) (lf 8560118009296671146032) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 837768498280611884) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 792721498568917012) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731940491) (lf 837764097616855084) (lf 9731940491) (lf 9731940491)) (node (lf 11879702697) (lf 981880382318624814) (lf 11879702697) (lf 11879702697)) (node (lf 15101272279) (lf 15234465812) (lf 15101272279) (lf 15101272279)) (node (lf 16712114357) (lf 101165136543766) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893717) (lf 136351522545784) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998013082) (lf 1080981570393604182) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 16845832248) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141422) (lf 118757993938976) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10773348923201055662084) (lf 1117012563281772634) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5973352521) (lf 1135039055815114806) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 693632409685622798) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440941) (lf 12752191544) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3178857) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1135001672419295276) (lf 97318390292621) (lf 97318390292621)) (node (lf 16443449541) (lf 9150666049822886068324) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510795824) (lf 11811553300) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957263) (lf 1116987274514333740) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 9371783754641110941742) (lf 12148170915) (lf 12148170915)) (node (lf 52233044189211) (lf 16845553686) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798647) (lf 8560289131788860375062) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 131948911968261) (lf 12550627467) (lf 12550627467)) (node (lf 104465954111648) (lf 1144037462735044704) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892579) (lf 16846094424) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 12752027684) (lf 3416479) (lf 3416479))) (node (node (lf 56628003266595) (lf 1117015861950873696) (lf 56628003266595) (lf 56628003266595)) (node (lf 15906513093) (lf 9150593969139103825978) (lf 15906513093) (lf 15906513093)) (node (lf 8855486620552901755048) (lf 7231817309306648477710) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211577) (lf 114355383959612) (lf 3211577) (lf 3211577)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328842320922066958) (lf 9298140892434703007788) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 103367511432038939215052822) (lf 1022408384273760268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974965) (lf 6493947550754970746902) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 14027202705) (lf 14027202705)) (node (lf 11437512781245968597014) (lf 8486529190285791756334) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 191321466445914) (lf 10738229280) (lf 191321466445914) (lf 191321466445914)) (node (lf 136905775456473) (lf 10335256602) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375612439) (lf 1026922978682372154) (lf 6375612439) (lf 6375612439)) (node (lf 13490495683) (lf 963872580610506806) (lf 13490495683) (lf 13490495683)) (node (lf 9003074083391570215076) (lf 78074720927756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 11140562982) (lf 3326221) (lf 3326221))) (node (node (lf 3825541159) (lf 1080990363332509798) (lf 3825541159) (lf 3825541159)) (node (lf 14966907023) (lf 9298140915524447191126) (lf 14966907023) (lf 14966907023)) (node (lf 1941731) (lf 91268994875406) (lf 1941731) (lf 1941731)) (node (lf 3227973) (lf 127556503011396) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 15570108508) (lf 548875)) (node (lf 3154485291) (lf 1144052852743716988) (lf 3154485291) (lf 3154485291)) (node (lf 15101206729) (lf 9298185953719744233562) (lf 15101206729) (lf 15101206729)) (node (lf 16980484325) (lf 8560289127390813863950) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 837768498414829614) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 15234875406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056371) (lf 7305658333195195957270) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546404981246148614) (lf 123157383012448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 139650057355318) (lf 33539064422427) (lf 33539064422427)) (node (lf 17114587355) (lf 1022425978875985968) (lf 17114587355) (lf 17114587355)) (node (lf 68727329235005) (lf 7969822190140798730272) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2617548835) (lf 1135024762768031830) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 1135030259721961526) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243913) (lf 101164465455116) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244321) (lf 11811651632) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 33538393350187) (lf 1026919682630516780) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107586627) (lf 9150621011627589025888) (lf 6107586627) (lf 6107586627)) (node (lf 16175194287) (lf 1044923081459761172) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187981) (lf 1008900880973791237) (lf 1187981) (lf 1187981)) (node (lf 132503030833321) (lf 1080959575597170734) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509721) (lf 2056212) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007269) (lf 999903580947988502) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 139650057429118) (lf 10805780631) (lf 10805780631)) (node (lf 173726931304492) (lf 1008926175378800730) (lf 173726931304492) (lf 173726931304492)) (node (lf 12986944728738332016672) (lf 2056382) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 140204310257855) (lf 127554087092256) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99517413531813) (lf 1144034161046044762) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 8486466146488078221370) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 9529622542) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408175) (lf 114361557975096) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 8412553061706957799468) (lf 130304007577741) (lf 130304007577741)) (node (lf 134154915823812) (lf 9298240003512342544486) (lf 134154915823812) (lf 134154915823812)) (node (lf 132507192074417) (lf 491540) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 1135001672419213319) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 9298122879135705120814) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 50033349713947) (lf 124804905271322) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130775) (lf 7231844337501482516506) (lf 16712130775) (lf 16712130775))) (node (node (lf 981886983751221386) (lf 136347495350277) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12349472928) (lf 1135032462503542884) (lf 12349472928) (lf 12349472928)) (node (lf 57731139018789) (lf 1044959923018727518) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 122056797306916) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952419553286) (lf 1144037459715145824) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15839396036) (lf 9150611983537613340730) (lf 15839396036) (lf 15839396036)) (node (lf 909421) (lf 6493974567954688507918) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 753724) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3449251) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 8855446056262632734764) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881991) (lf 1022425976460066828) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 84672461881366) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1080959577141149742) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 8855473078959908634670) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825498701915) (lf 1022413883442593828) (lf 69825498701915) (lf 69825498701915)) (node (lf 136904835801273) (lf 114359544709146) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375563279) (lf 1080966174210916410) (lf 6375563279) (lf 6375563279)) (node (lf 1646789) (lf 1035930175722176566) (lf 1646789) (lf 1646789)) (node (lf 108203214782563847118798886) (lf 6051207673089068548108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293455) (lf 12752044070) (lf 3293455) (lf 3293455))) (node (node (lf 7046766629) (lf 1117019160485757030) (lf 7046766629) (lf 7046766629)) (node (lf 122059750949006) (lf 9298167937122211463254) (lf 122059750949006) (lf 122059750949006)) (node (lf 2056431) (lf 96766553096206) (lf 2056431) (lf 2056431)) (node (lf 3211591) (lf 1044943972181180486) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 6862972516317008347180) (lf 3959775243) (lf 3959775243)) (node (lf 16174948497) (lf 9150666044325327929434) (lf 16174948497) (lf 16174948497)) (node (lf 16980484269) (lf 720658405899026452) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403045515) (lf 783720902088310828) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688721) (lf 1026919682764734510) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332287348761) (lf 124805307432980) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056518695862450) (lf 6789194535126662774806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117657878806662) (lf 126455917625349) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178115550791936065562) (lf 1026922981702271034) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690051161) (lf 15235153968) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020088513050138345532) (lf 87967104729120) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11476983971) (lf 1008926172358901850) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1117018059967332406) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 8191237151226128269324) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 936845485690978352) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 1144013272942362668) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728707) (lf 9372026976508780085344) (lf 1728707) (lf 1728707)) (node (lf 2089199) (lf 1044925280483049492) (lf 2089199) (lf 2089199))) (node (node (lf 3154239499) (lf 1026915279751708677) (lf 3154239499) (lf 3154239499)) (node (lf 16174686353) (lf 7896044228741662457902) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 1022418280549646358) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 8560181045397803286550) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 119855693643830) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 1117012566435889242) (lf 17114325179) (lf 17114325179)) (node (lf 123709958062288) (lf 1022439174492110918) (lf 123709958062288) (lf 123709958062288)) (node (lf 1148555360443547838) (lf 7969786163542802956324) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412490009117514285188) (lf 1035951066443415557) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 8265123232001670463546) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 855766402102116366) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244337) (lf 8560289150480558047288) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204807) (lf 3441009) (lf 204807) (lf 204807)) (node (lf 1062946280693907596) (lf 8265105209906579554348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106587207) (lf 9372063014101892137072) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057660081) (lf 1044949469739221012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715087) (lf 98967723819015) (lf 10805715087) (lf 10805715087)) (node (lf 134152768102578) (lf 9150566940944269787182) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584816600607743361050) (lf 16845586458) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1144050661371723990) (lf 90170288537626) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1310874) (lf 138547391594550) (lf 1310874) (lf 1310874)) (node (lf 5033746499) (lf 1135033562015170662) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 15570108515) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260681) (lf 8560081975002093977638) (lf 3260681) (lf 3260681))) (node (node (lf 783718705347707014) (lf 1080989263820882020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15839297676) (lf 9298194943326812946490) (lf 15839297676) (lf 15839297676)) (node (lf 909411) (lf 8560009904213916385294) (lf 909411) (lf 909411)) (node (lf 3506491) (lf 13289111622) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3375485) (lf 1384581) (lf 1384581)) (node (lf 131404458762415) (lf 8486529189186280128556) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441649815) (lf 15234859020) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 855771900197208086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 1144009971924451374) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289750265880) (lf 9150666020136072118318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523620447) (lf 15235055652) (lf 8523620447) (lf 8523620447)) (node (lf 9187586568371679461560) (lf 8560289133987883630618) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1288081172622131214) (lf 1135009369739460666) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1630279) (lf 1026938369496236086) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 87970325725196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 114360350015526) (lf 3277077) (lf 3277077))) (node (node (lf 11342766245) (lf 1117024657037197317) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 9298194958719975735382) (lf 1712209) (lf 1712209)) (node (lf 1126030764565872810) (lf 78071500079118) (lf 1126030764565872810) (lf 1126030764565872810)) (node (lf 3342663) (lf 8560262142076933308496) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 8855220876281263800364) (lf 11611234443) (lf 11611234443)) (node (lf 15101206673) (lf 9372063002007264231514) (lf 15101206673) (lf 15101206673)) (node (lf 8523751535) (lf 1044917583901540372) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887652990688889487364) (lf 98967589584903) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 1135006073821823022) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438467608) (lf 124806918242324) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566565) (lf 96767089967126) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 131953476034672) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 1135009372759359546) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1022431476971077688) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980590828) (lf 107762877497376) (lf 16980590828) (lf 16980590828))) (node (node (lf 1351717) (lf 1035947769988956250) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1117019159478976566) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 9395994636) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 122057602613296) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1008900880973873196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134419) (lf 8855473108646722584676) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 936845484885409812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 1035922479140667397) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 8486340039101441851438) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930377) (lf 124804636835862) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800679) (lf 118757322850326) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959644171) (lf 125353251864630) (lf 3959644171) (lf 3959644171)) (node (lf 12819308721) (lf 1035951071677956192) (lf 12819308721) (lf 12819308721)) (node (lf 123709555343520) (lf 1044959922079203408) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195139) (lf 101166076067876) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 1080987064931844192) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 9298140900131284402234) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803273) (lf 8559964868217642598414) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 1556540) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335889) (lf 3359091) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 8265123224305089069100) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 753684) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456909) (lf 963865986829303854) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796967) (lf 8855446057362144362542) (lf 31339772796967) (lf 31339772796967)) (node (lf 137453853434010) (lf 1022425977802244128) (lf 137453853434010) (lf 137453853434010)) (node (lf 13872496543863466164312) (lf 8560081968405024210970) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214813719) (lf 981886982408585274) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 1144046258828066928) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 6051171644292049518604) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149))) (node (node (lf 1035923583015338118) (lf 1135032459349426276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845521) (lf 9372026955618059157562) (lf 16040845521) (lf 16040845521)) (node (lf 811051) (lf 738668408241160206) (lf 811051) (lf 811051)) (node (lf 3309885) (lf 14899724382) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646737) (lf 3473789) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 9371972904725949218860) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653068487) (lf 1022408384407977998) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007251) (lf 8560009908611962896406) (lf 2007251) (lf 2007251))) (node (node (lf 1243006692703223812) (lf 102266662068282) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622837) (lf 9372080992216517935150) (lf 16711622837) (lf 16711622837)) (node (lf 8523604055) (lf 124807321796646) (lf 8523604055) (lf 8523604055)) (node (lf 1040507) (lf 8560036935707285307424) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 1008923973201428566) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027736542807803314182) (lf 1008926169741606966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8781695141208057757862) (lf 8191093036038052151308) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211543) (lf 122056931524646) (lf 3211543) (lf 3211543))) (node (node (lf 11879653541) (lf 1135039056419192944) (lf 11879653541) (lf 11879653541)) (node (lf 1513262256791027728) (lf 9298276023513268551766) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7584194605) (lf 12751847438) (lf 7584194605) (lf 7584194605)) (node (lf 3342673) (lf 122059750096976) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p34941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc59b814b09c108be37e84c909ca10a42f18b43165212841178231094e3cda865c5e50bda17bc2f890d103fa07dc8638b610dfa437c30d863716c6436c39388850e9e21dc38a81f904a628cc1968b1d111a1d2c3d981bf06460a0454e90dd2195437e34c869f0ac22d32863d0c7124e18cc31d81dea18f432c86881d1153a2c2c0e98b550d8e07dc0fe90c7169a150430d81bf21be438c874c56f21cf1ec4872c86f1081438e868861b0be217940df90dd214628ca870c21304c14376107829304c1434686e90d0a1bf16142c390c716992016421885b1009437612e89270c66077286dc6c3161542f639690bd04c143660588258a1af18cc5aa50d5857a0c42869c213057a0c62868c63b1539433e3578560a19b18dc5b150c78bda179486350cb8c5a2d6a864c43b09b91c9637f8724a18f1aa42b050c5902a430e4438876a1831bfc39690bd04c942fe42d87b2a17b1ecc42d888ca177075c31a81daa17301440eb863520fd42de17b8067216b1f2c2b9c8510ead09ce028857304e6076216ec03f03ee06440dc42d385a61a0416e50b380a207e413781d6a1631dcc02fc8750f19016e02f805b011a027a857c2c5064542b63448695090d11ae23584710d2d42ae2ba83b3211d15de2a385770bed42a60c881b6a14f1acc16b50a5865a40d2851c1f903ee094a850c6110c16171a84fd09d072a0f641ac83cea13b0eb41d783cea1371c2c10e85f6a13318cc2fb508f80a2423a84bc05103f6021a84ac1f105e1424e006800103da0682848c2190c3217da841c1eb001a000411981a121060a72847c1db00620e52846c0530766021a845cf2f0c823c92844c33f1e15421e2a387070da21a5a842c341068a3e42841c7b50f2b21d43ca507b80a241ea83fc1f720fd42061a08f6ea0ff01440c881daa0fb09bc83c507b83b60074043507980a207e40ee47ed90e61fb283bc7070d9641d220cc419010d1f4618c81790fa221ec3c147198dfa1f3c3eb874f0e9a21dc40d84d309aa19a42e98718a0eb18e419c8734a0e71c1430786a90e3541c61828307010d41be37f86c30e5941b61de8086a0d7218c43787d2a0d310d4833c7090a061372832c63b07e9418e44387cea0c31bfc15e86c306324124393505fa08214a2809d01309c541762f58322a0b70b1416d50578a8a157a628c13d02ad279e38484e0861b0c346268c5113ce1a84627505382820c62820d0251051406e16282d6987f04340b946a18d422a06382871c93cf13dc37f901b17a641043a7887720ae22243a387d113ce19ac34c869f16a630fc8299035062204f4108815b01622a02829c32d150206cc17f82dc93cf27a44f390530d4a0cb45408b530c3202c417f83d702ba0b741b7818520b306040d78086a0af1bfc394872b0cce1b042e78bf50e26139460890558e1210ec28584dca0831bfc3e788850e521cac33886c10bb62fd418c813d02823044811c7090876142c271501b89ee1bfc81188770e9e221480d5023a082408a826c1b3205f15141ba8566a0471bfc811902f027a415433386690e5222240a587471822205c26950238e160ca410e8a812046139482650558dfe04f481787130b9e174c395888902961d1c608881709a9056612b834302b140be272902ea0a71c542fc86010c0a30fc54090518162413e1ba83d6a08f1bfc82750358dfe40d43a78877208e1f443a38889209f1ca439586670b9e1c52823c3130cd6411a824c889208721ec3e850358dfe1f3c44283130ce21ca2186d043189e0c3434e8c3f0c1e1a64390430d861a2f4c8218c4f0e0a2d4c16286ad209217ac1918329206a40ba824d043189e1c863828720a05f052c608430d98a213dc35b86ff0e5222243a387d12086313c382830d209204f418a821115022d4c30b902ea093314427b86b70dfe1ca444487470fa2410c627904f20920c4a827c70502824136608904b886a1382186cc5109ee1adc37f872911121d1c4309043189e1c14825813d061a0504608904d0e42183c2708c3f084e150433b504d8e0a19fc270504b98a213dc35b86ff0e5222243a387d12086313c5a986ad0e0a314437f87210c2e2a04108831920930af45ce504398a21adc27b86ff0d36410c2728c110e1210d4270813d02962f4c394888511121d3c3a3882910ee1f44823832d15022d4c30c80b10d660f54226815d07ee124c0bd852ea08f0c542ea8714a087314435b84f70dfe410c43b874f110a1ca2822c70b0645410e34d8c510db21bfc38985f90c02181461f8a810a8a2d4c05886b10366096c2b08567055a40f61dc85caa0771bfc40a88170e9e1d1c43b88890e26173c392503598a21bfc27b86b70e5222243a387d1102e40ec81a8aef20662f4c442874f10ee40dc627903d20830b145a950338282084c81984d2a07f1c1438f503d8e161a6c81187131502174c10e84d5027a0ca281dc4e52073313c81bc705206140d662884f70d6e1bfc39488890e8e205c3e8833517a6050426a84d30bc240ce33a8318a063185480e502f8d5a1c82816c6ff0c4e083c393902b8bc6222443d884ca0530b2c0ed50278e02050418a5025910e2212811c6050e261a6434d8b53189a408617f82d6a03f1c2c2f5901d8d561c8280dcb9d20331b0c394501789c21a54194501589c2404e22084430065171610982111441170e2e180850b89) (ReplayFast.packedGroup 6 0x219c3fd479790ce1e5a8aec0db010d456e09c8086a2b30adc15a8086a2af08441968314a2ab047c0968464a28b0c548a284d888a707ac0d0444b889619fc22944df8e12137a8a6d01709c217dc2218441043e086c01951498e020af40a0905309a645163ec87e3103944de38386d10c621cd279bc703203135463648f3682b3354458e815916c617ac2f485e5066e448e8a28734a1b721bc4014d51a1b6354288cc0e7010d441e3f187d8a1b7436c30c8a32a1e30a8c14250ed85460a22875c85b1085436e38185f9065a436c443887721d5436e19687cf04222c2c86ac70321a9435e1c9857a8e4f22143e786ff0e4e19c418850cf886a1372866d06310ed417621484ed09a140c6381814109e21352247c14b226505660ac848ea03f1afc311872482b3056454e833504461c2c49389230286051c19186810d2a0b2c80ec03306d2114280bc69109c13cde08682e88e9f4474878474b8d020b2c224874986d200ca38dc63b0bed123e0ac9133153908be304871a82b30564247870b045e40c45b0472b88160fc2117c22f02b204f431391070dfe4474395422f82b2189c37f822f220e1d3c2f2901716c244645a184090c1618645ad8a33041e0a4c395888b111a14143a4874b1652200c3d986c10852098c05983f106ee3cdc58550178c2a1d3e385874f203a2d823a7d10702b244645a184091246249c0a1814721de405c31386ff0e161cac442874f0f4a214c80f910b16b5407e1ea85fd0e1602740588a33041e0a4c322823f0b0a067c8678b4d0bee161c86b501782b208bc49389230bd6089c114901f16c244645a19111028600cc1b483cf0a62112a0acc70b02b22d8480e81591aa318545b041599aa22cdc0ac84e5168640560c381568e3f0ee404341598c4e1bfc883870b0e5622143a7885310ee445c5b0871f1466087430c80b102b20c9a38fc6ff226e181438986990d3e1c7c5a64d51924e248c3e4c70b0f92405a38fc61106ea157c1e7858507ee102c3218b5a8e3b1c2c38e871f0d024172490c57300cd1f263858227045240523a3c78f0917219c3e4422f89164334883848b0c3643b489f8b37220e40341178ef90996354424585f1222e2d84380870b11121d1c4308fd106521c3c15d90db0ced1d3610185ca845f122c31b8b63220e050c09e848b045e3dfc30d892121da223c3a687871616249c7ef9123021a0b845948fb9094e0d0429d51239d9205cc088817b097214ea245c48b066a448a245c48b2247441c7ef448ba2922d8c8a6848a902320443e6c8270f99122e89f8b371242441c8918b0b11161b0c3a488030916061c29d849322a6129c594515388521192245c105021a2ca4253848aa29b24848a68b2922a3061c8a7c4a70a7545368838b63153a189c89f8b370e021ad4396888b0e92200c49084291616043423284932297061c29d5149a20e1c2c399913b22922ca454e89270da22d54585810d03923b247bf8117005a077a8a4c70b06761ce28a3c60b0cb5205630f8814a28b1a2419151438c3e1c92427c62f0cc1178e42785e2a28318ac399513f829644e289ec10d1d9144ee3698732a2470cdc8918b62a2731c2c26f48798e8e21e289bc70b0be61a4c19451358e9e21dc38a51338e16088c19a8326a263088c2fb512f86ea0f3a40ac701223a2054878512d881214e2884d1091005122e219848aa24f1864893512b89261132894c21d224f02c412b4815902a1c943a7866710ee1c4a892c887102943c638084d509a6176487851158e02205c43c9114a247441c19a8a9d1616189c83751218dfe1caa88fc62d0cb5248649091178e1640c2490cb430e162d844909119223d24868838fdf222e44845b08b43220e24847ef511b8c561ce2490c6fd220e2494490833716c62c2c80c8f2d110a0d0c1a0874f1f3e3ee4414911aa24305ec0ab511f89ca137c59b511d8dfa2214444874f0e8e21dc40b911490631d34418511b83e214b429580d3074e04b485ac067216a0be288cc4e5091d445e09e8b610dfa441c19b8b63066a2a74313872b110a22243a7874710ee205c0a58b37222b135426985d30cd21c4a889c0f3022d43fe30290ff0e49444621b84390065441e8898b29220e13ec59b510789d61c2c88a9117220e2d8c275870b0d0e444288bd107219944560a584e2a227441c5b186d309d61c2c31b9111866e1cea247c14b166d122624786870911443e313910d8dfe1b0c393510b8c5a17da884c86f1115441e27e84f7166e41a45a151058dfe1afc3118726a207150c2b851018a8e18cc1c986d50b0543fe2508716a1fb07f40fb8560a1f7151c2a581d8a1f340ac392484b8e9e212c2f1481b8e9a206a87bc87b102d43d62c3856ea1e7439444550f18cde1c92877c5490a9600ca875c6150c222d848758b4ca1db436c39250eb8d3e1c52871c64510f221ec42a50dfa04a214a868c5ff21ba19143d6888710a5432e30c909aa18f10a479bc10d08d1213630f87438dfe1c9a264c5450c26426a117c5e521a207dc8638b6103f217c41178605146602c412a44a1a1862212117c5e50bda43440fe81f7218e2d8486f863716c6436c37e81f903c2186c2f885ef037e1c9c442888911161d3c3a3874910ee213443087bf0e2a1c4c1298a33065a2c748678b4d0a82432c15d86950cee2c2c17182e9023e0be43e687431022)) (q (ReplayFast.packedGroup 6 0x479e0e4810d1d29477e08a91df15662e845be858d1f02479612f91e123c7130c0c5834ea3c33b2c8058e1308ba117c80883e71fe9477e8ed8bf7021a0d3c0c584c3186330c48eec4951d7d476e2c68f8103922b3c0868ecaa3b32bf45ff8bab18a63a2608681c91d11475e7d08f9b0dba3e228eac3950a920d6c34b51d38be608a4113869723a310f421f8032a3973c647e485271f99471e311856ea38b01340288286a38316d437851bf89ee13f460450d78d9e18b42a385ab21ad46be02984888e5b189435f872ca357152c2f981b904a945ae352916aa35337fc12f8f6ea3331b3c35284ab0de940a6313862315e51bee219844e8df31be433c86fa9ed33ccc29f4f6387620edc1ae4f33897e4662798c13302621bd2767c62d07e539e635284350d2d376e03780250371374e6e98e7902d63b3a6c2c62d081619826bcc6a509761bc238ac62d22d10c8e31685bf0822196a034c68b00ee00fc03491ab0e2a45942d583231b0a46a46bc4d85807e46a46c247cf8dfa1f3a6c2c68b0e2a46ac020915f1b0a244403b91650b5601a4191869f0c0a45942d590771bb623fa741d0251069376e108892d1232188c3934d858e2a46bc44e4323855618bc1118335050a40a41914715807e46a438a4d838a8618943638d828e2b46ac34587151af21bf4020915f00d2007403b88f903ae46fc46a891111fe24642a08213057a0c440e486c70c4a1f5442d87b3108618b413091c70add360e0e4856e9af300f401f91b522de23fa6b0c6270e4f1bf439348978082471238ad1c100d201dc00e81d7237e00fc01e91cb0082457c38a91c911f2225c44e88d51232072479982391b05225e0348077003a075c01e803f0082225c49686c311aa244448c8627041e15040e48f691e66360c2a782350ade23068738260912f225c46081c91ec51c560348077003a01d40eb91bf007e00f48e586fd00e6006c00c8337017a044449688f90d861c5444e88d51232189c10781c91ac23a0c6ed8d7902e208dc85e4d61841e189c1198239217a35c40b88d608e2b01048af891100ee0074034803f007a472c0eb91bf066e24b436186fd0c021a7c44e88d51232189c0e48f311b0a216c43f87149b0b083c2a0803d00821ecc42182610ade08d42a78d84a39f1a7c30091cd8dfa1c528dfc547237d472e159821d04a9472636591a2a38f1614147865c8f53216c3d451c5896e112a8e1c2eb05a5470601f86a720b546fe2d586cd22f946f61478260a37718b42098660a18718a432e47278e2a430c39351b989f21c9289ac03d02b91f3e89a87ce88db11b434b51b78e06084c18851b58566096a8d9c03f235146c601f905aa35f00f401f82a5043209528d6c6a508a146ae01f892923530bfc16951a78be21982431c86f084e218a835d06b0ced43a631286c7039243a413247ad910e1eb28d2c1e31a09468e3158734a33f18b48c2c4130cb545f6314857ca2ef26ac8b6c43508a1459631782ab0cb9457e2a286a30b6a157a345c40b0d1520ee42d883aa1ff139487f468b8d1600f402083d2a1ff13bc87f4d3d8c4615b2698c8670eaa019a46dc40322be019a406c37707e11a2e33d868322ee45b42e085ef11b619848b2918522fa16ac2a6868f0d1617d431e86d91a8633ac068880d0dde0adc04384b3026632bc01b8d311a7a0e6c16b82b3055606f48cf90790339468641c886f10f934c6657803701a20e5401883591a620e84155919f998e011c693812903b2342417081e7216d20366a1867b0d0645f467580d10db2351c1d3812b0a4e100c3fd8867101a12928cec131010d466e13781d8a2fb45fc8be86f48efb21cc3be51998982021a8bec13522f9218643d88610ced465e66382e11a11236e8b69177082e1a0c33d88db0dea19648cb9070a2c7458c03351979a8e346434686830bea17bc027804d00a2014c6638c911a120a1c69e848d04be117c46f51959016464e43a8772a3231e3c0bf48db882e1bbc32c85c1097a021c2f7804d0bea0144143804f1a4e34646638c911a120b8412f88da8ebf04cc088405f80be1d7a212c425010d463e44587bf90de1efa8c6c86f10c7218c33b518b90ce20323b4c8730ed1462635f862307e60fc427583770e5a43cc2b65187a1d61f52402c6c508c620142b651858bde45ea8c1c8750ebd460606390b6a2ff04dc8bec0e3010d45ee026917980a60fc28b6d16522ee17bc32e865b22da00fc0208d5b19f2153c698516f865a22728b6c0e70cf61a0c379820522da1a2c2f78087212e014c2be82ff1236356c684856b1a7945968bb868b0d0617bc33d916f22ca16d432e865b0abe1bcc2b0820501ce0104043802522e7081417f82b3036945968bb85ef22ca45cc10285c10cb945de34185ef0cf616fc32d83bb0de145ce8b2916f0bea1c2c69482ff22e62c5a8b2d16f0d0619ec37985c10b7e45928bac17b069d459669491770bde1c2c4b3896522ca45d404351778d1e17d433d82d722e545d633080e5069d45ce48a8b4f12220cb40439159145e45c60568256a2df1a3c341870b0cf645b42da8d29060e1bd409b82d7169e2c5c1a7832d056628ba8b6c6830cf61bc409c86f2a2d712f437a5169882e19824cdc99b1332021a8b3c9b3136a021a8b2c96712ca45628b1c75701fe21443bb457380ce15cc407515fa2be1d528b0c80d22bf) (ReplayFast.packedGroup 6 0x13947ce41758e0e1b2c39984eb173a1b1455786250a8614242878b8b170613940ba825f0ade20fc43d911502d63a546628f5c82eb1c1c36587330a122e2c2878b8309ca13ac39a833716e2050488a887b0f0645d40ba484189fe1cb231fc55f173a2dec3628aaf0c4a150c5d386fd129204545d2863f0d3601f48c085c30a8a3464618856f107a2104443886f10d2222c36f9105092a2ea474e8b8a9a332e742a18d19156a479c74e91891751479e5d28b7b09862e2c24a8f9a98632e945ce8b7b0d8a2abc3128543022a097c61891e7175213fc3968885111a221c42d886910861b7c22f856ca3cf2e945bd87071d3a2ad42618b8b092a381a8c0c6c50c4a150c6ad8d591f423b2c55a8e1304be3e042b781df107a00c4443839510d23fd422f86de9d3b1c1c284873307e61a1455a455f974e3a742af91811eb2346468b8f5ca3031b645bd894b128e04540f9918100fa02fc0ee8f771ec23a541d491e0a30307cc36c8585173a2dec3628aaf0c4a150c37e894b128e04548c08f09175213fc396888d10b6210c2b88377073e47940ef8029017a0fc28f2cf771d2a478e06991e1821242da8c0cd271ec234947aec1df032e17da39ec73d002d3d6e0698b9e8abf3a742c28b7b173a25244a58947022a2e9431f85890b2a2e542a28f5d0abe1abc7ad4f5d973a16245ca85451eba1b747458f789ebb15147b08e8b8d5e43f22afc54509861abc28a855f21fa3a2c1b68f771d2a047c1ca80d3173e3dca7add0fd0ee53a2e2a286af0abe43f41b68f5d1d160e540698109173e3d6a74ec58516f62e745d3894b128e04540f4856b1d3a1b648ed8f09175213fc7cf8f891f323a7c7ca811f07520f9c8c08deea3b7161437c8493173a15ac5bd86c5155e1bf412f8f09175213fc396888b111e21bc41988030f0e118c2138429170647661a784e18e1205ec0ba813d09c13c263658edf8d4a1bca74ecb9d037e16144a48ba50c7e16241058b951d1306c45844c319b8233146638ab495673b7c06780d31e491d5605e802b072918fe2e58ab30c7e077408a80870eaa3a246188fa09d1331345d28af71d122fe2618c11503ba172c8ec8773973a16245ca85451eb215ac6188f948eab04540ee8755189a2e9457b91e717f11d564a781f3017e04540ee8773128e252c5ce8b7b155e164c74e8e951eee3d8408486dd00ce3de43aa84c310ce14543fd84029d3b2e742c98b7b03e602fc2b5825f1aae1b7474e8edf025204247404edf9296251c3abc0670eae21443e582f09d3b035c70384c30a660fca6abcea71be63eac06b8f1307ce059c7dc4773929e04540ee85cb1a86355c57787730b1215ac6628ae91d720e5454d83590d62157a6abc1c904be2fd408691e91b81350e7b086dd23c63de2618c6af072a0d642af494f83ba172c4a78aaf23da3e025cfc39b11b5253e0ee85cb1dbd1dce0868aca8c7f077431f8c3100f604643b98ab1173e253c4a98d571f42163c2c881dd1eb23e642b58f95072a00ac01780bd022e37bc0638d429aaf2e8414b829504be355c320858f216e3eba6abd0011f76384c85b80bd073600ac1ca8ff48ee701ec3b99113025e045c0178027072a02f46ab8f0b1dc205846f74d579742422c8f786411fd238142b5825f15e130c631f81dd022a021c05f877315622e7c4a7895318623e842c785911a873e246a18e9e986304543b98953129e2e7c05f8ba1052a097c61886410b1e3ebc75e8d43823e42da618ce1301aa0f523b9c7731e1247aa3b9cba11e123eec1708eca8c7f07743b9807b0c7e475c09b81331e163a7c0b2815f1bde30c4770463f80f6476c5d08d430c7e444c0978e9d022d350e2c68641155a350c6a0825f1c0a2ad605e80990bed18fe0f28049023201ec6ab90011d9618fc0698ab5092604dc7978e6301da4784556825f02be384c6188efaa3c300dc34d86b90dbe21c442d88430ada0e6c8b14ab580f62ad4149825f1c26478405e8a3b0132024412b4ab5a0163b2c55291e1092a0594554818921151dce0ee91db022a021c05f8ab51eb23e847c48e9f009216842cf858d023e250c5bc806702161d4c43a877301fe391a55ad1db17422ad42c68641155a097c8f48e04956b045455a8aad23ca2de255acab523db097c70991e981ae0d3a55ac6b9200218fc08a8ecb1aae1a6c55291e90926130c36f887110d2216c4438843110a15b423090112286142455a51e9954a3b2c8f0900b02ca1254845818b1551476e76f8f09022a04cc8eb86411f5e1b747fc4f099e1247667ac8f8905c23a7a784cba10c823ebc1708ebc9dbf3e047dd82e11d96444c08a812f022e01ec74ed1f11e5d2ace0ee85cb23b201ec5598c4f15f22e9c8f481c9222604bc08b8027017a37b676d8f0102c2379a559cab315fa2eac62981c91eb22e867c086411eed2ace03d8ab323ae04dc09991ed1742163474e8f0902be059476f8ded1863025c05e4ab398622acc5d0858d1f02097c8f98ba10b1a2df48f08137069d30c68ed8bf7021a30c48f9c12f069d30c61a78189026e30c28edc07b0b1a476c889812f022e422c8f8c027017a47be70981611df5477e0e4858d1f0147660ee85cb022a021c8f491df23b247b45d0858d1f4147b68f5858d17ee043474f51eb9eae3e1c1708e9ca3d3313c57c8ba723ce2fea8efc11523be2bf45ff8bab18a6))) (q (q (ReplayFast.packedGroup 6 0x7320e5c0490395040e01b810286cb00ec1b241a78072069a0e7c049039d040601b810081ff00dc07f437f80960dfa1c0c04b07010df6025837c8707012c1c147298dfe1ca22b7c5430add20ce43d88368eb3221c3ac47fd910e20f23f4c8510fd11e8642887a08f3321443cc476390a21d8a3dcc8510f711fce42887fc8fe321443f947e790ce1f9a3cfc8670f3d1dd643387748fc7219c3f847c38fc61f0a3d5c7e30f551e263f187888f0f20cc3c345e390b6178a413c85b10b12096437886c903f21bc41c47e18fc220923f5c7e10fd5204e3f088128fff1f843ff47f78fc21fda3fcc82710911f7e41387de8f77209c3dd47a3904e1e8a3cdc8270f350f1643a83c48e7f21d439f47e590ea207a3edc8750fc91e7643a87da8e7b21cc39e475b90e61e7233bc8650ced1d6642f8676878b1fe41e240678eb6019a3a9c75900cd1d463a980668e8b1d4403340178e8a005a3a0c741002d1cfe39f8016a147067c2aa47d98fb21f8c4488724902f18742a190f4862b13f40a083130cea1bfc18a85e10ce2176c392888910f6205c26c43118e060c4218cc70306310c4e3818312862f1c0c18b47138dfa1c4a38bc6fd0e2d135638084d489b31c0426c44d18e021342269c70109a5135e38084d68aa715042a945558a8215527b1c5491ec51d7e027875ea0eb1c1c8e4504b8e0e468a80bc54722f93b3e2058ece9b0b182c6c24f5d8c3244a2345c7050d153d6e38490c89d3b1c1c88d422f8e0a08ba745c70722813a26383913a84e707e41394ddb83ee42e26abc0512175350e2a290fc9567013c889494f8e1642ba442c1f72151210e0fe90aa90831c1c83a41d780a2075a0ecc05103b1076e02881da83bf01440ef439580a60e5239bc7070e6d1cd638387348e731c1c39c47338e0e1cca39dc7070e75077602881dc836f00fc0db432b8e160caa271c70909c5137638484dc907f1c24867419d8a9606721aec54906b9160e2a385828227013c0894117809e045a08ac04f022902f602680bc8223013c08845618a8a15822b2c5450ac916062a385808aff151c2bf457d8a8e15f22bdc5470af506d601f81b4837b00fc0de41b9807e06e20ddc03f03750c963858324864f1c2c19343298e160ca22b1c5450ac5159e2a2856690071c2482547b3807e376a2cac60722bd157e384901689c3014487d449b974e2e74270849b0abe161478485948abf126c3d9855f174a17945578b7b0ae2130c5c584f5092a40243aa8fda8abf01f42af85cb1f411ece2f485e5155e1b2c39987350eab13ac284850f17162e0c27286191486083c38c833716e11c6619681410e32409a2b8c50907e61d541f6455f80fa253a24dcb9d16f61bf455781151752210424d855f0ae216565d285890c222e522b8cb9d0ad607a42c28b7b155e1bf45d48841111621bc40184ff0d8a252c4a386d90df2124c8ed84671f123e647cf8f9502120ea41f38d428abf223442d88430f66179436286250a8615c41bb83f10166099c10786191485126e5ce8aaf0dfa2ea4420888d10b6210c442888710d21b1431285431296251c2b691c70386157c5d2869b0dbe126c22f84950b29157e4a3894b173a1b1455786250dfa2ea4420888d10b6210c2a1856d06f2471c0e186d9107e17948c48885110e20d42fc855f00fa42823b9c237046636022afc949010e02f42de8091172a1a7c2a8835f07a113865ce8b7b0d8a2abc3128543174e04542af84e10c6e2ea427f9105111a222c447885b10de20cc42188030f0e1dcc2c286f909262acc2b88463084e10a45c18d571f3e0f947ca4d57955e097c8ec4ab3822a2e745bd84e10c6e1dcc5578ba9220a223442d87b30db218944a58947073e15ac6ab8f891d3e09940fa81091565355e08a8b9d16f6138431b87730ad60e7c36c894b128e07cc6ab807d03ba47947b04d57822a2e745bd84e10c6e1dcc0f9856b073e0ddc5578ba9220a223442d87b30db218944a480871aae02cc06283ef073e161437c86d916f6252c4a38e890a263a2c75390b7024a3882745c10902d642dc7d38ee502960cf2744c533069d355e5d484ff155e099c1078a430be2252c4a3863f2146034c7bb4773955e2ea4882888d10b6210c27f86d90d8a18942a1894b128e15b48e3837903861dcc7c48e9f1f3e04241f58d439bde2ace05a90b68ee7251c4a586d9155e2ea42a19105111a216c42186c5238e070c312856d06f220fc27f894904be34645ca85bd010e02fc31fce9d07d637cc8f08dc089c317b45ce8b7b0d8a2abc31285431296251c08a8ba50d3618dc5d49105110a2234443885b10d2210c270856d0dbe1b848e3812d08be12540e185959d7a3d6c74f44e1973a2abc5d49105111e20cc3c3888b10de200c5bd84ff174a252408a84e10b2a07746a180868b2b2e945ce8589172a1614745863e89c32e945ce8589172a16542c9858516f61b144a481bf0ad61dcc12f863f010e355c36e846308ce109c214810917061384559463f9d12082a2afcb9d174e157c31f8175022a251c4a58b7b0db22abc5d485430d8a4414446885b1086471c0e186250ada0de441f86fd129234645ca85bd010e150c8f491889d3b3b248f08fb89a3344144428887106a150c300869f0aa230c61af83ce907f40047dd8fa123c63b2a0bacb7b022a1c1c36587330a12143c0ba8b8b1706) (ReplayFast.packedGroup 6 0x222443c869b09ca447438981410c0218145b88b950992290a89dc6010aa144a62c28589172a42be30890ae838f1b4c4204109838e042488a84091715448e27d911b89ba2e0a88ac4eb09ee13d4889cba921fa2dea084c1c70812042287fd073174d43165d28b9d172a170c2c4901082eb431438941098212071c5ce8b8b02ea43ec2198571201a13742728b82a1fb18dc74450fb97162e945bd84c321eb1254804417587ee2abc1f0857117162e940ba8ba90e5a223c41890f5022a2dec26184951c0e3afc0b2852ea1eb223c418850b1706139488e8e0d0b170584296417597162e94288850f022a2dec2618b83092a10a42728e071d7e14a40b5882b21ee134a085c46f098504260e38409173a05d424b8aaf17521cb444690bf1f721b643129199022a2dec76481090216162c7cf81f105ee1f1c8c980ff1cc105d60ba90e98d422e9a784c8310a5105d60e383d907c22e2c1fb8aaf173a466408a8b7b02ea2ea4289872d111e20c421a89e702960cf47588dff1fae059422f852e82eb071c1ef8aaf129a25243658f090e6a16143aa817501ce081c04345638c6e142439941c7838e158c86ec6d30a2242e286cc1ff0379434610385c6a19f0ac415680869a3310ec2718697092203e43af45639752158c27e84f7219d2e7e07981108ac72e742b18d19100a15c45d28aaf17521cb444488791116209444690eb0d362e7c2c48b950d5e42a42fc861321b247325cfcba90d7e2abc31289471f7640042b7856d1fc21b7c0e18343025a3cbc0688527173d34662b18ba5155e2ea45ce872d111221e4446883b1a3217942f385f90c2a2e9c34d91cd21a2184c35790d994860cb4584901b16e143465d28b9d0b862e542c485531fc23e84119833d2196290a68ccd19205f40fc5d34d198ac62e945d48b9d205e346485bcb95215f1abc854c37520ad0a863a987bb054134662c48d18a05f170c2e582030c7f1abc817443f8912121c21f81108ac746640e3449b8d46171a0e3c49b0ac6071c2b8d037174d158e5bd894d09d613fc27a8ba9171618dc1f980d90ae1071e24d81c7100a2e9434d8115173a2abc312863f215216245ca86110ac542ae1968b708ac72e745d28589172a201483c90ab215e20145d28b7b0c6e14245c584c3092a3fac1ca90bb0062158a857cba506ee15ac7b086dd0a12130c86050aba0f22e7485c8f7f0cf215ac82b90bb1fe542a65d28b7b20223b2c854845f2016142426150a9973a2dec362856d21d614244388b8b2143125436f4e7984260c6231fc69b20f22e745bd86c5022a2abc3128ba90e5a2234445863f217e43ac412858b1ab616242b58b951cf20f941ca90bb006218442b1c54520ae158c33d86b103fe17dc12281b49cf32abc7eb8eb921a20d0c70181651e45356e362856d0dbe117c7654805840e172a2c5caaf1fbe3b2486883431c22059479641c796f6071c27584ff1752125e36590b8838f126c0e384971e12081c8504497838e1b6424d9079173a2dec3628115155e18945d4872d111a222c85f90eb21b6125c2c286f9092618fc2b581c308ce118c08484271ab642ec8d64497955e179436286250ada0ddc86883f0838f126c5ce8b7b155e18944a68949038e1b2c85c86371e12143c2c282070b8e2e0c04386a30852036437a8493101a20121bdd0db08c5071e36c849b20f20a3c5ce8b7b0d8a0454557862517521cb4446888b217e436c1bd85850df2124c24b863f0ad6071c0e1846308ce10ac0848d5b2176161437c8ba90e5a223485f8b7b0c4a251c4a584b70a261a9438486f30d0a0f942fb9057041a2e54131858b016e02d48574d5b955e251c4a58fe91f563f5c1d4834321a23c8c85b80c31c0518fe1478f6f1cf23a541a181651e01125e557894712963ee47ef8fff1d9207d41a183a90212434479690b7018638421bdcaaf17522e74396888d21d6126c5bd86c50c4a150c4a689490ade15b40e381c306ee0de41bd90d9092e18fc04382071ab6356455a90a88c7f2ea42a180d92151125e5bd8115155e251c4a583eb092e3b2c8008e130212042c06380b72155125e36c8b7b022a2abc4a68947129625241038087017e038c86e853f171618fc05b90af1d4e3afc24b90b6a1bb25244a68207010e02fc2f68aaf0db22dec08a894712961b9c25b851310ce18fc05b90af16123ac4162833ca1b32abc5d48b9d0e5a223485f862507de4346147894d129202cc06c8263010e083c1568a42a19f2e2c864d069170543067bc856b1fd542f67dc86dd201142ee1ac8394a17318dc399449b929a40dc24d50af8212042c855c73d0e8942a637f91888e970b343a54b9f80962e7a84fc709229942263819144a0bb1bfc85e47d18e061f4238cc2110e312ad60268ab4a0a715148d548058a86201280cc6fd21fd404e14990d09cf3189c8604d3d8e12404a443c54321d121ee01f917290eb1c1c891487380a6427a437c70320a521b62a191c68e5b1bfc39648678e1239e2432c5431a79217e30691b490b701448cd48598e06455a428c70120b9114e01c84529093188486e483d8c32436241cc6ff203120de1a090888aa315042a8456d8a8615b20d1c0390345069601c81a4834300e40d0436180760d821b1c03b06c5028e01a80a2813f00d404f40a1806a0282052c0350149043e023810e8173011405c41cd8092)) (q (ReplayFast.packedGroup 6 0x20a443c90250e26173c39243718d9a151c1c98433233212ac1b851e18b4e15ec2c085e50c6a350c8f081d6a3db16148f5c4930dbd47a625091cca3cf18d42bd51e5832a06d28f1c14b0f9147860c88560a38f10d48dac37508a14076163901ca35b47348668312a22718c436883b1077e15ea87fc6310da2160c2bd90c583fa173225fc4bf0b621bc2817c15f1d6135160fe81d69297220438943718d2e123407a90e882133514834894b170640bc0848d45081e14544a58fff21fe43142a6839707fa0dc43fd8fe50fce0d92817c4fb09fa444a6a2cd45129620fa6a2cb8b12962e0c8179115218a45cc6a2860f174d40be5c18b8b129643226a2d173205d2e761b087eb00cd252e2b884eb0212020c5ce894b1a8a2dec08a91ad0a12103c5d48623203e223444590eb104a46d41b88611079d46b64a581091aab12fc1b7844a9a8b14144a5c4eb173a2e2c4a58ba50d721a6c6aa8b7b092a35145d4901f111620948e34d459aaa2dec4a58ba517160424042808300fe252438386370a1e46b41de85c3211a0efc2a28d450c22468e55a83f09aab252c5d28b8b09d604245ce85110a162ea45c1901f099235542f283df07720f3a4a5c10923461a9425d894b0a2610d48edc36f0891252e365894b128d47667938f2308be3a028d1c10921fb1b3c25886a5086635e41dc844ea153061c29f4f5b85d60b526adc0970179251e35284bb0de904268548d5b02122ea427f84fd1eb62dea084cd5b021243f44a3517590f221aa87ed0a921f9356e6ad81092152468a87fc4b7229543ee07990e982620442084d0a902122e2c88a90e9174a43fc5d490fd16f643ec24a8139201143a65c590a922ea43268b990e8a15304241758b9d09d642a48ec8ba50d7214245d4901f1116209486451d9a15204248e4c94d129212dc204853f0317062c83851298412171a854c4eb021242a45d4894b21ff2e7480f888b104a1afc1758ba5219342f45ca90ff0d3644a437050bd8d3a162437050ab843a0ca2854c50f0212356c8d682090b95356e084894b85fe2c22144c289051608840ed47058b8e1bc2362c61121510426855870502121b144a3cb7b09f64322362d0fd175213f486444af9e5e3c9c36e8f1282131c14084811900f602045ce894712963ee42578ba50b96404485e81f50b2604dc0998f2d1d92057c0b28ef91c223f7c04b80bd04ea09747cf80cf09831d4c3dd829e895f2e7408490ab0e0a12bc5bd86c50982125c37c900917521614311901f111a43ac2b6845f1d9204bc29d44af8102126c2578ba50b9642f48084705a15604240408b9d09d614242828ba916f6188c80f888d111643ac41291c9174a172c36b8d5b174e1c148398b95236a162408b8d5901ea03dc35586969ab713ac2848ba9203e222c412888d21d6188c2828b7b0d36102425c91290a7e04bc6ad51c9a15604242608409031214fa89dceb108be3f6a85bc223208942ae0848081171642ac85b85cb107e46b285bc081097a1be42e39073174e45cc89d8b82a1572e748558b7b0d8a2e2c88a8109010242dc5d285cb092a46b42878ba90c46407c446888b21d6209421a91c9174e41cc4f38ab32369472634d91c7a2521b7a8d6cb8b174a2e745c1857109ca44a480750b7a156042485b913b0a2545f625e86f8a277020435284bd0df2446c2e3512385ae2c2288dc43506ea112285bc1090d9645aa855cb8b222a042408c8081173a251c4a5845509362e942e590ab1f72404485e81f50b2604dc0998f2d1cc23b240be80ed021e1df43a250ab971644545ce81090102126c5d285cb21ba2ea480f850b170615c46aac88910f21a6c27287130bf2180485b449b8d9e020425986f909361bd2084cb9d0212446c89d91231752355408a8b7b09fe468c76490c9203e10a48be845f096e40226aac109223644ec8918ba92332355427e8f5a9aab448c5d48b9d1aaa354c80f90c521563d6e7ad8b82a15741cc5d3863b1112410c30885f7044642ac18a8b70a3130dd421984a70d5e1122891c63922ae46243998b7b0d0e448c8d1d0c5228310248d5513ba236140c275911b02122e745c191a31752188c80f888d111643ac4129141022a2dec89d91ad174e41cc8dacba5173a2e542e1869d0b12356a8d6cba5173a407c4458825111a43ac311869b081244a46ad85c323571844897513b885213ac80f917d06ee43a431d888d107625344a484b70df2161420486a507e21bd405d8687010e11242de835f172a1a7c89d51a38a12446a8cdc40907d9462631c86cb0e6545f6362888d22fa222a8c0c2a9054e021a8bed0eb21b62194231858509261be28a0c50522372e2c88a914122fa43ec862843320e62e9c8b9911aa2fb45048748b8b22e645d641f8b82a2e744548afc4e52019455e31c8e88a29b0ce48a2c6390e7145065c5810922822dec8a28ba5098612548ab84c316f62e2c5d290ff1a8b12546a28d470c7618448a685f6a2af2e945ce8b950b861624805514da1563f328a2d141021243a431d90771752451428950ab8432088c8558a42a28b2e2c88a8b9d203e222443c8803228a17e430c861114862e5434f91cd065a052c5b85145827a44545ce901f1112410c384894d1292052c0a4814516e243bc2fb88590432290a8a0c1090c762e2c88a8b9d0a22142c5d48b83203e46645d285710993) (q (ReplayFast.packedGroup 6 0x222c41d88250aa61b840cf8f5aa61f4c3c44653258366184c129532390662152879d0f311154c862cb855326361b82362c3750d8a112c22883bf263f10cc261531d8b2e154298dc83310d54c66812874290bb1eac42e531785920b5a98ac25b04ae06ac10f8032a62710d490653118b0e1542987c8270c89481610e9204a61b437c39250a386be428a985c14b10054c262b5900ea487184c9215307a1be190a982c30d185921166c181c9108a1f0c174530380c6019417a92f301fd4c0684c8394a5ff04c437686e925fb044c97dc0f701ea1a5a848c63b21214be62e3924b0b994bde165822706514bd607f82f125e71f343bc52f187320d4407f92d306c14bbe2b581cca5db04c40fd8308a5d7032401a804701da458a974c5eb07a91936329864d0bed4b9e30385c8a5cb0d441b0473b8c621cea971c3610fd61d9a970c5cb25bf020426152dd80f6130a860d0c120154b6e00881caa5b318dc1f952d78cf21a1c22652d58bca0f52969c7eb0ef54b4609b84c2a59f190480852cd8dde172a871c5fd21c54b2e1cf8d30a59304349498ebea58f0f2c2fb52c583da00e4023811f1241111e10483bf0dde1732222c445088e1a5a961c0f90d2d4b0607680fe8dcf1b9c2e685c90daa107426152bf8aba173295ec06300c201940d0879b8f361de43b292bb81fe002c04f52b380c60184006801125654ae623b8112a56f1bbc18452b58f361d92959c09f251a03fa958c0ef01fd4abe07b8116a55b464c07f52ab8f361de2954c08b017119b63368673254f1d0c952d04906214a8e0ff81b8a1c7438c38952a18d660b5c16d8201036d4a7e27284ef24751c7e020871ea53b248403387810fee043c009837c91b70e9c29380d111b543ce41286e096f713e45bd48718d3a1adc370887110d220ec81285510ce3173c3a144018ce20c421fec3fd00c21002432c6bf220a43cc43250bb875a42ea94dc82511154a660c781a0a52f092c0db529586ee11a2949c12f02291dfe07f91930efd4a4619b928f864a0c9c34485f10e694a363b18776a5171adc394520f8676483a944c0f302254a1e33784d18bb21342942d1210e52173c3338712a04f084c81352838d6e4962940c6b30d2d49c640e881b220e223c938527f8c2e1c8282ec62720b949f617582d6a4f718cc36a83930af549e61df85cca4ef178418c52759112410c4375273828249c689087290bb619c418c526f8c4e4482199c3330fbe1d02936c6b923191ab63568720a4d7084c437526984262074883886ea4cf032405252658c02181453c5263896e1bc2930c1b305b5497e1fb83f08e7318dc39c525d8392354292dc7b709160be292cc71309421ca28e9d1d30651495e2a386d50d2d44563199114a4ab1844929c6b120ad432635190c8a4a31774268524f83923a4a926c6050e25492e3668582a45f0cd4917524983660b4a353c6cb0d4d491e15e8b1a8d4f1a9c17f86f4a07740ec3a75245858a0ca2921c1b30ac149068798d82a47f1a9c17f901aa47b0b14192523ba23a1ca291cc6b3089d48de1148326a46b16142be5233857a48c60a083190bc240c2826c6af209948be111894ea45b084419690d4a45702c430c82190546095a914c7dd0eea03fa913c117156603d419247598eb221da912c28f1eb9488e15e8d50a44307247b7521f8d96487631b8734a43706fc2c15153821a454a810c6a72041486608686c922a5485e0998114a42b10a4909c213229148460fd81dca41f18e41118874a41b1acc226520b88661132904c2272089481e058815ca40b06cc41e5203825e0442900d1930ea147fe0d986130acd47f60a589e6a3ef0bac371512388a204dc1db84c29a3308748224ba9858a1a5a5bdc6b70d362aba584c88910f21c4a3aac6010d3e1c4a264c21d129d12fe113837184524442084cb0902120dc48fc8ba91a3212fc5c19069099112fe3aa810906e247e45d484bf0992448c5bd86d5072610cc2538486a3c304d40434d1989fa13fc5c18b7b0e1234628b9c5b30de5432636691e0897f042436684bf09930dc45c584c921922e0c33f84dca22b0e4c1f650c9a2e647da68cc6d51a3113261b8883f17164454084837123f22ea45c1863309920dc48648b8aa3f7169c3624d198a8e10ec1c98d19090d47e636886310e650dc61b88b098d662c228fbc6ab174d1d2619a90b686e313ac08483710a12140c2828ba917062dec3a4875522472e94360863308121ca42149123092642a28fac619239302c41ea51239116209486d869b08c61b7c37183770b0a0bac2bd868922452abe81d84d10ba6176438984a10e491d261b881090d9a12fe25f84b723921bd21b8c3710eaa143c5d484350e12042431984eb0a8e25344a489e7027a052c0a2814916e242945218619016217dc1eb821b0e910dee17f86f286e32e2c084863309d62e0c1bd8ba90a260dc4264cba509921d565408ba689931adc264872886e310cc08486d507260dc425591990e1612345b88131028204440798cd686f715c42888b7b085244dc383863309d6151c27291f50eaa2e9435d84950d3617dc80385f90c22444c38990ff10fa0ddc1bd4755a26e1c1c319854720ee2abc3aa85f6a3eb25344a4820d23ea2dc40a0871909a6290c40e821f0436441c888886f0576421a8fac31b044e08a48889086a3e7442423251f19056) (ReplayFast.packedGroup 6 0x1fc96e4283851617c414153fd8c42098a9fdcc3f0f124fe6448906ea7df13fc9f753f790fe20ec2aa53f5a2864fce820852ea7e310ec28684dca7df20e461f8787111d4fb630582070cb21c7c1e7535b8d364d6a9f5c21320c14fa608d92c0a7cf03448c853e58c0e15829f1c0eb01fd4b0e9d6839481f703ec961463f8c2218fa9edc3b1010d1d9e3b387ff8ffe0ffa9e8c3bb27b54b8e97193d0a7c30ef430986530b994f7e3bc825b8f9a0be2128c2510bd6096a9eec04b22c54f6e09b80e527694f663f6837ca7af04dc9cb52ad8592429a251d2ad09454ade09c92b6a7ab15d40ed53d386a20df29e8c0cd01414f3e04680a0a79b1b4c2888736a7970e6c1be53c98412021a9e3c041076e021a9e2c0ff0eee1d8c9e1c08b018202829e0c5b50c0e19729dfc139212d4ef63c6817ea7771dd408153b9877614d426153b780964b2a9dac01b0046021a9d9c195059d006600c8021010d490e8c19242a12b049484a92f3a5e6040a959c6cf0d9a0e523cdc04b06a22e720d1c065046a4acc3cd81a2a7630b440dc53afa1764eb6319857ca757048c95853a9812a17da9d3c47327354e9601b817f0f1a1e3c8c980099a62002407f4811894a204417c537583ee4dd29d1c0810229458e01b9162a74300dc09383a722c54e7e1a8856b06fd4e76045809ea73704cc9445399886612429cbc03d01ba021a3edc39906a20df41b087db0fdd4e561f783ed25aa4dee31d937aa33f1a6c8e643e98c0e467a13cc3e90bed09b613682790bed4ad607792f08147028c95a9298a727020404185750b954afe1dc92bea72301243ab538f81de465609380ff232a127a9c6c0f30ebd4e2e0ec802901794e260f1818f03494e1e21984ab0d4a113a3f8c7f1124200141be53858c160f5a836c0e720d94e0e01d83a312414e0604b90ee990f030c643537f819a02928d2c12501fd33d62a2854716922d342c68b4a99db33b48d28cf4802300440d0537d81aa4dee04880bca6ef00fc01e8258a60f248436e87cb05f14bfe046809ea5db15142a592a293db27b45aa4ced83de07a467652bba31e1d4295ccd310ea21d84921d1932575463e8c98102a11f33ec68a81e51a0933ee0f981e919f51fae1d887ea9847097c6464a0d8bf64c1a4f6c58716b5254e5a5858916a524964928c230b2e30b2492c5890b1a3092489c5e109ad210e276842909a51fae2a3854908de0e52157c2af041219721b2c0670fd60d922bcd1c521dd15ce09181e925d511f60a48145006504c630f86b70e850416358924280af011c02b8dc080b315cc24f40579922323c02580491c06379c02c85750af211f402b86f10de611dc97f405780ae01246f392ed1be6012c70180590aea384c08281311c0d12160cc82ce820b01246f38c8f1922012c70180590af211f497d810488fb012c70180491bce01642ba8e130af2015c6488c8f0d021a9435792ed05ba37cc6f184851c0e11144898e0080b301246f3804b1c063244647805903b600b40cc884308fa423c08948438096380c0248de700b2076c01681051c0e015c35286af25da37cc2428e1307661722242c6a502631b74492410582664ae202cc04b1c06021404080591c0e11dc1ca802f022501660248de703f637cc0fe8e1300ae124c36e86f91249015e0248de70096380c0828c91191e1acc4218057090211dc23e8e070576066402c81db03be07f40fd91571c2637cc36e8953141a27b436182e9231e441202cc04b1c060e4c02bc0491bce012c7018057090a04c4099908f1be6381c2ba86dd1c25015e0048057090a01646d792ada55a202a242d37b0d6601246f3804b1c063244647848480b3015c02c812f0266376470393770949210e9bd86b30092379c0258e030012015c6488c8f0db236bc07f877b10264df44218485026204cc37c537d8096380c02b805908aa11dc2518e06a6f7012c70183b1075a020c359844f086610e408949138a9e244a242c113005e4bec2bc839488fb11f42428696a11f020c040908ea6f307ec0ed53778096380c293851d1c0a0f647085375832206d29b9c69f152d48261659208a6e3160c6a2857aa6af159c101905686d718441b58566a63b186412c4f8d8d3a4c727a0c6cb26ad36466c88f41046a3e329b7c0d71ab54db632b86510bed4dae34a84e29a7b089c1148d3c9d3b0cdc74e5369821a3b029b3c2b30cb944562059114a6cb139438953638c5216ac32d53618c0216247ad535f8a8e1b54940c43325014d7636084290cc94d6e8f487248ccb139455746638cca179433151858c1646129acc12f02254d5e19b8734a6ab1aec272849522eb1c4c8ba86dea6a70e4c93d84870922160c3af81fd005a075a9a8c13102294d3e3fe8876a69b21fc4138642901b2034234448787261b5424351b98d8246e28c8cd3123214d2e2cb86dea133151c84c534986be15429a3c88b104a1b7a9a2d025203d4d0e88388910e854c6e98d85528f6b032c14e809f23061ed29a0c2c905b54cfe3a185db06214cf6370882510ad4cee36a857aa6731694314865aa66f18ac74453358a1247e2999c20303794cc633586670cd21a643df90db05ca119417584930de94cbe1088310a65b16141478644a657161485753298322075a983c61f0d6e165c983874286e31a5497b837106514c9e20483cea09b18648264f5b911a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3424854fd8bb60c62873d0e704cd53ee0fe81dca0d70724a5345dd8bc21774835886e90c31bf4430918d111221f433854f9857a05049bb54f78d6e450aa7ac2ab1b09213e155884ea9e70a4c32254f185264c3aa77c7f307fd2b769158adca92b0504381926b26ee1f4ca4a84d8a9db0acc1a654eb8be2095aa74c62726b5539e30390568ce319c438951038c46440a6b0c32d042218146b050a387ae428c42f54e582ae0574049814ea9c707e415c54e1a4ca1c4aa6fc2190e3553767e68fd30dba3e8aa6dc0db1ab514362869336a9b3052c81154d7807e0b6aa6ac3930daa534e3199370a057188c81551d38daa474a938c5a524f52f8e0a084fd24e2134a37fc4ff17c519b637f866ca67f189c3a153199e4e3afc0af8ef08cef4c6443b466d8cda19dc8c6910711164cfa336c5df0cd953468df8c3ca26318bc89854cf94ea13f452f54558c5e5152a03d4071b0953263058041007a5322a66c14b24791cde369850d0e6d3a2628790b88abf143474444439fa237e40b88eaa8883532c287937d1d9d08964f3855f0882110c11285f6a997182c20583d4a993102c1e954c7854a531610c9126a987102c8fa540b858a502aa60c39126e152fe0bd815486770cec85b4a6d8c6215ea52bc041007e159a3c0ca570f0229b2a5ec44313cd49b62a1926ca9771dd43fd453987ee14e2a5cc3a907fd52de3e68764a96b0e3ca59c6cd0af50996024804504c938260b58e08a96301440298582a9071874a4154af8296107aa56c1c9109152ae85d83eca95306440ec54a78c3a163435c856ea94b0fdc8fa54a38b1a1ae43704abf956e49ec55f54a18a06137a112c225044200ca974c0b125d2449aa4fc6150d59527631d83eca937020c04085cca9334c8c321549783f60a0a26bc7d309ae52562ee918ca9270984873856ea63b42fc41382610c8a48d60df9234830702c40c1931ca92318c4368857ca91f18dc9b553778e06206440e918d220e177c18c41838306481a98ec6190be24b5498e9377035e10626ebcf2b1bae05c473f548d807e00f4128548b805e053aa44c0fb029d49863589260a90f1b5480b425983560962a42c1af04a1520e2c68644a6d710241f94d3d9a7a4dac1944c4998aa31242c48c4e98a7165c62954818d0e138aa3fc3cd0bed51f64138646a64317ec990547b8bca0f3aa3cc6210c8951de366857c9bef37dc78b81651d511ffe3ff8066988b165c622439180a60e44019547583f607623fec7fd10a5468e2f885f3234531162c68c44a8e742b43af8490a8e3159c9ab81b4a8df0acc3068660a8db3d1c11c8d94a89b4c3ca26945aa8d720ec413855304661912a34c1611bf1519e9a882d6a8cb180434f8552a8c7518c23e84dea8c7110426e54618162517e30c83d6883f0b148554419883e1062a2ed1cd219a4352a2dc59721e743cc09848c183922304a27545984121732987c61f0bf604c42cb930ea8af16246c15455843218342fb508989fa050489087290bb617643379088a8a710248fa5451a39a128441c52a38c324c749518256a67b4cf432247ab8f56220a8f4d1e90e8510962118424a89f161c6c1544d851e0bac1a453a582464e92408c12d1021000e0238002a3a71c2c8e9474b8d2a1d2a815c6ff20552c262fe8b08a13f17f484f44a3824e128a3cdc3990f35028e0f180a28fe3012c3f852f5824a4bd2362c6af0d891b9e1db86e691b704ac46d51d580a64752819c70320654d0e3619342a6b71adc9ad53fb89fe4fea61fc4ff187d4bae08e92eaa5c30efc97048458d8e2112336c5d70cd9471e35791c68937020c24d50538bce414a809c62120254cbe15e932ea88718c4a21510d8c3e4432a1ac207286950a61d59428a897049408153ff840a4ffa9cfc3a5273d0abe30682aea893048c07f5447873a4b92960c12125814bbe0f492eea88b07b40d052cd84124b32a1cc4f7107142f635c90bca85f04cca1c5415840650ba9eac3bd28294ee609b93b8a76308049d852bf84064afa95bc209256d4dee0fe93d4a533078c94c4f8d8bf63e3299cc60726714aa606092a8a52f07fc94b51fb8d4647ea932c5fd24c9446e357911a90db1afc436485b83f2216a869c70321a54ca606a937aa3ff07dc9944057808a015a39dc6d10e751a2e35891fe8bd317a43454ddb8322376a442c03f11094d0e9a190d4a8871b449b8502b8a8640ac8824b0996124432a09c2c92825427e8f4910c9d1704f484f483d8d963a2a1b5c6b1036620f41b5821f04364d040194875866e21d2953c5cf0baa4a9a8adc20522b5510631a857ea87f07fc0da543d877a1964a1dc2070b9950e623c8112a53b1abc2b247818daa1602001d29d0fe2000c3c0810ea4a706d492981b6a86f1a8c2b054358caa093415c5433801e02e2a18c63b07e150be2ae81b8a85b03bc09380fea85704b46985429825a1b74252542781b2356aa12c5f107e9017e02f817ea84743fc2e154218bca17c412941a380c601840d1541f826e039438f506d840e41b2a0ec09b0bed506e20585c2a833039c10386590571505e21a814ea82b1964402408f811e02e2a09c2c7006550468bf815ca81f18b4a06c60b0bed05360a6803297531c2c5d4540ba156426ca04c147028643baa03c60b1d9e5016136940381b22ad2a00c67f0d0e1bd29ffc20104a14b76304903e8517) (ReplayFast.packedGroup 6 0x4c44458825111a20ec35e82bd0e06150434e930f28b628347c6934b231a034c17782ed074610a402c40a987d2559c05481b114de48ac0588adf08b3548c0ad41b1a8a60fa405481872ace1a6c35e82bd0e0628c4aa58a5b02ae04f4834845914c906861cf91908153530c1f480a903620af435e869b098a551cab387230e0622bc4598a2d0d660504a678f372476223444588890e2220ec412904310de177c10b8215231a109c218842f089a114439e849306be0dd43c986e314d60bb40d0855484a70af4381933f27d62234267888a83631a6c26295670616061c0d882b30c1a53b41a78501043254cc8b2825309720bf4a72844b005a5052280c72306160cf20d8c4c50e460c2c5f381870d7a0af438181b12a96055c09e93eb1432116621484f92a064ddc157d27709b106c635e8a131142227499f841d111614fc4128493096a12e437191592a5902a61f48501036222c459794c70d66265c159948d0e460c2c19e8ad127d6116409e81850302056c05480bd055e06bc0d580872222556c90642af85660b6c16982c7055e42140eb91a891630fa428081b1056652343068435116218bc10c91c504ae02a489ac7090e36279c0a290ee91630fa421a869b0e461af4185833d11621acc989845109260d7c1db91350e862234445883b104a1b8c36f82eb0b0a0b4c1a38105033e06bc0c2818122ce18042aa48b1952a1e06109954483630fa4ab3869b0d7a1b6452f88b5116228b421a86b32626114424983b7229e2234445883b104a1b7c371858505d60b4c16b819f058e518c93a818503024b44043845508de06c40fb87810b1229aa93ac4350d6611441af88b1116a055c23e950106da17542aa8a6aa29f1d0c89ac5db2a891406ab3952f0e461b641858501055641a489a4501830e1c8c1858501067a54a41a682b52a864c4c17e815702ba12d409e803d22b24fac44c450188b2286a1f4d037057a0fa461a90691832061c22c8af92abe2224821955724562a1a22ccc5127d50fa681b8501229e116493a83e8a29f40dc28083e9057a29cc108914ea4eb05049f5514fa4ea131439194d11e6d14061f484c50e460c2c2808be7855644d22f1c5852a7914062808187206e1c8c185952b1112410c2f1833d29d9178e15e926b1445140615e9562899f463426785e287d340dcaaa83e918121af453984352ad211669158ae287d340dc35e84590a8a181c1f4888b0f7e1404ab58a668a03061c81b87230d7a0af418587092a520bac17285012aa253b4a2a833c8a0314048a74459a06e1af415e8703030e55b444587bf104a41a46078a670a821a74159918d069e0bac17182e5217a1b8c37081bf182611642c2948717cd0fa6303874307d20aac8dd5555842240dc35e95552a8a3022aaac211057a061cab6888920865552ab6c1872a573cdc275952aaad70acc8dd43e987d240a2745c5f11d164faaab4c2132a01559e196954690c720944315565857a08444375563842221bc88388912abf13f479b45e38e06189c10985e290c7150434e88632abd558627b8f36973b1c0c10885ff0bc50d56098888d1076222c35e82bd0e06150434e930f28b628347c6918d01a60bbc17683f906aa2e72aafcf8d26960d7c2498448a6971a749a555198d3a5462aaec43514e6084418c813d13cd556e1db8450a2e3433c8b85559810e0c2405681b304a1555e108955598a20c6289ac187082644d429f84b52a5204e4316834d2376198c19e85eb0412471404394e5017600b4a18937b050d554e15e831921a608445115551821a2972aa7c6170d59553610c8252a1130c5488388912111552e21984a724190fa62d283e8aa93441c44887d7103610a427c87250bb21362a9cc41d2a71540e88388910fa610a427c95032319551e35e869b254d551621a9500aa4304c479b84ef14c9547e1c98490a54f0af495391cd2a3e5482aa1c3090272550620e853eaa7f0864143553d8daa18d42be553b830e0d32a9cc60b109d54de122824d0bed54ce10c948d0c1a18bc427916504a64714a995535830e0d3aa99c203084954c61a790b3069554be159860d237504ee17e813aaa5b0bac1a7552b883a14f2a94c34f0696549e155833caa4b04c444688270c3e43cc32282eb051e0d3aa91c13d27d7189c9f545398dbe190c2498538a9c321e4a7054a182965282a90d2a723d1547e43b85db20c64352a8ec58d0392404aa8dc10d1d7d545e1078293047d4cee31a933aa80f0af418c49138c5a501a210c62b0841135e15e8701028253e426b8912a9030acc89385f10841416628794811d11218607a81168cef182c15984212a2e1972210c60d05661974a3783bd016210848b4885f20b20d3a2ebc8610ba2175c33b8712a13f187c84f54bd822e2acca5e55198b2e51aaa8bc2b30162449ca30885f2a2b086ca0a55138722160a876c63921d954462fe8712aa1f3614205942707e1543682d82fb036d542e03d82b8a2d30bf417d915922d2021a3acc5410eb21d52a84c38d06b954161519504802f1fdc00b5501857a13744f384eb027a5404394542184224d0a157c20128420aba928c87d10ee46348929250aa0f16348c3d0d3230e360a144c28303fa0a22584c61f161153fe287914c887710ec28594ff2045541610c9324aa07175c392491392260c62a80d049063153fe36a8393090e)) (q (ReplayFast.packedGroup 6 0x2a4ab08703057a222c21d85410d7a1a748c684270f7e1c4438483550c5e0aac4f39501299205240a2820d0af250321aac427061e06c405490370d7a540410888cb06aa2a1a21dc709061e06c481b86bd0db25514106821114fa1514308863f223642bc2fb8203077e18bc31a85ca8837187c321430f836240dc35e84cb08361a7418784352a02084c9158aec861f1af481b80a90362132c22c843b111620942eb810503664c4c2c28493061d106e26581b1015240dc35e922b0876106c338468b87be17da338c6bd206e02a40d8843b057a1c0c21a95010baa084c5768431153d10ee3a18f37267e40a4279843b159d106e265922b111620940d890370d7a10d420d85d78f022a7a265c1b1015240dc36c84cb0d3a175c4d589ad181e2ce408281b30d160b4c1dc86e48baf13bc79b8889208648ac2eb904d0ce11b9617d82fd219e5562338c2bd24d62a7a2ebc2bd24d62bb22e8d1bf1e6d132e265922b0e460c2c19e8fdc899702c42658619209d132e35e9037015206c491586711112410c44582bd0e06175c2ea85d1063246342658c0f042a530c60c45d78d7a40dc05481b1245619c4446883b1112186405885d7181e08548518c188ce33cdc99f84ef15b1175e821922b298606c481b86bd057a1c8c185926b067a2be4a268aec842f00aca4541b1836202a42eb91c70d36559c10b86bd057a1c0c21a9313100620fc359950108a2124c0a4814509d617540208f37111610c441288bd0dc6407493e42178e12559c34d86bd057a22744508a2f0c02085c10a8a31086a200ca808149028a083410990ef281a18bc50945d7836202a428a86d90bae19c4358c6b106ea1b14228844b02721a5416b4671aace1a6c35e8a2b09de13943328671084e0fa22ebc1b12ace175c2ea85cf0c0241840a08a608baf1af4054869b2ace06c437285d7057a1c0c2168a6108623cdc88284eb09e6298c88a8a5488631acc2a0888d111620ec412918d084e4834228849306be10c2372ca2f0dca28aa2ebd5670d361af4a909265111210b443c8a6114ca085438942178bae109c92c871309d621dc271902520c6085a39fc65f079e16149a446e58c0210b2338c86b10d221e481286708bbf415426144598c261c242a294de889320941f4441b820a47b490643e98d5e42bc1ba858523d611220d8c3130361085e3a1813d29f906c60d886bd01521a6c1f48601085a085c20d44318aaa1b8c0cf91c2883702c40ae815b02f606140c0813d27d6106c989883f23ea124c27583f727e63cda20dc0b12456238456a88e30566217c97481af0836021a1f4c1b10d3602a435e84310d661af422c8435262611442498041076e540410685db04261d0c445882507d1116691580b108b22b4a0d8c2170d3602a435e81b10c0210b42ef93eb027a200ca618b348bbf48ac54d8a93056610d4893820d2a0110b627784e524b106c621881b12a4610b2218c141253d085e35e80a90d362c2410a85fd042e10c409e84cf8162056a218c6b302622224821888b104a2234413861f0d7a0af438193eb063208342ef84cf231a109c9068451092601041db83e98dc60bac16981af245602c489388e92821085e35e80a90d362c2410a84e50a2a17f41f4813d042e10b64018b3087d34fac18981b086671c2438d431386ea518210ac131111620945068521269506c69158a968153085405481311112410c81b82bd03620c4c199955d18110cce81b8215062602a40988889208606c4ab28a72862706c405482150262222c446883b0d7a0af4381869b2ace17f451686b310c629ac10bc6d9215e1b142c281812a4906c681b80a9042a04c4446883b11161af415e8703042e2d140d88c090d6620949898863092630a408281b30b0a0c3e16982eb0dc906c681b8215042e2d144e482bd0d7a02a4098888b0f7e1c444449043036230a4a82926b15c5085e054869b213e0af435e813111161efc388821506260fa410b830f0d7a0ccc21681050366161416982eb21e510b6aa28c008667551459743138282085e15e86bd015217f410a81311112410c44688271076222c30f870327d60c641068217099e2b743598862842f48ac54a4215885a0504a2982bd015204c44449043063208442ef842d11161af438183130d36463421482151136552c45442158e060af4098888b0bbe1af48c68429085e10c41088215042e17543df871103621cfc40583330b0a42bc517954b14b10cce098888b104a2234413861f0d7a190c36f90f3074e0bbc24f4313857a04c44449043063208442f090f7206e0c4c33484d9146a13e4aa58a5c86270af4098888920860c641089037042a085c2ef83130d7a222c381918d086210bc46583328e23012402382e88667233c19945018fee0dfa216c0a9030e1404903869b085a314435781311112410c44586bd057a1c0c18c85df231a109c8da442d8262559c34d888b0f7e223441d86bd057a1c0c38886b32a96218c52c8157116e22ec6a8813d02622224821888b104a1af415e870327d60c642ef8217042a4634213920d092610b421586e30dbe1d04176858d0f460732388ca2f113e0fa2280c0a928a6061c81b8c510262222482182bd063208448348a66899f0414996932487d31a6c584813111162094446883b0d7a4c3ca2d8a0d1f1a4d2c06982ef05da4e0c41184e68363) (q (ReplayFast.packedGroup 6 0x4bdc4e389c3016e4e44446888b10761efc5a186b3058a474c1948bed0be2071416a93710afe1a1c3a042d58d6647fc0eb81fb05a91d0616d8b8d021a0b1419482290d660d9c5388c270c064bdc4e389c30b0a10ac16a82eb05ca19ac2a8835f06ba440c019442b840606da0e2c2db171a2d0c16289c3138e1acc8e98bed021a13fc8998ae10c4e4e4444590db0f7e1b0c1bb84690cea0b94175901a816f15342b482db171a1b0c8998ae10c4e0d9c538820f25ee271c4e189c513824e44446888b217e209c86d8b430d660b148e9832917da519c2f8822909fe043482b8c330bfe0a4c42486470c8a098c0df81c503820ea42c285a3016e15fc1c787f906ee00cc23480eb08561d0282bc2db058a0ca411485f10bd6270c4e386b325ee44cc2d2856120ae47fc80b857f0d0e0d6407e8032a7230b6c5c6906f09fe13f45f69023180d0b6e16d814b180d30e675581651bf10b6e16d8c3b066e4e4216dc4fd206e0d9c5388c390c0a270c4e38143028e43bc3859391063e0c745a186b3066a2e3457086c3041e1ca444687a914aa0d0416d815d033e027411f8293281e30ca9c8d39127630b145a15391938e270c0a18147241200cc9c891110d5e0db42285391a4120d9c9508b42a2e340dc61c4aaf885213e43608aae90eb18ac43a50f18c7243c21b3cb430c32271c4e1841f028e050c16286b3043a295416d81ab035e00cc8888451241a0d9c09c9171010d4e0e04980328fb319d433787d91cf11f3e33a86690bb6173c3e78310a2071acca8693168afb160c881857ca19b43348db52358c4217f4389887f217e0a4c424923521c54dde19b93cca6cf37cc75381651e25451e3159146a6c320eca32535d8852050426c5337a66e13629a9c32d10b24d3e86691cea693052c9485337903a1e240bc532d90ee473a850c6bb21414c960c9822aa59b182c1e752a78c1a4d9a93ec1d705f654c28f4c32d23d149de31683eca4eb07b4a324ba7974e02a45ee4747825205fc3a382f0a4cb0cf41a652598f720a72922c6b729ee4a6c9a551eda4f625a28f5c4f724dd12862509120a38b0cb49534401a2421ca42ed8400a0970cdc825477f81da046c3bf51c38c3e44828e0c20f05264ff28a7c563229d4686108832d28b91f4608687d0a29f3a2460344cb8b0e132a898c50f09c540ce8929063206544b631788cea2370ce482541838c32060a881c3b304061732827c63326a5195632a85f68307060ca0548e18c162382625c6b90bfa16348ba4bd98bfa529c9a7871297af16342c38c4a97ab12dc5dcc6a50de92dbe1f68b1987620e5237bc6cf0ded25a64b486b3163125ae1b4946092d32dbc5dc88030292051421a896912d62f544578b1897ab25a44b58b6f1772200c0a4814521de20fc21a87090d2e2f542878bd897ab2dbc5dc872316324c4c23890210dad2f4e159912697875074a444bafa51a4fa25b7d04f178613c481b8bd709ca40345b78511175e440c7628fdd175e413c5e1872f26a204548b5813317aa12548034b6fa09e2f0c81b8bd709ca2dbc79484f1201a13145ec851317a638340b0894ba23a1d3c94f91211036199c2e7894a97a711541f383e11fe23ff41cd85270706401c3f7847323263b149f48e5e96df413c5e184f1206e2f5c272900d098a2dbc5ec85131fba0d041a191991b0a2f545e991158d361adc882c5fd24b12dbe0c08b6f21ba2ebc08a810d1d89440e0868b6ea17b03cca7250a3812e053a827d04f21462f6480e84eb21ce2ebc36090bd0e51439e282901ca17b4074275888b21b6061c8518bd90d82102429f849322a62dba851c5092039427e1de93c8a09f41a45dc50299c220594764501d830e19da7adc4f318a31b048a14c29896e14fa604c6af0ac1300635786cf095647025f3c60706ea298a576c4e50ea92b7e110833295bb144c1f64a8383f2065c13481d694db0edc020804d01b2456a195c2cd0655298e20583ce94bb1acc16d4a57827a491252ac6b32035288e205862d228d1c6e111871a943351948d08754939303b48b142a584320a9499248e18e1644c2467c7092819232e277935c91771afc88146ad877e4b32304c6090d5922de0ca93b091671a7c9b048b18d3a3d6a457c681203922a601c93908e230bec38848a185460d3a434c2a32a99218e03e85cc90a3048c8b14289a29a18ac42083390556459442786d107c20a223c9c617207d1e063688a6c8a0f0acc283471184060b4a372c13d02a519de204853c8ce3143c26e460f83fe0d3a2f1c58d0b122d2a2ebd0f710a1174615e815f063115e63078a568a0f449c2f886768997187432144598392439ca2b44318eaa4d3ca2b4355857a46da187c50522590b8e2839336855f1b54a8f41b1a08643dc15740a9a06e02a428a81b106aa174415e888920860b8c1088355036202a428a90370d7a21bc36c870316720c3c3018430887718b41f844318d3a10c2187cb390d62303a171c88920860d5418781b1206e299c17181412aa50b8e18781b1206e0d54533888b104a1af415e8703087629f42a0869d231a109c2148a5d05c60bac51a86b305a60b5c44282c7036e080ca9e8a830b1244ac36f42e38d3a20943df86bd217a0b8c3708a83037e178a21dc30f036240dc05485150db21ac451a43558d7a0d54108954486ab06c481b830f06aa1af43c08a2286ab) (ReplayFast.packedGroup 6 0x1fe44bc455189ca1344029804d09260fbc1fb83f50a5218dc319882912e625e2268c49313ce258c41989770aa213444af482fa03e25a2268c4e509d6014c026872b12de17f44fe83f107ee14a4417882b104e43dc43c87130cd213444fd49fd89ca13ac2f286370c660f7c4bc8969203e222443c8755225e259a2a8c83312ee13ac285850f12ba25e4360872b12de17f48a1861f111a222441389fb0bca18cc1ef83cf12d20dd44b385870aa127ee395896f00a6014402683f107ee190c2c290af0afe27ec4b34973a68a25a2419c83313ce01c403686a1098520ce96e896f20e6259c27584930a2225e492284ab12e51cae3168053009a1caa2a8c6010d3e20cc618855093f7161c4b449f98c621b44a5849e78a6614c401180210a06053c25b89e712d20134037807112e645ec316896f0b9616344fbd1ef1e5d279e029804d138318cc1f847398b5652ca358c1fb03ad107e39c94d90d621ce420f89c109fe13dc5f549c1a9421ce220fc4eb140e281420f480d8d1251ca3fbc40907a11ce63588bdf20aa13fc5d846b18e721ac45e284f520aa2ec2358c63720b21ac48334739866e13ac39c47d184da2ad23e7c729209239e226cc3c109b1116e22d845f1d9119be02993da8cdb0da4a84461789e213dc60f426784ce2f6c0ba8c1713fa27e48f1441f829634f2133c175182e41541338c55083e22248218175182e10d481f861713ce2a1409e821106320af45d2426782ea305c21a82670a2a107c44488790cde0cb45ad8a850d664c4c22883b7016219b2337c175182e473c8e38c46883f19bc62b826717f213cc20f473d857a1f42337c175182e19bc57b850f228a19bc19c8af68cdf437433787d30f7e05d460b8bf91d121b445d28c4d0392488a337cba502ea305c86985e1827a416220fcf37174905d60ba86ab150205d613384f116b6099c62a851513fa27e40ba841f17b617841628337064a050c0a392090066253c2f985eb0d66295495084bf20b60bec1b68ba9210e494c91c86d325c1178613384e518ae1f3c88e813d0bb1107e62a8175150a099c272871882eb05d409e841f02822f6a0bacc551382099c27289fd13f20dac623869f02ea134c3378429253e2fe486e8c5682eb099c272817484cf099c5d245d994aa48f41a0815684cf02dc1338bf9030e02dc280c4a7061d0a46094919084cf02dc8348c1704ce2bdc148813d028244cc5ed4291821a02dc8348c1708522b8427e829102f24cdc3c485d927f10a4605b9069182e10a457084fd01660a4426c881b111e1f3a033c0671a621fdc3b6943306fd0a461338af70c76043405b9069182e10a457086c309fa1764837888b0812436c4064267821a02dc8348c1708522b8436184fd13f627dc31387291116222444790db21ee1e1c8a98469073a099c0e481c105224fec26c8179018604ac1e0850100cd0a4605b9069182e2b8427e86c308520434394888b21b611a41bb82670392313431981bf0b061a240e09153073a223c3c3888d217e189c4fd89f7027a05045ed90ab150a083c2f080b302ee098c09582912321178605b82d588120fc2133cae10d8602dc8348c1709fa1ca444587bf111a42fc313825d021a11544fd89f724460ba45ed82bb16b61acc2f08a57041a089c13382d528ce061c0b08e708bc3043436184fd0e52222c3df82e905820afc21490db05ce45542349153073a223c3c3888921ee189c9fd84d902f2030c2f083c10786417439e81f10e892b8605b9069182e315c5708bdb02822e9415e850921ba4cd48a68bf9189a2bdc21484fb039206c43de922295c3315c05b8a71866e271e2848738938327f44fc86011381271619682110c4e1c9a4e1c205057127061b58c46917702f46ad92368ff318dc1fa47cf90722e922edc4f9085255240d883191112176c3924703a0922162311c66b2399094e21a8670816f45c412980b70c46301a358c68709b61cca311c6710d0e453a18bc605234102de8b880b70c462d0a05bc0b7178e050405b8bc7171a0af4538832d04220c5c8838883239e2d0c3588c268cdb4c4c968815c8c4702c430c89c713860f5c1ea815d06de10340c090cf290a021a16dc5470a8a1722056c0ad04a10a9609e880284a7094c3028a710c02309c2fc905084a702dc5e382a5065a2d0c53889c518761c0c61982a5171a1b0c05b8bc7065a29c461385410d3e531c16d8ae104a6301a16dc60d016e2f1c4e389c3298e2f4c7458ae0854b1c0c6198c3b016e2f1c15285db0c461f3c6178b8d057a1b0c86a866d220e1a7c4418891184e411c93882da854b1c0c6198c3b016e2f1c39382a510ee40943fc8742854b02dc5e3821114e2084c1528ae08e4f1c9c45d866b254922ee3a186670e4d1c0e61d8b8d0c3e02dc5e38703057a1b0c3a1888b1112410c5a1922d14e2270460389c5184e150434f918d084e55a445d49c5938e270c1b549c1816e2f1c30f86c30e862224821922d14e202dc5e386c3168617f44e389c306d6309c2a0869f04a622ee9158ae08ff31b0c5c647418bfa4732152cb43054a473c61343678cd60c5a16dc4ff17d9071610c90f0816f0b6c05b8c3b066e4ec419240b786ce29c416d913315c2083c5c68627016e30bc0e48b43058a0ca42f89391111a42fc8758267109222ec0598c3306ee1caa05bc2db171a1b0c8998ae10c4e)))) (q (q (ReplayFast.packedGroup 6 0x147c6788d211a9207b43f58d350096323e1cd8920990f411c1e48d4099030e7c49047e381be411c1e487e3017131b613a80bc98d3411c05c80df079231a43f1c0d10fc6024405e82751a5931a614880b918cb048c0818c63a3264ef2148d04721e2152c2a292970d0a037c1e483b7017201046538ca50a4a0344631804f02662fe48ad80871946327c0f0804b07360a42631c0b9208e0f2465280d1194e14942a58545252e32646498c63193e39c40f68c9b05c21d1a631c0b9208e43c45368c2382ca31e25c6c5450a96423c94b8cec96f717cc2a285e70a96308c677438181b20e025a1cb4301412b760779162950b03bc9ee4a5784121c7a502c45f093d27b61d383ff22c2127a454c0cf019231a23f1c0d1190d1a1601b803919311526661839f19751246048809702b50b6e2a38cf513da3a2c2cb8b5281fb28ac2728a2c817302e407e8ce884ab2dec6ac40fda08e010487883b704aa03f407282db0d0a19f43799071009a323a16dc0fd0792010434286912772323c1ee83e1009a1244570815a81fb09541db80410bda179c2a383d505b603f429984a7295503f62f686910d26152c2a492d1191e0134048803302a203f45fc847307d90b6e2f383d501ba0edc02086850bda151c33e84ab0de642ec1f8804d20e109561db80410bda1a442f985e70a8e095416d83d5096e12ac06e90bb07e2013404880bd226a41dc56e42558a8a151ca0d8a05076e312c1e485f30d2615142f385470cfa1b6425590bb0816171c54281e104060b6412a87e307c222a49cd815a915333146838d250be6179c12a86930cfa0b644548d3b174a118451448a985c2047c6548c731a2633cc0769303115127b62a389ed19e91f8e63c8c5b1906320463e81252896032c946905685b717b42a285e70a8e170c16d86608f6b079411b825f0f691dae076865d85c24bd205cd0470d2219f405c876b19be0eb432e83d919c605c46588bf908991976059865c8ed7411c3b583c90fc631bc9e187610eea328c69583411393512c68e47e3876a0f64348867d089a2fe466281711aa51dae05985ed0cba0fc23aec763013d19762f686910cfa0fcc3f5844c8173411c8a287e3017219741bb876a8cbb19749e187610eea1d744e48a570686345a52bcca12896346a4e4c345068234323aec65d27861d743b492a904ba1d843ba9183018200d402280b30a8e152c12f89c914ae07640fd8d23289632aa4e4c3c906ee1a442a3854b0cfa0e7c0f9875113921dbc092844d02b62e346599475196d2e362f693a707e927262a3854b03be326a3ddc12f173d1dbe08d89c88cbb0f2463b40b986ee0ee405c80c1018a1dac1e48c4b18d102e62a283b906ee17cc2f3854b0cba1d843b693c30ed60f246258c690ede02e412b8c6d0856420c632476f84ba097c5c68c668ed702cc66c465d8eea0ddc059865d0016022c66c83c90202317232ec0b306ee325c63180b90ede1dac3dd9183014233641e48c6919b618f414f865d03ca319a66dc7750a8a0ee42a3912918d6512c62e4cd98bda0fc264bc3b90bda312c1f84c6384ba2e346318d0104be34441a18d2c989715142a38c4a98c7318c12e8b8d0eea33fc1a08cfd2896326a631c77504be325c32c8d0d18c60d046854c638eea318a64ec39d2855325e2a283b90a8e44a48688d0b18c7512c64e47e38a8a151c67083b50792318c01a808b018202843b0875d0ed202e412e87e3171a336412f8cdb1897196486847e38eea1f8c0228ce5073e325c9f48cb11896337409281f51a61312e61d8ce5073e0ddc625838308aa4d428a2c377016617b492f512f9ab22dec6a05103825e4a22843c04f01e6421a878c6910cfa1132427c84f016d42ae4d089bb09ca27ca492c3bb0985213e2a2854712491e8608f82e1109e0bdc3d087caa10f152c2a4803d270513860fc827109c1419e04680cb013d415e01b8235013e490c44f800d257a1d42828c78d2326512a1c0c2751ab50056977856b002a0e02823c6910cfa1142502c2090dde281280dc04903d21d42682c6930cfa0b5c9764c0784724a62427c1e705c2072a32ec5ed0bce301c4278b8d0cb9213e68285e722ca213c0fe8a049a0b1a1433e8c3b1a0a1bca542c6850cfa2a143794e8b8b12161c1334af78d0a15142a3867d15ee1bca738c5470a9607e40ed4d3d8206012c1cf92009a0b151c2a581fd03b533de0758110985f30bc5b24c5785460a1a62ac33d069131366718ca918e64bac6604c4b99be33642b58ce4986730cc6ac4c478c021a7c9fb87549877151c2a593789867341c2b58d3a97db17cc3498bec85b7081c16d4c318a8a152c5ad4c2f946e0cb45904c278a8a151c10483b90b91308e12b81b6983f07f40ec4c178736458a603c5470a960ad415581d897f3151c2a4847707292fb6a04832897b74bcc17848a9819622a25e9c03903da46425e3c0cf0e8d2e9667b8d17046a31da5c6c1fd09c12dee3208d1696b707fc0db4b438016512257bc6f5077e4342570c0f327012a1634285450a8e19f42e181fd0dea0efc2e34a5798463412502c3bd05b527f61dd915c93f73ca480385271ff9279e2f283f292e714942918ff88b8310a45bd45518b7e170404344d18aa2258c2688053009a10241f748338d36312a2a8c551206e25da2a8c55112be134441f455189a2014c026855109de) (ReplayFast.packedGroup 6 0x4e1c4c989cd09ea006c03a8113135e144c272936912b51fee11b8f3a8fd71a1442047e382de05ac73e46a99baa05b46d946938d2a1142342c0410cfb19e434384508bdb0104352916c8af304a472445738a1e053a202c965080a25d22a5c93f080a255a2a4c69b26a9151e0c3815c89c324b448684ef120d1306151948c880b1aa42bc42db81b2538a148c25f0539095632083a90981068630291e881731b0c15e85da80170ef46254009a08e02e4005800911520f240d040099a9a02e48788291001232b4005851b080a095463b8c8705b607840f981ef16f510161488cad21e202e42028c8718e61fac637440581720a442f383d515c2059482390f1076e101469b8bf9198110163f58cbb274e332a12ac0b90012146c878829104aa32b4091803700961d441cf8c77190e0b6e16d87610eea4fa46a98cc5274e335216dc0b90bce0f540048c770a36002c2a2854b2786499c11682db08562e9216dcc8d07c2353a148cd4d208e0f2400480b90a4a350212ad047195a02e48c993ab0012010c9f4825507920a448438cbd0a4a32fa148c009017233342928cce84ab002487880b918e2318462f851b274e31ca004c0b9208e00241e4800b115232b409193bd017232b4091918e8087460c8c98b428013002c2f383d503420b6c00480431a7e345412a81f11a45010e004800b008610140fa81f31a15010e1d4839f052234cc3c78053008510160d08cad274a02e2004c5e705b606841ea84e10a8e002412ac40500960e6c12a45478016151c2a581e103b6423a12ac0b9195a048c56e876f19a6421c661400989c209541cd804b21e204e42f3800b05b6068482383d5017232b409183b7008202bc84b8b8d15ba1dbc0048cc9210e32d212ac4e104aa43c409c85ed0bce002c16d865f0342411c1ea80b9195a048c1db80410a8e10140579097109e33ec00484a72176343a202d04721e20edc05c8d390fd62fe442d4009806e0ea432084050ff61dd400444e184aa43c409c85ed0bce002c16d865f208e0f541db80410a8e344469f81f3015e425c680804909c20e7c69990bb094e213a270c0b90342179c1ea8cad02462b743b78ccd210e32f212acd410a8e411c87884ab2176179c25b81390bda002c16d865f07aa0edc0208255185a02bc84b8c3285b743c482382db0dde309a16dc1a1208e43c41db85450a8e13842e185c70956078485d8549017232b4091817f274a1e341cd919305b515266568d1f20a20a42270c00b0bda179c33042db939232b2148c1a1017232b4091817e8343002c05c80d1019e344202fc0cf02fd010e3ba85e7208e43c41ea80b9195a048c02085ed0fd60fcc04893e321dd002e82390f1076e01042f3829107aa039c625800b1956017c651804303ea07a464f93bf1935017e148800b0bce0f5405c83dd18461522021c0b90016411c8788043193e04a41488c5d019200d41db85e707aa312c655857300960682021c0b90522411c878800b18ba032401a83b70bce0f546258cab01ce0104536915b18f2013c02180532786324c6518761023a4b2a005c573208e43c41db85e705220f5462580b90d26151c33e800b0192030c63a8c5b07ba13845368c6f18ce341416c856b167e107425b82da8017002c02f80b88a9315cc82390f1076e179c14883d51896151c85d8bf908161024255884f1985002e2b985e7208e43c414883d50a8e2a143f1800b18de42ec20584090956213a005ca850fc61a1405c8123208e43c41db85e705220f546258041190e4f0c0508089000e002c8b18ae102ce15240278bf921de03cc66545498a920f7463d4ae1a1e22b8464287eb19152b861ee83e11a6d2a1682390f1076e179c14883d5189602e40208c75190e4f0c6698c8d009a0f84570885b9a9e059c66147e3809602e40918037073e4aec342c5e7208e43c414883d501ce0edc02081f503de07a43428c6b277e319a342d04721e20edc2f3829107aa312c05c93c324ce08b46188ced09c231f202fc12300be15ce14880b90d0a1f8c63880c910b634d42b98c83199d216e82390f10522179c1ea83b707ba1fac5fc8c891a9205c465f45738172411c87882910fc631c406483b70bce0f546258d4b0d0a048c01b839f0ae632249e1876123064edc80d81f51a0630ec6904573a08e43c41db85e705220f5462587e31a9631c434280b9008201342708ae11a0615cc65f47e3a08e43c41db85e705220f5462580b902f6010428d87e3009a0f742708a6d1a0a33b442d83e115c2353c69b839f1899216e82390f1076e179c14883d518961f8c2708a6d1a0a33b41ee80b90a361a1409183e11a9e33446398d3701920e7c54247e390b61f8c6344c878192320e9d58c7fa51a4f3a634c291297e02e242dc0b90a361a1482390f105220edc2f68c8b18e64f0c3b083f50eea2fe49f48cc08fc71a1482390f1076e179c14883d51896039c05c80410fd64e9c3f18c5b191a321463d839f25d607d40f48c83277e31fa3f1c6850172030c0918037208e43c41db85e705220f5462585470a96059462f8549198632e49e1885b2306406c65946858bce43c414883d50172329c28d8ca907c231e40b2816119264e9c64a429181be411c1e490f1076e01042f6829114da45e48ad451f98c64fa2148c0b90522048c878854b0a8a4a5c34281030eee31a43f18c870a4a)) (q (ReplayFast.packedGroup 6 0x1e4e11b90668edf006c83846e58036427a1b1c35107320d8a342c03501821d122d6c0c901a236722cdc70b058a4d7a270c07f00fa172a213c01b0d0e1bc4a00820923c11016352844c85af1aec24a934a83b31acc9a0419584460a1203cc01b010e456c10386f280ef181c2da943680eb006c027919c80e71acc19f82d305ae07fc0ca81b680d3006c35982d7262e1a5445740418b5a196a00dc01b0d66010434994d6807f4d3c188401fa92a4cc43e9401d8d96158a00dc03f12060074486801b003e2354427892900e624b427a86371d121cd4483833709ca10a447c921311fd00fe03990dd1259007600d80730ac624b200dc01b123a007c46a8073125a007403b80790da21b2c0ec89191246172c8ef88f8807b0f648fc401b909e01a401e803f10be01d403b830911f22274427892900e624b401e803f003645bc47f833728d9006e03b801f003a075c03a801b1f463d9c17081111d5501ce2cd879309c25324202842729921014039801f00ee0ae401e803f113a152e79e86851b19109e48e8293113910162cd94c909c2189c213803f2a9e225c16982eb0dca1adc20289490a96228c34e85fb0b2e0a4c99e4405a992138421380a912da229ca7884048dcb00fc2cd82d3112e5324aa791b309c2189c01e8267118e25444b8820f0526418484286e48b37109c01f859b084e24a2342c2391f1d177e359905a8b371acc169905b12ae0bfc4ba80a91411138600f8427206e23ca213c7f70e46010421384eb107e264c9c3885b0d661382213c0790fd618f43fb8041007a0f4401f863f0896124c03a8077084e1a9426185cd08aa166c8088fe707b21f6c7fa459b807e18fc3fb87eb00ea01cc03b80791152177c9229166884f010401e83d107ee00fc31f87f70fd617f442d8451270e10d4213841b0b0a166a213c7eb0c7a21544298879204a3144213897f15da25ea2cdc04108a210d43fb885b270e01cc3f5863d003e01dc01e83d107ae186415c85e5007e18fc34280750036233445c869f0b32161c2cd89110af60f641ee8d7f1e7638d46f080cb008a1dbc0898e84917301cc31e801f00ee0ae401f89b31332239c45c84e505263ce2466c0730fd618f400f8077057200f446688ed1366266447388b909ca0a4c6c448ed8fd600f4020869f0b0e153c4888d9707b215ea466c7eb119a1a7c2c3854f122215ec1ec88ec922326e44c288cb133d23b60208fe4919b1fac30f89b31306266445c86c1047240623f5d4c90fd51ce631487388fd7247446688ed007a00fc42f82d30fd6228a476c8cd007e252416987eb85fe1faa466c01f007e2334a6488ed0c7e275c34f8d61112e25b2393c32d0e4d2336a64891c80d3182c03448978d6646c23f5c6b3007a00fc3f580a920b6229c42f896c8fd700f401f826710be231a200d063204a13dc20045ed911a209c20d437b8d660dea2b3c6c32389130630f8644884f275c6288982803f109c260884f003d130601f863f127d007e03a801b00821fac9c381130d4a109c2f68073003e00fc03b80790982263c4ef929d0b2a159c2c285a713fe17942f585f90c2641ec1ca861f119a225c4ba8335050a0a3c3228853204a46e44c489aa912f187c8869421111a209c4b286448983109c44b84c1007e18fa44bc7eb0d4a01049c384270bda24cc4ca888912223cdc44b8451086a264a488c7eb008224424cac7eb0082410c91689119346165448849338c0a01d400d80410fd64e1c08984270bda007c01f80790c3e24cc1968911253a169c2c2839512ca19144299025112e26524b2c03d007e010414c829b046608dc6bd8d6f1ad235f449dc399126f011c3b749338bda187c01f94210c7e2442213c427112e1faa213c9650fd617b402093870d4a269c499893b0d8213cc2288427086a24dc42789570d3e19924d3c9a700821fac35284510d2a535c48649a78bda1fac35284f7134e222c86d89af0d421fac352804122ee01043f59387131e17b436180410896124c8a949af80821d5427284510d2a10d4a6b8906934f01043f593871329268e4b6922f123925963f5889712ca1fac020938710ee40944cac5ed132a13fc27b897e9327264c4bf84ef12f5265641c85ec932713cc27c899492cb1fac3528041270e21dc81285ed007a24cc4b293851291259630f91b9131224da488c911245e25924c4c04122d9130626088b88fd71fdc3f5495b89de53da3f5d037007e18fc3f58585115226244ef859712b627fa4c4c7eb1152161401f863f131226cc2cb895b137926262f685df0fd5256e30591648bbf22a42c2803f0c7e1c8c01e8041270a177c4ad84e50b8226244c189d724f616344e949898b0a165c2c4898924f64c124adc9a30b2e2662454c585007e18fc03a803d008201e44ed93851d1627ac93d84c308951fae01e8041270a01dc03c803f0c7e173481b807500821fac05b8a090896403c26184e520aa269a3f5c03f00ee01e431f85cd0fd622a448e47eb807e3d4401e8da3206e1fac42d86b312511fae2f6861f0bfa1fac454c6b310b51fae2f687230fd64d6c11c84c111391fae275883f09c117b63f585ed1152256a3fbc03d00821fda4adc03d00821fdc42dc075008201e442d48a98d6624b242dc44b263e11422efc075008201e42ef844a909f00f4020861507ad17b644b87eb0bda40dc50787eb0082) (q (ReplayFast.packedGroup 6 0x26dc338814d0c02090c4fa8969080220d2152c00113ca102c00282a5117e18148d589d10486207c43e8314854b0004a6189e4848700e401d805d8d3e1552002c00113ca017401c803b17ce001202ec05d133a00044f2862d112a13944db860b28a64c9c45f836f065a25a448b897b14a9017600089e5132a530c45f4005988e2742000c5fd0c7a01744b48005133a090c45f8001122d090e01a8039065a084412187a50f52418c43f82a506cd017602e88eb245e245a02ec999111a002402e88bf219618dc4fa910f128501764cc887f0e2e1d04a8885fd132a212c4ce87a7103e017238bc5fd00121a7c4e889170c22481438d88bf11d61c5c42e884a9333002441389990d3e274430887170e3623aa4ccc8270f5220ec2fe803b001200e42aa89d10c221c6c475884b117e426c31b89f5244a17f499584c0909700d401c95168e2f18842fe8917215e48142c294f3117d017601c803b0e1e13942aa89b722822742002c9e50bfa001402e910711060c5202ec9e50bfa00d401c902711d6017445f821104861ea443f8315a39e1c5c4e884e5228226da02ec00921221c1c18a89f4800b225401c803b065a245c45f836b28a627444db84e5188d000644a836b13a2180401d80390d3e155441a854101621bf4002800100ba00d401b899d28c252bc4b4922b11d6084ca6189e50c42212c1e290550fde42ec1bf8d6a932b2254196896f12d1264e94c87990eee4fa24c7c1e50cb9006e00d89fc9313006c5f6455180361542337c01b0cdd060e00d81828a0f006c2834985803652024c1c01b298125fe00d95128843006c210497b803645a2112c01b04490e4600d83908833006c20c49798036518a212c01b08490dae00d836a92eb006ca0949718036456a4b7c01b23c511f600d847c92db006c836496780364c5225fc01b097d0dc600d837092cb006c8e848af803622ba4abc01b2301062e00d818a92a3006c82949498036433a49fc01b1ed124ce00d8f32925b006c8bf4929803645623a5c01b0e951f2600d87c89247006c888491d8036425a48cc01b211900ce00d8032810f006c04342a1806a08dc1504911846e08cc6af490d9b2608d47a144a189421d02483c01b0776446222cc62508b1180e3019518847f012c11f43678c0a0d9a148c0c50521010e064804291d3012c64e47a183ce1e822edc6c10bb5203634a880c8eb31a7c3ac45f58bea23a20a6c09b02991c6e385871a8fb3189c3ec490389f6486247fc69b17b11e6e34e879a91f303bc8d2466d87324f4a26cc0d918d90b6e13882da885f10bc26c443d887a19b247bc50f0ff1071619c81c48e430ce439048f38d662ea239fc60b0e7d22ce35988b291631acc45848f18c5a543a476c5fb28d5085635b82148eb31bf43ac47018e024942474c5eb2345230630e88c091cf1acca3348d588aa4b22466c6d5209d22a634e932090bf1adc879479b8d6e516a396c03b0f35199627786648e430864876456180360efc103917e847f034464741a18d9e4a02001c04d00a60fbc27588b910be000c28983f12862186c3168633047e23bc4c593050e5a222443c81a1207e28020d0c1a1239e46ac4ec41a18d82068438691ab1151068638791f5261623140d0896e847f013402988b910be0fbc001851328620fc430d823f0ac213ac80f888d10761c84401813d0296233481f8976919b40fc47a93eb12b11c862fe86bf079e0d7c98891ab100647d40a588bd0342259a2b0c85f047e000c029804d07de144c1f886330c36261c360903713e6200c8fa814b118606844b4423f80a601341f8863311721a6411f85610e4227ca2b0c69f2356275211fc66700a601341f784eb10be450c44688270f521a64001851307e2186ca1888b907aa027454091f5119a23d446885ff041e0a4c11f8645033e16142c3856113c1233634f880309d604f40a591ab0cd6199c47487cf12cd227631994b090e33b1470681651e51205e762816b1c1905d60af8ec4800746ac4668053009a0fc4319861b11720f3c1af94310e56415442f83ef09d610cc44e8455000605d447888e9038753dc7418f8c82eb10cc44e807100de1724937888d107605d44ea8f8d13dd05d6937888d104e43ac41d8433113a013435f81c302ea27720e1c5fb0b0e205c322825f1c1505d67c6906b1281000e038806f0b92014c028804d009e2694477930513b205d42c48fef1c163fec7bd8ec310e20e6c06381c90386047c00148cd80a601341f8863311720f3c1af94310e56217c1f784eb119a26fc47289bb0e5a223441d806d00d601bc0388433235622748b38f8d016d2336029804d07e218cc395905510be233485586bf086646ac44e806d00d601bc03888d509ca26944cd8215135123564f08a01042a282a469c4330956101242fc9cf11aa41544d888d309ca217a469d17b0c5a281c31d88f700d601bc8fa88d305720a4c7ce48d5809a014c1f78513119a28448fa91ab10064c2c46989e3027a4d4c4bc48cd809a014c45c903e918f014c02786cf095610cc24648b98bca0fc2454ca010eaa2762453c0ed02364bc2451c6790cfe123244ec053009e12ac367848c912f04ac09486e290bf40dc508485b8812466c1f7932925a9053600d822702990d9e108832d06ce473242ac3eb0bed0b6635982d8909f11cc90b47f787d6500a3f5c5af2185) (ReplayFast.packedGroup 6 0x311c0ab4c4b8902045a623c6950d66024c228835912e9298e6198a6298771acc4d393d7241930ce02881850302429c169907f0d121a546ed81f70af6021c33783ad2471298e7dd8a63051e2fa47318bdb05c23e02618c12f185b4ab40884bdb824a2f6a531c181255a044476549d78c16298a276c9d709d9309e1d884770266130a611c185010d2fe638387090a252fc61d0835125c52fb631d833c97d32fa45f681f303ca3d7a5f6cbe91ea607a47c34be983ce07d40f88f5697b33d840f28f8897a706448594ba9a5a60d8a5d2c12917a52e36099866e96f707b417c4b798cf21a1c2274b43849650fa592c027022d2bce0fc81d683171b040c54ae1892a240a406c2cd1019048617782e502421b8a3f1c6a90fc6057c0b18dbc8d532b843f186a895c3370c73281711da108d611a8de91ac608e46ee4add975e027a542c12522c524360f681f11e79152e2a587738ee62432540c369006529fe0618df493870bfc1a5462381be270a188c32d0422181431183108173050405c46e5826a03943724a7d885213ec269472784221c9a4e2c605138929ee108832d268529e6920910e94ef10cc254844e94db013400d4249849229ae0c981b494c307d401b8125276d2966093812b025a38a2527c0270179290609981fb0cde076c6ab942f0af528be01b92b8802b1d6c3f6801484e70644139855d2a6e221250ed1ff03fa26723f1c1610fc52846040950a941f371476681651ccd28260168027045527c64f885f693d700a44f541998332076a45ed1d5117a0e524ffc2bd161d27f636186bf0d822de24fac0d9010d1bfe4e886ff17e213ec60549f1833608ac4f5c027059d279602881fd010d278e82f91c293bf407c59f49db8422501a4ebc9d709de13cc59149d7965e13e459244ed968e2cec2768b2c8dff13f437f47fb9b221fec11982391b151fee3fd8d7e93a701fc04282b892233b8477786411df508d64888ddf046a35924e8c4f709ea13c45f4494b82f614aa45ec02f00620b3a43fce6b02ca372213eca8f03922c020d4c27d0bed06864a58a6113a2068443f8a4f148206a453f8335143a189c27e906f1116436c4e988bd229629aa4e9c8bd14d6124c253890314b1244e004891293a322f45358505035229fc43f8a4f03420cd450e86271482252c53084fd20de222c86d88bd14d629644818493081242a245ec8bd14c2252e21a887f23fa293a45ec87f149e06a453f8a410d8640dc53e929f027a1764517487f835229fc43f8a2f05fe1acc85382d30d120b1c21586f290ff29ec0548a4090df13dc8e1458189ee05044a5456d858e06da0d0c56d0b0229840d088bd1006052451782ff00d116067ee81a1117a1394535818710fe0d2a0d0ca41035229fc53d80a9149e06842c0471d95663ac20d0ca7b148206a453f80a9149e1c7453e869b034228ba2c0d30b14c115b681b8a7c835306a450e8841067241dc3688a7b14ee15b4a7a85c31fc115b62c2858d144629e20d4ca410b0213ac0d48a77039221bc53090dd14b210a42b68a4f13930af49118141139115b62b68a40939f4a4c758486f8a1e16020d4c6d1226e0cdc52781a906ee21bc7448a6090df290415e82130b0213ac43787d321b6437452c86c9218d06a65208a4f057a084c31886d10b0606fc7448a61035221ba2c0ca410b02125c53d4581a3f229dc4e88e9d149e16044e749d18db2453450e91f914ee072453c85c30b1a3e0490881df110a066416c8a2e939f094c53049cd9d924d447dc49c983621ef24c4c1f1232116068a68a1d1482072415e926b03531f4c3df922321ba29620d0c2c5254229740d492f7027a295445e89890e16160453d81a10606296452086c1293e29f494f8a6b27de12dc0bd844b02ba10661b784188b030b149508a5d110a4bdc09e8581293e29f22c0c6b709fa29541758031253e29ac394954b111620944e486e10dc629e42c284930b1a112c96b8a7706de4b0c2c049c9917a26243858227281d15b652c810d066e489c75844578d764394412926d0ada115c36f460f836e0bec30749b99372075a4dec9371d0d26e60fd81fd0de526dea3e888c9367061caa049b18406082416c49af8d2a40824d5ca2b065a2c4a4d3d55b0899268e25584a7016d267e07792f4933b0b6416381d6933303b48d24995806a032c490494389fa134a2a2c5450d461a5a48bc4ef0cce1ca4890881b250d23ae0fa927484ab07cc12a48bf92e2525a43fc4b71aaa0532333c4ef111e199c394485d8d9a169c35186f28ccf13bc44791c310ba199c361810890bb223c44084ef09ca4a12333c87f0cce4b7444784ef10b921fe43f88bf25ba13bc447901f15e625a49178b5690bb1ca441c86c110b922fe277888f0fae49ca43fc4ef111e49ba333d2dd09de223c945866710fe2eaa333c4ef111e4a2c44084e50ccd225636685b11af1199e39491211072199c2e78713175521fe277888f1071217686b8b7c90973b3c9be94ca8f4f07dca5447a58d0e483238bc29328f119c62ff884a8aab00e401d805d8c02017220cc0af010d0d9e35284b7062b1b2c37a418b89fe04348f9818a854b037c15c42438ede46620c5c4ff20dd053618383050316106429f400585fe54d2000c001206e27c2000c00113ca18b400482a5133a233c205860b000a22541e7837506d241a421a880313a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290631e8100940b14947cc46919bde3c2c0b28e9e86db18f41b645579dc23a7c0b68f9e86db068c1df86b30e2217342e5810102720db42288695086629742618559035a061c348436d83460efc38885cb0c6a173400492bf0aae29741b6868f140a50740ad41018d66429c16986951865001e52082ff020231c431e80071482111c09c83bf086645042614c7b8bfa17fc4684c7786824872638c0070c7a068a080c007148218f4906844702020b4431f41018c7a001c359810108a1290614d8a408d231a44343868d0c6a31c449193a9283a055263ac2e10ead0db6344868f0b9a172c1b6863518e24ea44ba4a41800e31dc520863d05a6080c1df8a55051e1acc62a8c7498f3047c7104c77a14e290431e800705a6080c34483bf051e1acc6118c7118eb171c2ae845098e70b8484a4c718c6a52c262acc2313f23152637cea71dca05ac6f944379dde10dc7924c23869e04dc6114c33a57e1142520c6b314821bd434490a694830a6c31e800724724afc1694a058d120ee4a58897506b20db486285828f83049497982f88f27369c71181651c290a7692d829c814f01fc03580a728b206b449141a3a41a112c34a8101a57e297202fc2c90d2a02ac4574007851e30cc0d18911000e017c3208e5901de04043bb87630f81017e6d18e6301de04043bb87630f263f4a003ca050c8230cc02f800706823f62502c05f01ba30cc0d1828f1222001c09a8e6301de04043bb87990fd22814520900101a63b2c63882010cde3fd41cd92e5126e3f9c0f283b718dd31c67e986b314ba3d4434a82332532269c637c91d174129065028c331cc6068c147891101de04043bb87e90f32017c06e8007026a013c6378c71148208049eb8b8d076e3fd49728fe694833f4c52e81d91ea20b1c119929914822e82638c39707360e8403a891d1fea3f9c1008477275e0764a174c6f98664002502cc331cc6068c147891101de04043bd881300be03740038135241a112c34a8a5d04020eb46379001201e402c7fa8ecb0a42049c1d38a0498df017c906843308724d621d6c053075a021a0d1c00700be04d4619815118de19040f98e591b3a3f240658237173e3af449b8add072e0e7c2cc808b1fd2068c70280531e92035c100808698df368c73180cb1fa608dc05287610eea4fa40808cf71d9510de0af8ebc80bf055c619908b086e017c63786411cb23ff4638851b1fd23ffc9d38ebd02ca0f9c7024c6fa0021494807405fa11631bc320805f1cb131be845805f1cc5317e0cc907f14b910de0ae81571866024c90692d7089610dc21c843318be4ebc6378641211639647f48c71806e07cc06781231a7931be6198e632116017c63785250a4e4012637cffb0a463fda62fc05118bd31b60228dba98d703b40874c69873e24da1adc35b08a1319e76581651c2531860b481651d8d317e4ba803303222972626ce2102ca36ba619c007051e30cc626815b18ba42bc2efc3bb01ca04d417f82fb27724ed400c808720aa053c01285df1eba06da62ecc4d02b6039409a9313241a112c34a8439076a297485782010032021c01281b71eba053a626c6b304b60eec1e490af0162114434a8a5d2542080401293d69867001c0ae80e114c60eec09c8bc70d2a42bc0588a5d25420804012808694c7057412dc3c90895001e5318641000e096c7d74bed8096320212dc007051e096c69389d58d66002452a90a70d121a541a486f3241a11449dc83c9078e415486e815b17da2f0a4b3c52f1056410c18c405f8246040c858805e8f8319041478d9d1f921e4c488429b8d2a429a12dd0a70d2a2f1a003ca6303e6313409281030ef21f3417c858d0b2e2f6c85386950d124ab4320828f0d661144003829b04b62f1c1e48c33215e0da41e393ad13aa259c0d0425b869e30c46198ebd05c23dda003ca630f82313485386950d6611440f9812502061de43e682f90b3e1ddc3b19193006e190412d89212036012c0038c5d178e0f246188c331ae23a3411b809e98bb429c62e8c3118663a4262ecc471e41316e13f91fe98a30eac9834c4d94c619043e090a70d2a1acc2288c5b189a314453186410f82429c34a86b308a2316c626815d186630c40f98e21023e393c6b68e3d046e0b8417894b70149316e85386950d6611440ad83c91cb1314606280cb1aba013404b8068989b05441e48e2a8f8304a4067817b14c607cc3e0825b189a055a12dc103126e1de42cf825a989b1904853869502f62f1c0bd815d012605946d6804d00d11f060bd8157214e1a5415d92ad0252033c0bd8a6303e604f4626803702062f6c3bb877923261f343c682f902fe1af42cf901b1242012c0228c5105d21f043c381790a36311c75a4c4da14e1a540bd8a630c8231345e38e1a989b429c34a92ad18a12f1e359815d07921142531ca63214e4ab434a8bc71e22392c06781230206464c3c6817f18a23a940b381651f6e37c41f08fad0a4a3eca5e3d0a714c6313462d811f03e21a54359815d08a2311c1e48bc7006e2f6c9f482e10eee3bfc7b8823f1ee92f1e7178e571cba14940f88e3b1c5e0b845e34c5b94c6055c531815d03e2298c62d812502061ddc01b90a70d2a1acc9068451188e4e3473f8eb7047e0f2475d4c4780a6311a62dd0a70d2a4ab470f8c518ebe4832626ca63214e1a2416980511bb641fc2bd8c4782ba) (ReplayFast.packedGroup 6 0x328c78e4ca59b1a368c3208d9c994740bc7764c9f993e391a650c53325a1327e73186411cb1327612f87a098bb374c62e816102be36e264dc20323c9326620c8c991b9605947374c9982c2057c6e04a0f941e32640b0815f1b6932666e7816b1ce5325e06c807882eb05d47944add9d7a396456e8d9c935f26bc770417582ea3bd22a2c087276a171c01282cf0a8932162d9808698fb422c7854c6380123212630cc6118f91cb606981250e59066683f819905b115b62b690a695032a04631456d8ada0b4a4bac975214d325673f8f2b02da3b4a4c7c0ef131d31b60238c6c99270b1c16c4c8f82720c22646c2d31a0a54da645c08525bd3226a1d9490990f42ec33e45f3840e06aa127c129216906e601481b8848f091c12785f68bcf179c2f9825685371794a7541a383460a6a642c44507a12d262fd869d26364d2a00cd3b5003118e631c82868bc718f42f185971691318e019892306b9314e9c681569887318c9d54bd797ae314c6214c8399060a4c0d085971465320e54b859715391d361df874c8b3304e4003859898db012c636429b8536385c08f8e2881030efc2e694230102042a640c0fb214531f670781671b7d31c6638815f02c63b1a638ce6d02ce3bda085c3b10215310609c859989860214184458f8b32167c2c78c408d271a0434945578aae08aa21cc439086a539262ecdc702ca39a2628c1691b61313606883a9232130ee01d80d118752f1e0238bc694ff034453f47f9a1761fe20d1c1230345311ea0e803298770e848c849eb83da1f022a7c1f10f810e964f5814e86cb00e42a783a506c91a1602f868498670d649804bc7809601247474a4180a207e404341ef9482392c0f78e32948307b40fa8e3693eb0f9c7ca49d59bde3b840b58e9e935f3c2c0af8e9e92cf149c6324491a3fe124493e47939bfe3c740b28eb08037006c3c9492d824a049c7d8489d819a03047024767806e4aea324c1f518a115e652c85788bbf00a42abc02d029d12461638a5c885703444d743ed83ce1f0214dc1250246046c73a40198032053a0d7cd9d273a38120d5c04d13e9029e3b8805f8ed24aa200dc01b02c2057c6d2401b9c2e05ac6d44007800e006c053920d01621a54219815d02b62974853910303560d1402f8c46814f006c03380a7020a0024003849305360fdc1dd81af02f606040c3818527a219bc536808700320144058922b02b604f41f691271eba177c10685f1284a1344853857f09d60aec4b3808722ce24f447288c113750fb61a28a55214e0b4c0a7868f2a6e0f7c41f429b8036029c0d792e9030a061c0c080670d660d140588a55214e4ab40ad86890d2a1bcc4d384c3003224b40a793f1000506be903801a80cf06bc17d82d280bf013424889228037029c033876707da10ac14d8181009a275400d805f02b50fb6033876701ae124405e922f07da4c4c90686950872429c0a7855687db019c3b380d7092202f4917863d1866060402680a7000e1acc1f6815b0f76391c6c68649010e269c21c94168c93061c04281e105f6192495686d9029e415496846498f823e1c7c186491d2d0fb606b8491017a18ec0c38181009a054402f8069100619bc0438c3b07da0d0425486870e6a144a17ac2e105e9192606686488ecf019c053889d02b61d9c21589d50537483462e829a93ab10ac85785df214e1a3c4ea442b868a2f1c215476780ce2274003863d186631c49068433255e3134520876698e3056c003938d189a29047234c4d800e3632619c185030e1acc1a28bc7214e0ae43448695108248344d3800312591d9e6198e411c7e390c6d583a70a421d9c9e14c479c8e29046c64c33818203346f54a4194821d843ba93e91d3d2f1e0ff820505a529069e18dee8aaf0d140c380072626483496b8433255e31dc2898556913b019c02f80a70856001c842406780ce0572263c4c709cd019e02f8066802b0e7c00a44199daa37640b58e8080bf01bc02f841880cf019c0ae464ba3aa0fc2324c3a9126d111e70281651d79068e094811d1c31040602680d5010d019e05386b308560bf4033804d01aa192c04390af2542269c016843526fa48bca72406782021924053842b000e227434886490202029c215889d05fa0bfc31e862301be0cfc12e866f0346019c2238f1c935f030c70244479fba14947ec406780ae02dc4838037088e3a046ec8f2f1e4a3c8c08d859f0b4216340638066920f313471841a3978e241c34a81a2913b0bf417f8157184e4a249d38433178e0fba324c0a702ae10ac08080072a9612d425c92890c920b440d1808701be0354348464994ba1924325c04d00bd192608084b90d66297434a84510792552c0ab9289014e10ac003869114ba311c31e94310c45111e091810323261e340bf80d11fb110ae16990a7058e42bc0db4101a41a1a54080841985f6429a080c0a7241a1a54225815d020210640d1c025215e4a82080d20d0d2a0bf485340a78c7a029c08080b102ba068c37783bf097a492416982030b8e06144f289190c664be20d1c9af2419040605386b305fe40841698695058e11442ae842a814f18f405381a30202111c356926106d61a2444e45cf877e130a1b6c64b0b9e1922053ca4106da001c31e82fd03460efc6198695087210cc52e81130986061c0ab815d0c46029c6ad86909867068c22386b32369)) (q (ReplayFast.packedGroup 6 0x1bc265fc19303fe494a65ec21b006532ee79490070a3a4032271c4351082138a65ccfdb0a463c724b9c9731e4e14847924cb7996e3cb42919008996f145c28d8f26990332045e44c7f8c5a102c63f8d8498571adc82e4bc198562f040548b889903320461e4b8b986e2f140548b8a996336bc12f8e3c99573b047048ef299433ae4765856b1d29311e7f990110ad63dfa10bc5df042e03cc6234c978e5222248218879162a2d141888a2c992b370412f8e94990f0efc1dd866281030edc0404c8181522e3a63fd40507e131c67f893091ef931b6163822b22150d565dd8ad506aa2e0a180c301010d14ae29588310ccd31ae30081a098cf013464b4c63871a00ca630c27704de160a40ac5fd1029317613582770bed31466ff8eb102d63bb243fc0a915511f8e1c989c087230e449cc46a98fc61aa443f816718a127c666b815f198d1a3e34789f089b7136c03cc0792051315634d90e28943187c2504c39a2ae485a2bcc1230af11f8e09e87e296f704945bd458189ca160238bc5ff0e2d2fa61cc92e4852307941484bc38a12523a5b7c11b18d52bde310931c92f7182c4bd48b38d7222ca457c695115d0956069825493071b544c142258e1208924bfc6d512fd2b767808e9502ca379a507ccb11fb127ae78181251c4d26f606780d11f2d26be2f783f4931f4c040cb92c292a3033463f48bd9ffe4b3c7cf484d94ea0a4c57248419006144a1acd2b306b219f23fcd4990aa51cce029803312460d6422846ed8d5e46d2375c84d21be1302142c5e50bd60a122f3c14b0a2516f636087252212119a18ec31d0679163e0ff80e88ae74c3432341bd8bf617fc0d040e98ada06f2051c0a301d2057c0b18ec881473b54740816d1e5900ae17f834e8017485c2b9802b01be002c8fc858f217101e60b481671b8100ae2b9800b005616f485c402b801615cc051802b23f218f429e92e100f245349be458f8b1e16f61e4867c8b1f321c9ca4573801600ac33b802b0b1e028c005914d051615ca050c0c90141163e00591f90c6e1ccc3fc867c8057002c8a680a323f200aa2b9cd5b02a900ae31b93b925b2035c05e802b16dd15166308dd689b73a0479681711bb112160d48ab4888f31c464a43d1819603347cc43a58c823eba143c1ed03ce3cd207ec0fd1ee506e609181291c9903a673781671df1028e005849681030eec1e8401b98723c62005c01b0016028c074850919164df4284850f01aa0f8402687070c7a46ac004808102a242440dc8007191e0d3a0ecca6b0bed06e665582b90696263c9078c8f076e53942ef9255036e0762074c5090146002c31e828b191603a41dd93b90792130c31b867d027202c40dc873481d303a4398800b19160a2c051863d07e20ec40858ca1027202c40dcccab069d03a6005801b274e32dc1db8ca10f25028e00580a327720572051c00b02ba32841db83d08127319c797400b8a12002a03ccc7d18ce1a44320841880171b2c00d870700f2002c31b850f0e6a028c37680090125028e00d80790016054431e850f0d9618dc1e587071e820d3c57b86a51785024e1e592c7063e2f0a044c0c30192359a005c50f00361b2c03c86a501261bbc1dd921d066e001c005907728321c1c00480fb029e00a404489b901d24ccc35086d9014627aa07ec2e11d71028e2a58a3501fa3d340518d9e81d3008437785bd1845024e35286cb0de6487c1a0815c80171a9403c86cb00361c1c04980e90016186431b850f1e822f0a074c6ef20ee12f435283bb0d961c1c31e83490e620cdc00382510bce0d3c10180e501d2136c62a40e981f62f0c0a780070c2606e2049c6a50d96006c38386f305fe0c1490e8341067e0cdc4a8825101f64ecc21c869680f3006c07484bd02a2024c37586ef077e1b2c383863d050e0cdc1a780df040e01e4003843913f21512143c1510dde0d2a074c6cb00361c1c90f833718c6143c07c80070749024e36586a50de603a400d80930e0e487c19b833f225e03ec2b940e98d4a0a1c28786cb0de60c1400d8707243a18dc19b833f088e44bc64080e8888f1bcc09c866f07e20e04851912f01f510662238f2486cb38146ce808b15b90a1e90f86cb0d4a0d04379401b8a12006a13ecf131d020b847804249832e075a0d1c11b024a3a9a00dc7070c7a18dc003815b015602c4057827d19164a4490b8c8f050e4ee41ec83e107920f2c00481a318da19f42fb921d108208ac1248cab032e18fc2c1808117d2006c62e8a0f083227dc067858f06ca26f2143d21704fa0a1c3978ca70d0e19e44d38ca0850f18f413e91ab0102485c645815b015e02c431b921d108232ac9be89af07e20ec4650427d82b602bc00386370e0e1b2c35284bb097a4874948907726fa485c45e83f102ae41dc94886a50d961b6405780b10156200c81b870718ee0d0c00486f3258e2794115858303260a1c4ea89eb090a09f451a8293153d09f607e832d04fa25a245ec0530cde22f43b79172908b04344224cb7a8f619f439a4cb58c32095a659cecb1d3e190475e4cb18c823f82656c2e11f4d27ae79a8e3d13d63d8262acc550a89263e1a6834b01be25c2242cef51d8a3e747da8e5f131e3df2143cdf91d5605ac773419b890a0b3c0cd828699570ce415c4ca98852525240bc8171de901e606f8078935f31f4488815f086e26bc3208eca994f) (q (ReplayFast.packedGroup 6 0x12e40c495409a97001c509496b92d6200a65ec21f197935261e385f69a831a6c8ba4d3f82c2384269ec34b07020d3a69dd1ff05b1348669080a298f331e427e84ff17c934e67ef8f1d02ce3ac2631c33522661d249048143028e318c4064d37a20225a269ac13d102934ce367896511e534b68808b589a5716142c691ec9a4b2a94a6a8aac9a4704346504d219ab6136a68fc2b3069d3476a6d84da97b30cfc82241958c760652004c00917b11936004864c8c9f00243274cef801233ba5adc00916b533de0048cf683b300240ec446d801211b225fc009097d1946004865084b7002412d4c7f801231fa123c009048d31b60048c6c842f002410b4c5d8012317268dc00925f91a3e004868e890b002424247d180121f42619c009186506a600481a884e7002413947f780121fda68bc00928fd215600488548e37002438d48e18012238268ac00928390cce0048332919f00244674d1380125152688c009281d23ce00488f284db002413640fb801203ea13cc00904f1343e004936c9a1b002497d4d0b80124c02222c0090889341e00492c6956b002455a48678012219a682c009219511ae004846a8bef00242fb469780121a5a47fc8ff04cd33460e48adc98f3306c27d8bfc95fb2bf460e4b83a6c2223232fc6070cbd23fe60d8b8301522eea22bc69b2a2221f441286fd0c3a163422b88fe902b13f440a4afd97c22ffc5d5921515f92c6658181c91665263e3408b1891cf13cc87a48af810a22ba430c86111cd22fe1758c788d1702744c742f5823e0bd223ac6b708e916c609685b08c6b04ac66841d58c6a0752122c2450d15048635e8120915f01bc45f460f8c1e06ea213c67f084d0b2616488ae8e4f181439342f583ce0bd24cfc1ed133d25c607383bb12e1340e09c8a6c9a03120408a4cff816e26d42c489ba93f710d489189fa99fb4ce46784cfba5824b4ca234cf78c1618b41f094050cc119567ec85271fb5193e3278654992710dc1d3931897f3047c0948e8096b72fe488548638b86218c2e68919077a270232dc60716b517ae15b85f10bd624a42db865b076a539a115d325192608aa67ac92308992f6638485f6937b26f45ec4cad9ede32b47584cf39f9e3f342908fc899e3198c973866099df4e1485d8c7e84af0944a8a825699db07a45f6430984121734041830888eb1af423a4c79834631e201dc0370076394a60fc089131e35da148c1e504be0a440e6879f8f3e1eda5d1d1a91f2129662f591a690e715d460f46b98866114223ac6b9174511b623a846c89c321cc2ba84e08af315e452c8cec87231b541c84ced9e1e16c609281291c5912ce2d89476896312cc2588086990b28dc51684ef145516c62d88c8495cf02dc5a38b0501522c524a9c58d0b2e2b9a435c95304cd076699982030c2207622ebd0a10a9221ac2e985d69297124c4a54bd78b0a2f5a674c20f21f1339685781a08ff317ec3fc4ce385260682670c03107292f5e8578bd699bf1a949314cdd8d36544220ec41d0c160f52624c2110426287a5a4c59716912f5e5eb8c4883a71b342d981d3275907560ea85b328ed13e627c924499b71a6c36f4cd9929200aa66acb0d01522d823f5c08712521faa3fec7fd2905115ea5182df08ad2b7e3088ade897f253c25f88f2992f1ff43214b198d121bd256fc3750d5e51c222ecfcd1d5611747e84a858b0a288a14ec1f10539067611382cb03391a1625e84bb12ad0116022868494ff1acc8538a638d121bca507ca0f1f210d6e58c90bb06b51ac635895308f6b022c3da49bd83ce07c47ac498f811203046ec490b83e20314542487387664e4c4f245578136155a3f2cdfb1d5a05ac77445b9840603a22dbc5b90b6e021a345c19316b5194632b86512809192e31685ab0c95179e6fe8eeb02d63aba2d7d2f7064e08a454044ed87722792257c275067910e61559426823343c481b811902ad08866fe8eaf02ca3c6a08cc22102ba051c0a1870b0232112c1e480af06de0f341b48033044e4c049ca422184421acc21c4221895e13b4531920708721a9411044af907e046608c85e70f92144a08cc1190d5610e223ec2bb214d046628984e312de0464531920715664c4c0f78fcb1e2e3aa47de8df702560cf41f083e7070209fc4de8fc71f863e2c7b2817f074e117c0f287f10f21046608c8840875b1a6ca28425b878e1a2a08cc11902b9088605b8c97168d046608c851283df2d1458a832d14590466384825b0bce298c989843908964b5c66586af016e046411091f5015e0f341b4836f08fa2b7c6ad926528764364311898f14b212bc215817f0f1a1e3c8c981031caa39340f7890b11d108867fc8f271cb60344632411994c6332c05b85e725ae112c9898709098a096c275863d0c5a02c405783cd28fe0da4273847d10461f9411081970fe61e346ad85f507fa21cc9d785af075a046466a8f1514fe05fa66acc2f192f1adc64b4cd38496163a668c129023a3a8a667d0071d8a117c7f8443988721132206c40d080e1dba666c3b507ad332e21a84048bdb17b48e1486380fe218a664d551148d298e531897292d7086c4b5847c8c9304b432449fd93fa1ca2662c1bf24450ebe1da83af06b931ae3028c6a99771a6c94149fb886a11324b9c97313f532de65b8cba844308848964cc3a08621e4188430186060c02660c67f0d0e) (ReplayFast.packedGroup 6 0xba4287864f0aae3264504811685d31b44315858323f20c8c2868481072908bea9890dd005a47e4368862b0646045c287839481fb00f415b8339068603f417185091a42485c29d40fd807a0acc19f8339066e0d0c86e80fd21ba15a483e803d056e0acc117833f06720cdc1a18457039218947808f610a92083c57787b121ca360c36e8f79242e2b7474a838105d115265258a27021a218474a44579576285c55b860503662ae454285488367143c82c8ab31a4103f65618a5117660724312820f15de1ec43df925d0576429c58e403d845e0cfc19c833706860a3c01e907d12d203f40d986c7086e07245618ac10b1a17f430e864510ae14ec41289aa886f3c047bf816302d23b6c69e8de683670a3c0d990dd086e2b045d881c909ea3dfa21bc00b196d06ce5e280b7157617f418d40fda1ba0cdc117834306720cfc01e907d0366274c284880514220454261827d0c6a03f41c0937d07c20f9c0d584372632324c2d68bc703c2149c4b0919081fb25a407e8456836714241a1833706720cfc117803d20fa1cc439781b3056225a438390dd0ade0e0405e87f707ce009c30981170b8609f4650810d02be2adc0e48eda8adf25a422b884f022a2acc08b8083005e2014961856f2181115e56e827d083207245618abb15822adc29284568adf37b44fb856b03923eac36e8ac2836725a438393d507c203f4427857907b2437442790c1156637b44fb81e90ad607241d582471c0601146cd40fd92d20f649b38add012615ac07e403d86860cdc19c833f23f218c43688323007a1e04a489531005a312c64c8e890bbd00f61a1833706720cfc11781b30da218c48fc8323007a274c50894190ade15dca988a83005a044464c80090bbd15de368863123f21c342c18d010a12042c00d936715ba09f420c81ef05c2149c75f456f8c2250ea01ec20706721b4431891f906460ac401e861327c2526c48c88b8807b0ce401e91c88a8b11bc005403d8c621c1c01e9443043617da0d9c2d3088e524436886310b060ecca1d82070366156415286310e0e054c68a822b0bed111e0fc85ee86371ff4835422f866e0c6c369872f0cf20ce41a18447056e08bc58f88611a41111e19b831b0da225a483e872f067e0ce41a185770af641cc2e184471d1615bc5e64447888e34f42a2457b851e2f845628bdd19a2163405988868aef0c6c369834308b115be2c68587179d0c6e18d834302ae158e86e8ab288b32acc0ab431b866e0c6c1c4d03717c10c6e19b8339063625a422c83890ac50e2ea2186b1071632221c4d07323f218c4191856f010602141c488630af515be8398707287643fca488a830c2a15da2b1cbdd21ba002c5da810d23ba4cd45e4445986860cdc19c831b12d247e431883231d120e5664c82b30e0e177c2ab86b10c9e5242191c0d9017a0f9c014937086370ce419b83430ad20c6c5628ac320e62af42c492dd1582170c049838121ba158c55b800b1576125498c431b839215a483e8343051e33440598381110e42e42c283e71e023284174c15f1db5041619c83370686013c026805113f204144b488dd19a224c2082c33f06720d0c18d810505d21a844ac832d11f622943538d1f15922532174c9f9020a2514026804f00de01c44aa82e912b241cc2e489410b12024a174c955128a01340278071065a229468f894d100a1634049410593f201c4147832305d20cb41ca821308b227bc49388c91a3e099c40288c1020a277222cc56f056611622b7c051009a013c66888c288b301ac028804d009e01bc03882b9100a1164668891a88b3084c0288105000e27a44ec81c90b12116477f8161230d0ba6035806f0ba20ba42b788f48ba301ac03789f30adf1aac117927f05710ba610982bd0d8e07243128aef0f621ebc3df904305d239e4028804d0add0c8e15e89f900a20134350832313e623d436381c90c4a084c57787b10f5e1efc82182e91cf215be2e8816b1b990c8e1968323072b236444c8d1f000e23ba191c32d0d96084c19186c70392189457787b121ca15bc2c28ede864727e448d88c30d4e347c56489e88637013c1a1804d00350b3e8b58947125100c69b1862b064641d4383839523aa17dc017803106360b3a578cf311a3526ae2498cda8f5726ac59c423d8c0a151c3d5823c95df46f41a74aeb809e46ba56bcd0d022d2b4e0038a94959b18dc7a049138816182c9b1891318fe4b3428590ba9593437400549e78e12344a4cec6a30d9e169c864846f0de1254e1ba86fa90b7407c98246618d9e1a942198696884b109449486608be33bc40b08e068bdf47fc4ce45e5868a1e4a2a3c605239914de532800b14d1118e231854689f3001c54743f38812216c1f989e7213a17bc2f88c3328f5107620e8e8b15de165c578446383124504834840926fa2f0c23185e50bde17c4a3d863306de0da429b84eb0a0a061c29f8493096e170c4a984f91e5e384c0b08efb02ca4e6c76545378812216c29b84a71a15118e9be8bc3030e41a4204937d07e20ddc9b5850509d606248a0853f092612dc4a9846315d2001c54b44639592118c1338acd0c3e10a40c58ab088c71adc9228acb0852118c08490db111620e2564cafb000e2a824a9cad315aa2b5c9228ada89f310747458af515de2bc427c8ac8883b2bac4a98ae883131074305862d0e5646ec8c280df27da)))) (q (q (ReplayFast.packedGroup 6 0xb3e77082cf0ee21fb40178f9901ca04bc027808706d63e4c1c593a308aa11dc3368f948717112c1b5c02f1f320f240ad42cfa562391a017cf911c8e05ec41b8f890f763b8447c9293005e11cc7cd877b102612047ca839d08aa049424f85211f3900be0278f91025e391c0bd88371f121eec77088f90ef21f34088802f004e25d49498125059e3e7c0b78def01ae02f40e3827f18c6408c4de82f90db22b9c27b84f116750d9e0fa8bec859f061c167432387fe52ec07f431b82a23632167cf0b00f705ec03d86911d3e059c7cf83e11f320b5c18d82cf1f3a28140bf94ef0f210b5e1cd89f480f701ec7cf816902c637bc770817b01e643a469e407b80f605ec874834e80f70b5c7cd802701d603cc77081611bde3e4418d83e107ce3e647ca852700960c8c9a881151c8e3e6c03d80bd04fe26f49d043239f360e9c72380eb08aa465216bc84f05ad0c6e06883e11f310b5e0998f9f02c62e7c77042cf8246391a0d7c89d26fe06ba163c1e70ecd087610e92091eba0d0c903421d843a02c418992a28493083c1498af6847b18842c68c9720d506c631991010bee350c124419189fa05ca039c6c700e5048625586f6820b41fc0c88d57296502761df8711010d01ce31281c9292500f66f382e11b81007e284853a8003027401e8105067e0ce41a1872300021b2c350836723321a948b58947059e0c5463389490016312424b8e8909d6007c039853714b629bc21484e5229101ce1968120803f0af45438bfb15f23064ab286c9021a10a400f4001a1ba08f481b8253000200f404e82bd06720cdc1a18707051e050403981b1159e2fbc5ff926b0faa42fc163800b17f60acc688855702ad0b1e31b8cb712e61cbc1ec840b17f61884a8390e124362fda0d8c141057a1b2408684fb085206c43c187bd100205cc1728903058e02dc2918afc858f10a427d86db092a52545714073813a0ce41a1850900e60ba499a853b15f22fec627907d242e043427d924e848306c4400423da06e094c00083370a8a2ce20d9c4b9096a24a2000c001068606cc9f884588367000419f83430366416469e84da8367143c000c03d067e1c1c00081b3065a090431b823d166a3234532423d86860ce401e809d000206cc196863721ba08f414785fd05d2002c0038b3716462cbc18d810d092a13d48ee8b3320123c9c55986d1064617c2120c33705661514515423d9526286c00382b315a906ce86e833906863c6409083811dce057c75580d9164a02f2090cf1928d208f2000c1b3007a0504386809d057a041419f833706861c1c000862b048202dc34d82c71dce34f409042c7856615140f74241868601ca11ecee71566006a10bc32d142504868d68ee7003617e410b400183660cfc19c8337068600040908457153504861748ad2800300f40a0809d057a0d0c14782131cf21f543e990bf104e1efc412823d0bfa18849fe826521c2191432380b5037e07040e4858507525244000812105d202da090c69b02421ffa11ec03d013a0af413386bd0d3608f486e8beb09f632a211ec3430a1219da0d9c03d013a041419f8339068613942788719036603f411e86bd0d36135c214824121ba2a42120c007214e287c56582d3058e0dac0cf838b15d2107450c423d84ce001c54e40fd89e2139415e821301f906ce159803d09e2139438c809d057a0ce40d985c5144203f68a4866901f906ce159803d013a0af427884e50e320ce419b869b01fa151450940fd89e213940a090331cf221dc3eb87131036174c818409d807a041419f8339051e06cc12980fd013a0904159823d09ca13c40a08719142a2914819869b10ee1c4c51285d309aa2074883847d24d508f65538b85147a084c34d832d0a8e08f45818877033e418c16c82bb236d09060848241000e2c0a120c4e509e2050438c82d72066090443b8cdd14890b5e2728ab10d36544443b90dd224a210c5524241a06621dca8887550d362e5c1b58b0a813b094c0d9803d06720d0c14782d7056601cc5bf8aa9147e0504109832d0c0a21643ea87a904820274a6542d782120b5c084834305d10e56686875e81fb041419f80fd072a042216bc007160906ce19c834305ae152428682b70365152616b92dd066e2c342a2c33f0686115e95694e485af0cfc08482d7072b1b2c1ca42d782120d0c16b82e9a1ba142417442d785ae110681b8b8e85af0d0c19f803d02124374005903717562df424a84f520123c9c2878b8702823bc469e8ab31c0e05948ee403d867e0ce419b8343051e00f4551845716d611045ba86a120e62dcc5b692dd16e218842fd85970c8a215c41282d721ba2d9a220c4570a8a2dac22081571a7a158c438444189ca11045b4454596d62a8c1478b710c4215245b9854509ca094c5b4454598aa3ed42c2858d0dba25a480391f90a8a1e022a4c6cb16d615247448b688a9313940ab8d3d10e24664559445780e608bc5b842e9801614ea117c007160101ce20985090a7900f619f8337007a08bc03990dd16361b2c1744395a1ba0ba60058bb880e700f43658105067e0d0c35986a70de60efc039916b19b101ce01e833f0d961acc37986a7045e0ce42c28337214e01cc15d885d12d243740058ac1108a2ec2117c105007a0cfc07ec6cb059d00f619f8339066e0d0c383803d0c560acc07e896923f21b44191822f2922) (ReplayFast.packedGroup 6 0x49ec25586d50c6652c41df910103fa021c20b8a6d24f226bc23ec6af036d09ee346867f24f64404319949b0c220fd42fb827b036108ae52a822a88a71614090441d865a03c21cac00706260e521e8c69d000e2d3a1cad0af03b218fa199c83f0e1251848fa896b04b50a2627890328063182c35286cb0e0e102c0188c7e844b28941968b0c82b3114c00fc159003e41a459b415985122a741128267003e2cdc1ca8b1d02b253fc5b1861f0e4e28cc10c8332851308941338621003e2cdc1448a3304a641545b18b290d821d0c00f8b3723ea0fdc13385fd124e22344138647051e25ac8934289803e2cdc1ca8b1d138a094c5b14225803e2cdc1448b63016e0e5458e8159124e13dc1e88a9d0c5e279c51990a5027a08921e8c395163a007c59b828916c6249c4e2850714650a26315855f16162ca41448a9d0bc20f42144c15905110f461ca8b1d057a39e43e987bf1d1249743688b54838f0af436187ce803f0f445b18395163a007c54e81c706722c2c5948141021a1c74776401f803e0e5458e80fd1615007e1ca8b1d04260f445b18b0b072a2c740a080b7280e1f4c86d8187091e007a1e8c395163a0f442c080b687a30f4454e8395163a48aca9c8a3304ce187c39343d1872a2c744e2841c872b0e5480a83d0872b0f44493896f166e11f45b184fd072a222c86d85150946123c58544a382b20f4481f8b6108fa2d8c493896f166e13f41ca818904ce187c0c3821d146618144468827028e14fc3a583f70e92191c1498a9c891f124c4d18903165111f653883d187a22a7423e920f16c511f688b80b716c20f4454e848f22662cdc09e84ef09ca44741ca43d1924e0f444b78b3687a3097405b83d116c60cdc89b920916162d540ef922087a3189c1e88b6109de4484444887909ca44743aa813d169a087497b8ade88af1d5456f8b4c88a740dc5b0441da8a628ca1e8c159207d0e5641c8b0a86c704a4067898886a313d489e43239e263b940b18fb8863707c40fa864485af195478e42d1813221520dbc39508f2485a0d7c4ab001503c686691cc81131a9425d89a70896330452b9400808737e40218dd90112054416b8df3009e0d0462840899ace36bc078804f1b8201446f38daf0112378c0218dd905ae37cc012806f27d21ddc3b181af036e08b405280cb210906be6d7804f1b824fa43bb80511bce02246f182d71be6046c0218dd900a6380c02b855d1c2607a41cf8995210903c66b380431bb20b5c6f980f1046e4212078c0531c0638040278dc11ace4fa43b887770fda1d8c0d780f119f6381a078c0531c060d441cc804f1b820b5c6f980511bce01b429a837d273e03c470940898472264a03dc54d175203fa021c17b02ba010c03d8de30f6601bc01281b500a2379c125802f03ca033c6d7804f1b82014c701808912763802044c0531c06013c6e0855d18d2384a03dc04f1b8204740298e0300a2379c01c81e300f638040448daf27d21ddc1e4823f1c0902260288de7009e37046b38239132636ba03dcdaf009e370402988a71c05010e0298e03009e37046d78043011210ac1e488a71c01010e0278dc11b5e4fa43bb87e90ec6464c01b811d02f60b5c6f980531c0601446f3802500ae33b4709831b1bc60b44191875103ca00bc1b18e0100f601446f381e5005e0b5c6f980531c06009403781b7252e08b46b381af008650f43778e0686c7157494b815c8647014c701806d00de32441cc839b073a38047028e070aba1b9c222431b809e37046d793e90eee1e6401b811d00a6380c0288de700ae078c603823f1242359c70283990792380217ad3e92556114a16bc051009e370401e82f505ae36ba17ac04f1b820bd4191877706350c8e0298e031c0a0e6c028804f007a224c6e084611c22117c7038de703ce047c02b823f12423764299893d07f610ec4a642f580a2013c6e080531c061184708845f1c0e11546f3806d0a62249436c82f50f8e464c18dd3e91b5d0b5e3bf8b6e81e3115422f8e070dde2492021c1e1008607946f9802f077a039c03a833f0f25010e1ce81e700ae1a2c6ec8123006a010c3a8407b8a9a0d8a02dc3a7025a1d4a017c07b1e1600bc16789d51d3e3b847c883411f1203c4723805b1b1a4df413f8f59137a197202dce4700f63c2c01782cf1d3e3b847c883411f1203c44cc877705ae060402d92f485af01ec785802f059e275474f8ee11f220d047c4816d1f3e0b847ac827f07c247fc7cc83d11e7a0b5c962405b9c8e01ec785802f059e275474f8ee11f220d047c489990eee1d8c06b804d03c226f448681f500b6021c13f8fa1045a4e2c2d485b8859f3e7403d8f0b005e3a7c1678f9f02e237bc72380ed1f220d047c4936f04fe3d64170811f01fe1dc43bd877d0fc22dbc27a84fb09cd0b3e03d8f0b005e3a7c18d8f95059e3e7420e8def009a035c0a883e11b1a3e641e8839b1c8e046c19192f1126e14847c981e11f3604dc9e3441d9c8e01ec785802f1d3e42147c4811f059e03fc3bb81510ec64f0c6c642cf80f60b3c785431b80f63c2c167807b1e160c6c1f38def1c8e01ec785802f1d3e046c9e2438ba7be26621b5c3b310e615d467042cf805e3a7c0768e46805f04bc5cf8e47005e0494167402f805e0b3e7c483411f2100be7238ee101de00bc7cc82eb059e0e5c1dd83bd1f36475c25184552525)) (q (ReplayFast.packedGroup 6 0x1bc03889030926010c19a8977003213946554043804200940d787230a2601e401186a111ea139426b4025804a24f40d78021004a260427f80230a6e26ec401814b12c6407c4449043027a1a842bb8051009a071ca0388e5041a18ec62b4025835e010c0a78003004614dc21a840b036a223441d80250d4a0bfc00384510dda0b4c4ec835f033e0172012c1af0006008c29b814f0086102c0da888d104e009421d891f0bfa008c001853707ee246c2658914836b13cc3918f5b10b5010e01185370d4227cc0a78709100604f40a5804312ed014e2fd84ca80871a840d7804f0086140c4ac93ef021a148c75f4043809a010c0d784f3203e223c41888892086222c86d86c10d42000c1fb805300a2013c249852f02f6059456e8eb9194211942b586ef0cea1f6418c88f5041a175410888a10c9a17b4462414f907e06bc0108023000614dc4c384eb07be407c4449043100606bc01086a113220144026813d0296257485288ab126a434c46f82a32a7d008e010800300da2494011814f262624120a7c1af0042008c4c686b7206e264434d89810e46000c1fb897d09de13948f8903b0a5a04f40bd85130ac5008e01180798e56243c00389be8047008c03c8023206e282c0d786c1004201b423089a90cca1a7c36289dc80f300840368003124a4c4c0ac4023804201b4001892500a601440378071092a008c41f931307be1cac8e385cd0afe430448d4023892a06bc27986c100060fdc0118529105240943944023804612540d784f3004201b4001892500d601bc038872b134a351c473924507be0e544cd40238006139481b840b092a06bc279802100da000c4928a011a8e239c92283df072a2782010c14f107e08f403c9037139606bc4d684ef118e08f403c90371396014c027814f0912124c0d7800307ee01440118021004a01349cc83910d1215bc3a488f50a8a06d474981651bc908f6027814f009a061c26d4079829e123c0a7883f035e142403c81af047a20e449e423d80f2014c027814f0912124c0d78023004200944458825118e10cc4d183910d6e1a6c66d83e919fd01e63868053009e053c2448493035e000c1fb8051009a13dc395910107ea186c11e86bf0abe15e403c93f4847b06bc27b872300060fdc18689a109ca278a0a7c72b029d06d6297904123d5053e0a79037000601ac012806f07be0c8434086b309a234143a481b5057208f416781510a962342167c14f00060f7c035818709a2341403783210d021d2415c80250d6606d482a823d02a20b3c2a588ad09ca22d2268c053009e0c8445186b3035e134446385488643053c0c39055206e0c842ba8579000e243c0a78187206e06bc0019055064213ac2ba85792386223c418843302f60fdc895852e8af326fc4d284e5140115d6026806f00da01c403590550032013c40b4321864208f6899814f00060f7c0c38d0500a2440482a903702f613ac1fb85d9118e08f448f43218e16000c219844d0d7211ac190825a859f0134021815100a2367c7e78f7d1fba1ed41a182ce829f000c1ef857500424154011814f0e1601340278793063e341c0ae4577939626ec45a8703203d15d6026804f193115be4ac89770152282a2b1c04d009e1aa222dd00908b63fca2afd05f0e49155e27984ef12f914de31985368a9323ec05481588a6f014c028924a8a1313f427b899689af014c02784ff1d823fb422f900288af1024001443b86262b7a11ec02518f6115c26b843b137624f4472823d016d135e4f9895911ea08f4505443b89ca10ea22bc9a11272238c11e89a8887714b441588792a221a6c22b41af835e10ec0c3805300460084026804f0a12271c47b8337029e1aa2230c9a9085226320d7c43b13f21c1c0378071035e18dc86e872b206e27cc500899100160e5423089e0835f43740d7898113f226ec383806f00e218dc39589bf072a002c4da84618b8e161c29b41afa1ba06bc23089f9130e014c026806f00e223dc395897d0b96135c29ac4e5201d118635286cb035e27e4383806f00e21cac4c58637072a002c38241af8006014c026853511ee013c76280531fe211841fb845f0a5220ac43c875521ee11540368503124a06bc4fc804d008601ac028806f00e2155c2a489a1133616d463845498a5220ac87b85488aaf26942a4c16b108514d622a800300da139429a8925035e125c28785478e56269229ac4e500a6013c2a38eb91d7e148c22d84950a6a3a022a3c4e50a8e118422f900913f21c1c029805100de01c431b850f13421cac86089a5072a171a2a3c053009e3fac28b8523092a3fcc8ec85358a1e26a436586a518ee0c52281c053009e333a21dc0030816281c003892e800710ec2818003030e01ac0298051009a013c037804315ba50c4a2988ef0572097c01740038a6a000a281c5350a06000a2a2c54511e9140e026804f030e326426d8793004600842a383350a06053a2a3c43b009e01340c3841900d6014c037945313820ae429f802f069e1ab432080928a8b27cc0e489588a6f014c028804f1fea430422f8ca08a6b18dc8bd443b80a6013421d410f8efa1d6c96d810e8a1b001c48445078c661e942c144d7931616344c644a3a202144a247c4a715d50abe35b9347026107f693d83bf220207f436a8633296210cc1578133010e123c1f780bb1199123e21982af0266) (q (ReplayFast.packedGroup 6 0x3f1490180eb01ea11147278fc10aa23e8c092808d81fe1dc43f6866c809704bc08991031dce004c7e880f70096035c5278c3900f7137437f404b82de37e2009c84f0096004c2618d928027012c03d80131f8901ee1f38df900ab031c1b3401380263f042ab8fa30a8e3b9c7278fcd025a4ad2009c0130aae3e8c2a3804b1dce393c0778fcd00aa3e3ca16877b102604bc1e48fc919e6031ca148df91fa60ee42f940559c9e0154030890b01a61192025cfcd011a364c2a38ee71c9e03bc2ab8fa3025a03747e2804b073a458c0f881ed04e63e3c7a18fc100f6334a06ec5471dce03bc00980dd0aae3e8c096812f07ce13b402b916303c207d448c8fd2811b155c7d18fcd025a151c773808d1f8a393c1ec83f31f9102362ab8fa31f9a04b41ce80350096023449087770a8e3b9c9588e4e811b151c773808d0aae3e8c009812f03e207d41398f8f1fa615141248fc88aaf004c2a8c3411f7d15261a28f8e8a8f1eec009454597e23f02239c3e119e5004e0098ab31e3211cc42791cb1dce0584224452987ce37e2239cf19090a11cc72742739f4607b4139447398ca3c62139c2731e85004e72784731f9a12047e2839d1e3204ac22a8529093e4654404801327b114a62398fcd1e32148c7e7451184923f4a276c3a706cf0f647e442c99f461e646c9803501ca00bc06581f106ce24847e98399073a3f047e68137059213b41018f671e86152c94c450f87c23f42139cfa31a52079c0f881f51ece3e3c1398fd289f30f9c7e244c3819a0304232448581a2030c232cfc908930f846fc443f87520e9c7e983f51f990fce4a892b0860304e418084c2879f1844357837526ae42bc5f383d7079e03841de85cb009e12f4225436380960e741b1419787b60f1c9bd81970bed024604884d8840f081c0e34395866e12221c9c0d10fe10dc602381ed145e4fa495e8777001a1d72190c4fb26b9091e1238ad684f713ac1f94247a42e4b5a012c633004908ae27e84f7180905d61148147064d03ee2da865e8137539407d8156806304f40bd8161194637fc90b83e105ad007e34d801f000e099a00ec175151e001c560862b003a40dc5628463157600c455b837101362ae40c9ca850665026e3598435119e200c4d3809b064208aa0bacac7003a00c455b86bb03261ca427c8ac1003a2a3c3048ac50d36118c55d8031156e232c55c817512d218a424a86bb1116209437182eb00d2233c04d88028327118c55d803109ea2ada0bac463157600c455b801d0a5216248e38abc806300c481b8ac480df1b54288839303fa233413d843e806300c40378abb0a0a01bc8a88aba80df01bc86e8ac680ef1124445406f951e00740378ab909ca13bc34d8077157a413450b924d10ee4094938882e80ef13bc00e86b70d361154576887d10ee2094812901f12d22afc88085850dc20bac50e406f8e1220fc4018149151e1acc98981af08d50076231801d006313e4560401d9586007419e8ac3157618b42f486a1158a007456384f71fbe2a8c41c888910f200c455e8aed12262ae2018c60700ee16542da8c0106e64f045ad819300de21ec8be401da1ba1b2c31b873500622b0400584251572007455d8ab70e0e1a945dc8af1206e2b14272824710ee4494421813d068205d2123c01d1576109455c8ac50c6e1c1c5768395157900c651185bf0b561a9441e86370d961c1c305840b1b0a00c467b8cef0c9602ac1238c6c884b143c24b425984360962211c5e302b1036e06d848480830104314846500fa1092020c6290846010229bcbe30cea48c2296c7bf0f0914a627990a12536407a1eac3f707a9060e0c1821c8803100499641fd872607f2293c4b70d9a22540a68bd48667139434d85d68007000c199409d80060272044c003011106ce00181b28a1b000c65e4509800634ca212c0030849140e0018c628487000c12144d7800625c2268c0030bd5132e00186e4897f000c67a44b3800612ca258c0030961123e00186848913000c25f446580061faa230c0030b5d115e00185b6881b000c206430180060c0208cc003023110ee0018a80884f000c611414d80060532210c003084d01a6001806887eb000c2b043e9800615420c1c00303050e46001898486e3000c2104321800625ea167c00312f10b26001941e8587000c9cb4249800625b211ec00306e1071e001871e836b000c4b241af80060b220a7c00312ad021e001894880f3000c49f4071800624ca037c003125101b6001874a80d7000c3e440518006248a019c0030065013e0018086809b000c3b740439d7e3a042938ebc804b17fc1244023a69a467a010c1671ba1006630f85728007115c01081af004a01e42ab8043009a013c0108025035e1c8c289800300de0c2c036807100d600642f386a906820d0c03c80230d421b640288581028226446e485db1db239ac76e8ee305863272021c0250a1a151a001c0031262008c91f88fa8007008401281af0e46144c03c80230d42013402786c3000626444be929f09ca04f46554003835e1b0c01080250e46144c03c80230d42000c29b83f7009a013c0868dbd008626844f98667253e1394418858a8087008401281af0e46144c027810d1d5e014474981c90086257c19a88e2808706bc80f888b21b6013c01080250e46144c08680511d260724757804d00f2008c350806d00d6) (ReplayFast.packedGroup 6 0x49408180a102b230c475880cd133206643bc85a90f9a3f840fa82f881433e9c69785bb0d4602840db83b70cde0334082856482070d141a18fa700aa004415382a301ba040c07b818702f6163c2b6812f1e8e04ac0f78b7b09ee50e43e3888f23261e1c47c899902e5040e1a290730d4204ba06ec0110302053c15380f701c60d141a1813501ba0edc3378fa71faa3f5c0928102826b060400882a701ee038c1a2834307ea081c48c892d1faa3f5c081c1030eee1fa45f4412f8ada0562008d037068a0d0c7d3800f002203dc0c38345068604bc09a8b1502d62c8489b9079244225a20b5c6c309ee05ac7b780cd039234dc949416b851e06fc8ff8af320ba3d1c016818d041e480ca228eb125562662097c0f7024a00440c38343025e05ac0b691ff15e63d1c016818d03da480c75889990eee1de43cc87cd288a0be411680a9185d05b60928f6f019a079c0e487bb25263bb447c87790f9a0be40548d2c82d744dc83c8f6f019a07249498b57167e1cdc07e8b18825f0d141a18134802303dc1a28343025e40dc0078011026b111c61880cc8023049400e818706862a7c54a88d7042e0604159808715360e5c00882ed01522a843b3913707f62a647ec858d04923f82008c32d026a3d1c0f68b7b0f8e464c3ca8011234904d68ff83ed1edd04be1a283431f4d044e3658113062904ae151834520ee30bc3a4898f0d021a24089c3f50de503fe1b98a7681ef0d0c72840f5a3fe0a8c9ba40cd819a3ac206ecfa71fb61b747f040db864a0b3490140cd85c23dba050c5bb0df102361f180da80370efc4f24013839a1e7c14f400f801e3aac00d80551e321214009405581423f340078eab011a117422f8fc50a5202847e6800f1d56023422f8fc508ba015400d408d8036003c755808d1bf203040b580f71b25023600d806101423f340078eab1c9e03b404681511b263f3c0668fc9232a0f8428b8fd0811b006c03080a11f9a393c0078eab1dce05b47e883e119e64e3a00dc0a101ba33cc07f800f01423f3475581131f8a117c727812b00360394076811b008e458c07a808d1f81044e07f800f022504ae07f80a11f9a003c1ce8fc502270f6422140ff81423f3406e80ff1fa2145c7e740f5876a03d207fc0dd014211ca07ac1e104e604d402740dd81ba02847e6800f1d56393c076811b1a52465407f83a707460eac1ce87711f923f047e98fc5078e1df41ed8b6f032e3d9c1708fbf1f46036c265801a81bb02847e6800f1d56393c076804708ba117c7e280dd27420d9a06ec00f1d56393c076811b01fe1dec40980a11f9a117c7e2845d08aa34a403284a50db2037478c80f51f4653740f881e71f1e3d9c1b584e104d2193a07ac1e101ea3f4c0f9854881eb04d40078eab1c9e03b408d83b307ce0b0c0ea40dd82f602847e6800f1d56117c7e280f508b9028602580dd1e32028428a800f1d56393c08d8037008e006c0af8ee71f7e0e0401781132322037478c800f1d5604bc7e481671fa2006c1cd84f8822707940f58f6718b63d0a06ec187009704ac7e8800f1d56044c0958fd1001e3aac02581a902563f4406e8fc9001e3aac72780ed023634a49b781511b2618ec06680ff1f9e1ddc28c87f30ec602941ff94b907fa08b421f8fd3000e07642a541a98256003c221412b801e3aac72780ed023604ac0d481d326de05440eacdf9278a364a0e9c1a9025603747e4800f1d56393c076811b006e3c6400d9427005e0f9c07f8fc50eee08fc0f281eb1ece47fc7a141a9801e3aac77381a902be3c620d4cee7025603747e4800f1d56393c076811b008e05ac6fc8fbf26fa0d0c1a08d9307ce00bc7d180cd1f8a07c460b412b801e3aac727812b03523b9c0b58df91f7e0d0c1a0827f1f463d9c4de876a835304ac0a88d93001e3aac72780ed023603fc3bb87e901ba3f240668137008e4f146fc80d707ce3f141cd92e522c63f040f083b7009d04ae06e8fc9001e006c0078eab1c9e3c64068825d01da046c02380ff0eee464c3dc878d1f7e05fc13a827f005e3d9c0f2885107f20a7a06ec0dd02563b9a06ec12f01ba3f040a88d93078e003c7558e4f035237e45d793c2835334a49b783e303523efa06ec0dd1c9e003c75588a71f8a11bc1ee8442825f3c640078eab0036059c28740dd8776003c7558e4f01da046c01b8047025e037409b92d101ca05440278d9303a601340f080ff09863f143bb8bed0a220b220e9c3bb026e4b44072804f0d4a0d641ad83db03a612cc0ea89b8825f3f440078eab00963f441dd92d1107e125c37f412b801e3aac0b6816b08923f42089c16d1dcd03de0a88ee681eb0f9c00d40dd87c2003c00d404b82ce3c62009c1671fa1003e0098fd100963c640b18ee7001e2aca050c0d108123f22007c00f1f92004c7e8804b1e3203747e6851d0256034422a89ec801f003c7e2804b1e32004c7e883dd02d237e2007c04b1e3203747e6812b00263f4428e8455073a127c404880b0fda460c336837d1f82003c07a8fc91e320f240508d9281eb115406e8fcd073a012c78c812b00263f4428e849f10121fb41c185690cda3f0440787f306ee42b469480d10726100c0f085910c7a3f4c330903c81bb012c78c80131fa2058c9c68ee68097004c3dd804b1c9e3b9c7e68fd11f9e145ca16877b0fc2131a025c1871a52012c22a847708f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f420d8c2cd0065064e81b83c681f702cc47b404186b6290c0208189147d01a60c384091851010602090dd032501060348041147901a681b8a4709ca292407d88770eaa06842c08a3900d202bc51d40fba06e291c2c08a3909de139489290250e9e47ac09e9133142902be38586af0c220f3c38d81b080d340dc5248a4706b6290c0208a3d09ca16042e08aaf1472291434f862d03422894176808701f501061ad8a43206e292452391c72616200c0208a390292532c4eb8401015e0dbc06d832700d1064e0c9835b1485064e0c982531479064e51d83ab206e064c52343cb8d66014422843c783de13c43d5429d823e0a721dcc047023e31d21d9c3bf020600043888426875705ac522439389ca0504278828910ee5444334866b24d2134a1c1d32f209220e21bec35f07ee3e34991836c86e7092c15242498492056a1b5cba718b1059e7508f0d02ce3e921b4c14f284d0d9e2e186d10af90d6e0038a2486430af421485dd064210a4a7c434994ca413460640238bfa008a1a2c36900650c463e382f88607092c0ff82a51a1e195c1e48cbe84db081420583cb016209b415c42fd87963172179c1390dde173a12ac0150e89046e08d825485d31adc42b8853104a409436f851729ed0b8e0038158853b032c11b829c848b29d405b8a3f0152293209dcf3f1e961b747a840f7803a21fc572404180822e0407b8b89068a0c44020c04117360ba4122404180822db409d8b95031216045c4404182762e541718b9b03120102171c2e916ee04ec1818b94808301045c440f785d22ddc09d8b9505c603dc5cd42e985e62e6417482fd068b01045cd42fd82762e54a6182f3173204ec5ca816b172e1a6c0d08c6b068a0bf42a1867317261b4488d904b155610745b6434588520c461298b8085fb0bcc5cc82e902762e540b58b97092a1a6c35d86fd062216141a483f705fa20b4412918d0dc60aec17590a7160d0c461798b9905d20ccc5c0843523fa0d1217ec2e902762e540b58b97092a0bf41798b990a5e05ec1888345868a2db21a4c13b228e2e521a2c1a1065a003a188c13b172a004c58342fd89ea0ba2179c13b25ba2e52174cb89027606245ca4245a1ba2dda0f2c18705d10766256853a8277001c58340f7808241a45c4404180822db407b930b170103de27284ef00822db407b91eb155623848998d35021103de88e813d0bb22c1a020c581170213dc82a8b770d821ca4444904310f20c4400181a080270d0c0098041048a2964179813a80830d0c009853f00820b141228663136203dc0ec859b023107661a180130a7e00ac12286630d6617241dc82fc81ef0d0c12286630c0e1c5422b40418686091452c8337129d004e1228c8700560b141a186630d661c2c85389b10272013c00983450515004e1a1853d058a429c1a182450cc626c4020922f092229642538c870272013c05f8a5d065243ec31e86b307ca0d6ca3780f70ad20f9c307818d0a2a0764632802f15ba32c40f2801283b300bc56e8dd903ca097c0094041a45e12441a1824514b221d425382c50cc626c464390a7027200ac02086870c5a160c678404183b2182c020434588d611b493b42fd8df60462122c2c50d66429c52e8bd905fa13441224073841e01ca1a1c41708222954193c2fd05f6013a18ac4130a250c0e369904a85e70b1419490fb14a90bb6176830314a90bb617f82f305da0fa437c42f381ca00aa176c3bb058a429c09c8a5d0402105c02742c9966a13ec86e8b26858707c40f38f5484e7107c63c42719cc23b247dc8c731efd09a6211886a84931eec0ae423f90e20e047ee4225a4520cba103c0d3019636720f5c6ff09d640720ecc6d711e5075648b88892086199c40d853683a747ec1e741cd8a2640320d4c42913910666764939b2011065e3168ab482db311c4b4402b810e00aa0b5c0871b0904d607692f4825f1a04531408980fe0222093c127093d04ae19f85e481d70fac0754113830e270a03ec07d115d04160fe848682070d24008834a81ef03ec67e40eb81b21f4201ec03d1be5021e15b82b50182021a06ec1430679030625d84bd009d021e0439401080902860a38032810f0adc02685bf0976330435291da80230d1404380110d66044c0608181030e0b4c362858e80ab2dac1968a3e8023030404380550022061c1a180dd160a03ac904928f269250fc0a88b0309ca0282075c70d01b5038e399843a81bb0044066d037161903060c0808700220d141a182a3226e41e47d380dd1ede04440f380eb25ea3942043d037010d02866cf8f4d04722892043c0c10686028468c86810d2a06044d38086814303040668343241201540088345287e2894a368151014103361a28a548183030400883450686033407182ab000e0422071c44701bb3e9c7588f6f023e079c17887c72326266472840cd802201540608187068a0d0c14780cd0546036e1128b00819b2c3c7d38eb11ca222fc0768999160a2c0454692f50ef213dc10981e70f9a30ac17940c1868a30c406087bb00220d141a180a19dda3e9c72880a101de4bd49ba81e71edd03063dd84ce814339447d38f47133e3bb2008c0f7068a0d0c0088a552412028402a8fa703463ac46568a8315e609c407a83271bfe3d1c0a88d9528da03041b840a18f76036a008c0dd002206040a782a701ee038c1a283431f4e) (ReplayFast.packedGroup 6 0x3cfc0ff822d0f161da43c88035000203a40f08a5501ea50fc8f28f61005200b426c8df303e205a47dc41f1822e349c625847b09063eac34b8ced0ab63eea0f0c33d095e09749548df283af4bfc04f8ee5011607461c08df2836f07fc1b941a3a9f6484476f4199a2763f5a0b5cc6b0e2504be1c18a3081cb20fc4e8409d9e263c9c3248f2e810308ac26e8c1a80fb13dc0f7401b8036012e03e8102803704bc0cc8731010205ac94986cb06721c1c0c2809d003603940c388030346002c19c946102b64df4025881703de130c2728442834711140ad83cd099e1a3a0ccc081092e04be04086d90036061c008802f025e21042a784df0dfe3982097c01b030e01f40d140818022061c00d8137124a173c04092d107620edc2768c8b00fa1a4c853812f222606649498109164e348c5a9412f825e061c96883b1076e04dc492801b0022210401784df03e21bfc7308fff1fca1cb47f941a39082137c37f8fb883330ce488981dc825f061c96883b1076e01f49498ea71f523eac4538e4c8103002c27181068037061c0a880810db2006c881818702a20614008807d137a00bc0258195019608dc09781991c423a9c0d1924306210666017804b032a26f40cc8f610f6a37cca628d5a833308dc06588bf071638f43da82e11b5e0bdc6ad87cb04ba49620cacd871ada35cc6398d8e825f061404e818700960394008807d003626f436c91031452036c086811b9c421f04753401b830e04dc0a880e5030a004403e817b0036046c19c827f050206540cc809d025e219c25d80c10d9a0d640fb81d104a20b3c27583f107ee124c025847903de4fcc4fe4199830e06da0cac11b030a04dc00d80e5030e177c0ca92d119160edc1d881db0cfa479a0cac11b0672061c37f851304ba440c0a8801100fa1b64017829d0095046e0c281370036061c072807d067a065412985de81cb06140c3801100fa04dc19a833701ae039400d819525ee054408d819900fa061c19a80e5030a04dc00d819525ee06de0a8808181024b420ccc195031a124c36c80c103c206647c287c11c8906668ff87fb0332398417a8f4e832b075c0ef8c8b0d9a3b7a072c187066e035c949801100fa046c13880e482370cdc0c3854881cb3e147228e9b1eaa0b0c3b540d789d644fc37f409d80fa04dc04e8a7e80fb061c06b80e50776013496890dd026e035c26b80e5077624741a0804f00fa013419392d10096046c1ee8ba3184e08041a193ff0a96284a03ec04b07760c9c10084d700fa0a140ca886907c211e40f784f71fbd046e0178201099603947f08fd721023d1c2b58233031e0a446ff83e126fa22ec82a8fdf27fe064a083c5130dfe22f206bc1b70236012c06b83bf06823104359810682370c1413440d7802200bc0db83bf0682035c96883b700760974175811a81af097409b8011005e06dc1df834105d607ec14180d7060a013c1db803b023507ee0fd8269830a030208dc5371fb23f847288047023506de17d86b304d20efc1a0804b020f004401786631a5e3f647f08a0f036e034c1d481f302123ac40238011005e041c1a182a11b290d0e0a8937d18a10bee13483bf00220d04249818509de012c17d8663141e2a6a17dc1fb0402198c0bd8ba30a3a4df445d9023279a4ffc2a581ef098611e45078085068509a60c282fb077e0044331834109de08040fd830522020a1460482691fc113be2588c8e85f704dc17d84ef01ae12a402744ef85f604dc00883bf06820a0c0c2866f2676317a1dfc209030a0efa1a1c4ef0a55004e1a18013002229644a7834114a915ee17f81028af3473c0d041cd8dfe07322bbc59d1161134e058825909a601422bac897189915ce0f387468adf11e405480da848b02dc07b8487048a2dac4e28b908acb10fc54a8b15168e2714516407f896e2f5403f814c8ac7115408689ce8ac313dc88a45578fae1e1c40d87d321b6240c42185230aad157e12f82e68aaf043427a81728aa30cfc0174549a616144a1dcc1e70771151ea138156872b038c1ca41af805e00044e34149900605240d7454582a20a6a195d0fb065643a229dcd1d014514de7d393511d61038e19b86890cf2411490483250452050c071452985d6295228ec34d26de2e8a28bc28b18823d8c18045118d3e2c5a287d1cf162d0eb630083ad107208cc5c144f989de139488241218d460482276d2d10022321a270cb3b038f06040c2809d0302112c0c28711038d13762788c36810b299453784e5078d01fe042807f00f20ef466f406580ca1f0424e8c64804305c4010429d9f72368414e8ec889a734540ad44d1800e2c821dfc3bf0272013a263c3fd057a15c21b5d03706d5036e81b80da87a340dc1e844c3a06e1eaa259d037174d129681b8bd6893f40dc66a4487a06e3202242d037199107be81b81ee88f340dc6174477a06e46fa239d037125511b681b8b8688d740dc56c4465a06e2a7a22fd0371869117681b8b1e88af40dc60e4451a06e2efa224d0371825110e81b8b5c887f40dc5a2443ba06e30f220fd03715c5107681b8afe880b40dc5fd4403a06e2be2200d03718b10ffe81b8a8a87fb40dc5ee43fba06e30821fad03718310fce81b8b6487db40dc59543eba06e2ce21f4d03714690f9681b8a6687c740dc53943dba06e294a1e3d037150d0eae81b8c0e86b740dc5a742eda06e)) (q (ReplayFast.packedGroup 6 0x35dc79383a707463c941e48f1e81bb4e340f840bf9dfa07b4007823903ae1f1c17c812706160b4c2b7408783f603d4007801100e60744000833f051e02fc1f48a37144a049c361830b0ade05640438a310bfa1bac2c286f900020cfc008833d05520a9c13784b1242e09f205fc0f5002201cc77e81ed001e00e4000833f047208ec1188d77017e11cc0488dd901ba0c2c19a833108ca1f7405a8d31024a38c206ec3f3019a1b0c1479527067a1174221826f093e187c375827d20c216140b786f9109e3cb205fc0bf001e0cb400880731dfa08e46bb823b19d60744000833f012237640638f2501ba0cd40fb820104fa02d454640dd851e11e406d95271636187c4db910c817f003c196801100e63bf411d803903a2000419f828f017e11e406d89010d86549c19e8b1b04de1bac13e858518a6027205fc01100e63bf400782391aee037c11880f503a2000419f828f066a3ca498580bf01ba2c3c5a3818921ce28444e98115148209f206ec00f1dfa08c40f68f29017e08ec06e811117b638c2088cf291dfa00e4673811108c62a52088c4fd1072223c3c386c320ba40b41dc84cd032103765818a930c4e443c44690bf04c206fc58c827d2202116205fc51509ca2cec5818a930d8613dc796905d037e128c58c407383a203d40078001025206e401c81ed017e07ec0f8813d070203740a5830b0222015c0398ba51a621f74198811b167613943b38e5e823703d400781b903a202fc0fd81f101ba0c2c09481ed0702015c01c8001027a052c08880731a621f741988757049e1af45d2851504620cd4147826909ee2a4c82e81bf16321d9c2518e6082230fa451b8a25065e28ac361879d253e4ef2039c1d1037202fc0fd81f101ba0cd418580f5001e052c0f6812900020a3c11880730662033423283f307d61f743ce910f0d8613f424587970f1a222c82e82f902fe20949c4849d0d3a167436f40dd870203d4000833f00220a3ca93833d054e09bc0d340738372003c11d81f1070203d40fd80bf03da04a40e88001066a03740a58111023601cc35e826315e62cec0c6819d02fe2d1c3c68795034a167414181b31365067634d849d09ca13c43898d4111020ea4784411b8d362c3c58187470d6e10b2088c00101ba0e0407a8129067e00440ac82f9010e1f1c50891930222241c4cc811a80e706740fd81f10296051c000833501ba0e0405f81d100220a3c1318aa1167601cc5ac8281050618a44bf8ab3165a241c1998c64850700045508011051e28445af81110c42315448384e518c90a062c2859f0b3a2d7c5a890170cf24f92039c59300e5098e0f8814b04c609a634d86bd066a1c2c0dc800f047608e407a80bf02520744000801109fa10b441c8c6502fe22246b68e610f16055c87b80910fda04f406e842f120e07dc5598c4b1cb211549e58e5484c71af419a870b001e06e411881fb067e00441478a93267e189c44690bf04c62bbc059816502d206fc58c81f1220218cc0ae831f1646341c4e0849906ee16f20d3c05703da003c01c812908f2036c36181a7174a34c412784f70fba15bc197845d163608ec65d85250031069e02b813d034e10dc56e884f01e63de4625839d1ee5069e00780db08f21b0c09482df04d205fca1c84f71112410c0d389db063228c42ea8280834f003c0d38b1b04760a061fc801884d311e40f6878d0f1e1e54245938905f24c3c2b78b1a82c70b1416c40ab8156054a05fc0c9017e0e0404885ad1aea0f840b18da0840307e45418d0f054907ee19f82d2817f004460f81d10856030c64880bf01ea06e40f68001067e078419a81f719320c7c68789d31422241c520803d17b507de19a81f1063e2e7c6878a1083e300440ab41e199220bf419e41d78f2a460c11c9093013d06e607a833f002206e479a804903ee0aac13a81d71bc605940f88e87010604cc71c81e11e9600dc0798ab302d219247a78f510906312c630849b100907de0dc8f3501ea0a1c0e881fb056e08046f181f70022075c0dc8f35009203d40948e3903c24e347a5822b80ca0b1a0f0c1e11bc5080631e804919f20e040488651017a3b5c6c08f49004e057c01a8e8711b61d7c7a541fb942207c46f180d9070202f476b802702be044474341f182ca3a1c5cf81e182c23b5a0dcc1d104de2bcc01681b925ee0e046f181e1142204440fb41e184de2bcc0dc92f70702378c00881d7005a0cfc223808702b20594743875f1c723d2c09d865912ce3d220dcc26f0371075e06181d70122378a0e8c0f5001e0cfc008822d055a0acc0e8830b03c2015c09381f10252030c0d38e39065e4eec3ee41f782ca3a1a0d3c00f007207b419787dd09161e5c69882f9288a069c94c83970db216740c6854d0b9a54c47c041f1801e378c19787dd0f2e511494c818d2a62379a093c00f1dfa0cbc3ee8797024e51120f0c011070202440a941d79dfa03246c041d1854606e6000833c824f4a640c695311e0103d619f80f51b1e004478981d703a202446f981611dca4e9c19f8fb100223c4c0dc81d103ae0e046f980c31f6a148c0bf878f231603cc5598c4b08aa39347d5839d024d03d619f80111e2603d40eb81d1109e3ec42918fb483a33c4c7dc832302d2074207ac33f002203d40ebcea71e264d9c0af83811dc903d619f800f00223c4c06481b902fe1e348c181d70472) (q (ReplayFast.packedGroup 6 0x110c0318267245e12ca031c2670966101427f810d0d921ca444587bf0886018c33a852905c9018e2028267080601c481c84b309fe1b24394888b0f7e110c08690db00c6189c0c5846909260ddc283407189fe1b24394888b0f7e22348758627021a07246c1925d05ce19d436e818a80cb10141fa80b907fa48bc22140638886043436481bf05ce0bac6a882bb245e34ea030c109057a0c2c202849500c20dac1fa843500c604f48984063857a0434364806308ce0ddc0328403042601c2032c37700ca0f1c108807181f61cf2032c10d0e42071405981bf02f214b4911406389ea0434400880720861e243e18e79280e276c0bc9223080608341e380b3037e0a8c31c406189ea10a457081410481017e0848405138e29c499a83fd207241a41fa84fb0352072419c840280af101490f86cb07fa0424263845f1d120fd40a08557067239e42014045860e08140008011055242dc0a7807900e21a0434483bd0de100d60f8801100020adc15a8439006a04ac1a54035806a020c5cf403782d239da01ac075069500b665c8fdc80530fcc24f845c802b295419e4009895a0c3a000c00900c2000419f8015070213640148027013212bc08b870b14aa0ca4a1f824d05a209e440640158022018400a8001067e0cf452a802d25ee2d0c0a9402d805a018401a8ecf036d00d61248008805b002407980611896092447881b6802b00b402b806100122f4c07a833f00220a8c01a85b1002a33ac6848caf1a8e030c115403582661d7c6168062802b01840ff833f05460024074854d055609740168bd301ea004401a8e311c7a396c0b0816903ce38947308b9f15661204241808308aa3954630839d0936172c731856b0dba005442385a2806b004400480f50b6200b415582a304ee09ac01a806103fe0cfc074825d00ae2f4c01b80451e4e3de40b0816903ce3bc48048b9f15661204241808308aa3fac630849b0b96402c1cf8254808b00dc2d880570c92011402f81e71f0215642fb405f80ca1d9a022c0370b623c0404e81e70aba011478f40358186031c60f8d071e4900b6030800917a607fc07a8001067e00446ec8c91006a379c09481e7005a0cd40748daf08fa381c02f8c1f03c210aa016c0f500c200245e98de703ce00446ec8129006a32440ff8001067e01cc19e80e91b5e2954a1f805f005a1d7c7034073983e02fc2154063805a50fa02fc03700ae1924709855d1c0201161d18766806b03d40088dd90252015c004806103fe08b415182b10496307c6b391ff1bce079c01a8e03171a381c6d78065145d00d607a8061054647fc6f381e70496359c0088c1f056608b46ec81291b5e490c3e38057145e0be41cf83990db2384c95f8e00801300d40228165001232441c089f0801300d402281650022002415882a31a42018412680f5067e03ac8ff8add007a079c06e40458022002415882a31a4200d4030824d049608b407a8ceb1aee03ac60f8dd90116027c3b08775012100d60088e8100c200241258d73019208b41268cc705620a8c69080eb1b82022c04f87650fbe003c000833d06160cba004c06103fe011402f8cc700e603d402f80631d2a079c02480111d0200246b980c9006a2fe46e080870ea2460c9e14087808a000419e80111932017c0228061067e0c7c04380a70831021e0738cc703fe0ae40538d0f1d7901ce06c82b9017a065c014865a80c7018402291fe80bf011403091ff01ea017c0f3801115ba03d402f81e7008a07d47c0806103fe004406c82b9286a018a02fc061010e011400880f500c207fc02f8a1113a606ac03980dd826a241a039c2e123fe2b7202fc045002203d403082b70c0e017c17091ff00c734240cb8adc80bf017c022801101ea04d448382b70702057c66b819680bf01140088061067e018c008806101ea017c0f391ff1e01017e00880f5026a38c2022c009002203d45fc8061067e097413b826b04de09d4039804501ba018c6bb8f011bb2079c178805f0f89037660f8bf902ca359c01e8de7006a079c26d82f107721f143ad810f07b2073c1bc8e02808b2fe46e08d731d2a079c26d8045198e0f6475c8d4907323aca039c011001209d4137825d01ea2fe4030833f00e637046b98e951d7a079c02280a787520e840498eb30aba16e2039c011001209d460f826f0556097407a8bf9067e01cc6bb8dd9014e02464cc8e3080e7015c0b28d67007a379c70280350212079c3ab83f90e8d002619f8073012209dc135826f04ea002401e80dd02ca030c75e8ec51c42149463240dd82ca331c683409180e6018407a833f036e024404380dd23fe00f40769197017d03b60b2805700222fe474a8ebd03ce03b42928ec481db3af43038c3b1d66157488f40dd812201840db807301ea021c06e80ed283202fc1e4867b29cd03b6008842b26721e9c11f841915ba14942b940dd8022326205fd4190605021e19f858e80e70044030833f1d02018c0048061036e03d419f801100e50026030800f067e004419a827704d6036c95694e519a6184400440739c62334c07692f503ea079c7978f010b4a1e9a031cbd304f9018607a8001067e00440e8807319d63bf40f6808700c2018c05f8d771c62044406e8e8101da4bd413e81f904de2a0c0ee8201054a18a47928d1707423c7a088c01100e60cfc00080f503a2021c0308063017e) (ReplayFast.packedGroup 6 0x15c018805d09ca13145e28099138e01fc0c390dd28a60194031810905d61acc08689cd0e5e026a02ec0570062131404080750e0e01e402e90770672099c00f89c700a248ac5e2816b00c621f444086b321b620c40848ae117621b4c905894b0135017602b808100ea01e4383805d00e22ec4037921f0cc212ac00091f921fa26748cc86a7048622dc056806280e3017431886d1021200c402b84290d92027403880510eb20aec9238a5d23fe15f204ec10d08aa1c1c3528af11d890176084801d0e0e25a40e4805d08aa043404e82670d961a9457881a31d29027602b843100e101e61ca8057159a099c34d803102121af49bb807906760aec38d85f90e261c042148b2680f30cdc9bb9227072a4824566826714e2027439d944307ce0e3c03c87e4813b042402b869b241200c45a0809d15c22004028821d29c102765658bf5021215a40e481df1ed501d600b8bdf00ea30dc04e809f245e29542cd810915f6484418681c91ef9027e00b8b5e813b00c426281cc80eb005c5ef80810a2a061c04e8b5f0062005c5fe842910c201d204ec0172a962d7a040c031098a026404090e718f1026601884fb09e201fc5e2937717d501fe538805da1ba2ec200bc05d030e140400b40798286028202ec01708660424361803109fa1c8c41c888b104a017403c8b8b134648345a0407980ae0144612869f08662d049068a55092647dc4d1405d8212015c01884fd1072222443c8aed0d864a7c09e858100e217640434017802e00c426287230a2613f402b915f006213f408488391116436c00b84c50e46144c3618beb08520434481846909262d041bb886108b5005e0848031098a014400b818728a601740ab94e50bbe03e4950405d806213f441c888910f2015c031812f0a1d012625b818700fe05341b78b78802f060c03c80510a2a042401884fd10722234445883b00ba2c9c043801700ae23ac02b869f0a82436c361803109fa1bf4214810d120646342348a3105760b7c1ce874910222a6c36e820f075a30aa00bc03109fa20e402b888d1076155434f85411116436c3df86c30dfa02640248b2708520434481918d08d228c415d82bf05820e743a48a9b205a07241e083c3002e0dfa04cc6c305ce0434593405d806213f4084883911162094446883b0e161b0c02b86b3058a176452a8247254204f452e82eb044e48ec0cf8885001e1c3c04c805d06be112c24984b70dc6099a04cca55058a2fcc0c3922f17b204340ae8ae901234df464a802e8117061c8548415081e0134032407980ae0144635407180a22f32018c09f0116024404c803100e2099c04a8b8a80630244129809d0212022c0488803156601c4028883f0132099c03c8495021a00c47628ebf067a00046459279003609740178ecb1d0207cc0be8525053e3af43db83e1124a0f6409c8e211d7229849b3409f84a6024204ed30b0123042404c8c05011602445f2851306a2218459a409180e2099c08480570d362cd41ca8bbb01220c5c532409181162f94084809d012221f443b9063166a0e541aa8bbb0f7e33140e2409d813a2eec071833709122cd204ec08b17ca04240868057166a21841968a6500ce0d24826807104ce026460284951d7e3ac400d92790672124476594911d16304204cc05720d202645dd809d065a514c532409da0d20424038809911fe2eec4e3833915aa084c86a91071106024204cd06914e2306c084808b00e2099c185827300ae20e459a922f15aa189c0288c0d0c02222443c82c50d7a15dc3aa8541111a20ec28a86fd09ce060c52e882114ca067c3f38ce900ba0d4c1b0407980e2099c0458109176202a45fe407180e24c2c03c40958296138a038c071084a01e2038c07120d201e2018c10d09ea158c7588fdf1e3a2acc0188eec80e3025403c80711635025603c809500e22d7a04ac09500f201c45a0409580f2022c02b84e3027a025481a809900e2018a04cc00300f1025627580e480f32cd403c8005180901e659a86d901162f9427a851500f2306c28981092872222c3df8095247e2eea04ac10901162f9408686c9057a488c1728b3503ce1f044308e1c80f31b2c03c8b348117415459a9055012a10cc02b88f30b360b1491786b50da61b3c6088ad51836099c99f88b30115025686e905511fe41542558433241a2cd2048c057239e022e0288c0c810f01445a5407985fe0dec1d986a680eb280c9178afb02ae042409e86c9021a29f47568e7b1032207400087bf21b61e2474c890308d205e41b1855e80cb0d3c000810280a3014431f90af04060dd430883cf062646ac1eb86ed0c6629ac3468d0680c72c6c1968a3080a318fc0d690af04060dd430886ed08961a3402891ab07ae038404a80c121321d3202fc70b086642bc31f86af12a60c4c255874d1936495a02bc05700be018c03284b304cd0196469805680c7015c9bb80570ae2018c19a91332412050c0a3843d0065018e20184430802015c91f859b2072129453c405fa1ba100202bc0570ae1001600280010225015e20280630802017c22f84f500ae018607183372439015e02f845f07fa015c030826680c71014032806307fa02e483483f480c7110c91f806280cb110c031923f080a13fc364806508061ca444490430e460ff426380b91cf20fd4039c13d09c50196032844300c601c60a4902080c7)))) (q (q (ReplayFast.packedGroup 6 0x11e017804504062e846528cb301921ed46398df2808b03a402786af01fd00e60358021066a03d401c818700c247fc251800125ee037400383cf037500e601092f7006603d41a08001066a01840b180391a8a061c98584a315be028406e4039804200040308039008a02740358108808b00e4949801b00420d040b1803301ea0004017800f05c604ec1198041008a28a446a810d0dba3b2a022cc6f1f760f841d2403980420d040c0818500724bdc0008335047a011433c86890daa11fc227832903be17d410583b5009d0116010823d00720d0497b8001066a06140c0927b03be082c0278387091a480c1668329080e17d201cc02106824bdc0198001066a14cc09b810b08e200e410594d303bd00e60108341000212a4213403380420d040c2919900a21a9400d842108990086022834d007200140438061006a4824010922f129e1324a13822900c61424a66812280430014904804b006a00e4043806102ea052c0a180330042144c0da86cf01ea018c04140218096011c01a8021010d012e023920900721d241538695059a05d403f82230c760a3408f937b20ca04bc1ae4047a41200d4043812901da0364a13943f010e025c3a4807f059a1a5412e920900721b640028061008e140c55980d71d5e3db47a2818f0f4202240b340478c760f9c1ae813302b900e604380f5009600d4008920902063c7487d812b040a34e475880ed284e0f84023811d1ede0f9c9178fd91fae50fc64780d107363d1c7ed82d7033200e40f1805880970d34022c04b00ea021a002d53b01ea021c0229427000a061c0318792808b0114a9d4021804203d4031d0fb173e03cc1a3404580220194022801100ca0a9c91782230e16323c29f810f00c60572099c2230e16345a044c04d075e0222097c63b04461c2c12d83f0823f00cca5a81da81d711dc08f40cf8c8200ba066c007019902f606780bd01d50086010822080f7144427c403789d601ea010c021006e36da094c2a3284d048e37f85130441043ea9d810300220cac3c940f5843a02e60038012815b42f40ab40a380a60216058815d0162004465a821b043e0212029c21d0626014c58b835b2456514c54b8b3d00060e4c59840538626056402b85970bf602b4029819f0aa620d4812922b02622a8405194a50ff1014e0ac831300ae02c430c80ad07aa05642cb85fb033e154c40f885705ba1fe4029836d0c361884147810f298a524454c40ad8b2e02c4128945f23ea0a3c1be40a38c42038a046cbcb17220c5c53a40238c3a1634011407d8812023400083410146001c41f840d09b614ec00783dd066a177ca628adf01f201f204fc69b08b9023605c80ad064e02e4056804d0682048c3418129011a003c06080f507ba027c29d807d866a0ce413f944102b211e4037807d02d904a61a084da824f08cc11b87fb024e08d2091c3410246136a093c1711add048e85c8341015a02e4026809f07ba4e6462081188193327c04e408d8192023208fc43b09e20fea08dc8270c8e0ea485f82650f5219c442491c105c6070406385751e060bbc3ff4117909a00ba08ac3ff05261072089c187001104463528452817b0f6404e402b85fe1acc00390a700561a24081919900e10226019838507de527405e40058112001202fc63d00bd01e631e807880db18f403640138026001201ac0350009043e31e836682130c54002401f8c7a007a07ec84b000900ae015800481f72d6c00240f98c7a0c2207ad2a7000903ce31e8a1081db18f416d40eb8e720012073c73f000903961c8800481c7530c00240e19a22001206fc63d0d5903766c28004819f16ac00240c98ca60012061c62f000903063168004817f183400240b9882e0012056c4110009029e2058004814318f42e1409f8826001204ec6630009026e34d81588133145429f8c7d0972129c01780cf193e048c04d81230131026e65992891886244204cc0cf0a3d0246352920a811300d4a9d4087864a0b34340817524121ccc23040858d4a234c00d84be810712ac1c6848c8103139448b405f800a2b4c985808300f2001422a870b0102139488a800705c61984165808500be4dca040c0810009021627284f916121afc6924083800a001c2324079800a01e427e84eb227e02060038a9280f301b423184eb15ca13c441f8ada80db01e419b8175064a00149e6800b00d901e619b93cd241205d4002800b00f101fe16581b080f3112c0a1834480eb051c0a19209068a112a038c34100361bd2037c30b0add018e06f826c80ab0154220405d8d5e254a02bc69b07a1014604180888063047c1b8401784f61bfa002c00f002e015c02e832d00a206bc4e3810906721c1c0188141098a437400282c915362c9c109873d04be06a2002c187061600c426280570dfa1acc00294530136007c52d86b50641014602b805d061600c40288063168213940438aed245621dc1448a9a80a3042400b870700ae01741968031098a01440378a6f010a06845768877224a418c919406f8d66019c30c84cf016205740c281810022151402784d3134d005e02b805d065a00c400b8a890212514c61b80fd24562bea02ec057002e00c402e84e500de2f7c61b818703062d7c162922f2a962954430810914ba2bec5fe815d021a47fc311809080df017403780e300ae00c42728a71066e12245a0406f8e0e) (ReplayFast.packedGroup 6 0x3c023849502b1002e033883f002a004c27b84f1011201e4005808d24f6014c2c6900f0a3200dc01180070325019e00984f709e232dc249801b03fa4154029806500f2002c2c6883301be146c797404f8c3202c4033815d03020614008804f199a4ba204bc6a5097d002e00580ea812b002c08a409380161342048c00b188900a60058028811b002c270406f801601ba044c00b03d5005e0058016810f002c08c408380160c7203fc00b13fd01f6005847880f3002c30b407780162c3a039c00b067901c60058b2c80db002c289406b80162a82031c00b167501560058ada80a7002c60a404d80160fca01fc00b16b100d60058b208057002c51b4027801629a2012c00b16a1004e0128013002a008438580e1063e055a009c00b004e01ac300869f004a00d4009802b179613f45b58839111a20ec060806c804b00ac0128007162900960318025004200040198f5d0016045a012c0270d3e00840008015002613f425091c3111a3d740038025016e00c44d180908063002c01f40258c3e009c3018a2c8027002c0158031004e302c5db803316fe2b44009910d111a43aca278c03002a009436a803e804b002c018802b176e2dfc013801300662b44605910d111a43aca278c03004200047ae802514bd004e018802b176e004c597403f80360462015c02b006f0214071800700a500ae005802b14ea002c015843b065a08440138037057a00fa015c04d004e1a7c01b80a9016e00ac2b380851459013601b80a9016e00ac21f4037806e0134185803116fe48ac02a9088809b002c185804d00e2001c072824480e3002c18585650146038a026c00b005602142b2403780162e42018c00b00e2000c82a8031061610d40158b05168e10fc516804d245a00d4883883f017a224401b89de80e3002c82a8031061610d457386b32626052414589a70602429a030d0550095013630f843f00e22c12018d055001600c4985804d000e2b9a026c0610062013441f800b023202fc01a930b086a138c07d81450432143419e8517068d0136030804d107d0186005930b175a2dac5e5817b00e64fba026c03509d60134061800b09d600d4018930b16d62f2c01380610c0202dc34d8839111a20ec036c0a701cd0136005803126162f2c01380610c0202dc21a80f729d207bc08c86b3067a0a2c4d38327068d00c6985802b1629009e005806d016e009c5e080b91679009e0188027238e001c00994e5038e42ba013c027009900c6035806d062600c403c80b700161a6c0464031801600c421980b70d361adc5738b0500662a5403b910e80f302bc018c00b15ce002c985851301ae00c203ac00b0036005408c406d83a601b2038ca2d14f62c52036c02b167901ae21f800b0172121c01580b680c700cc07a841f07c60a4c0108001005d012e0258cca80c3002c05b930b090d014643c8cc30af1013631f8375035a0f2a005c00b008700d406e400b801e001c05190dd00a201b4023804d0016056424a8061297a02b2005c06d008e036c086921f0d96013400587070d4a2bc4038806106a2010c74083e10a4621c2026c06d0099018603680470016546c06d405180da061c0f7804700164a4c06d810d23ba0564365921f0d4a01c2023c04707d901360f281ee808f28a41968b108037485c02880630272011c00d8d390002013403e853c80a3018c09c80470096006c00584b70d4a12ec37486ef060a485c26d8d0318ce041a026c04b0016173c4928106808f006c023939b02ad011e025800b0a2614c400d84b9096a018c023804d194e0554000810104120262026c4b5008e12e40038369256e0262023c007256e011a025d0690036012c17980648097002c83484e3028a1c2402586a5086a12ec04a800700a2123c03186e9009a1a5c05d806080c7006c03240618c76066a028d06900160254028833d02050146005906900961a9490b84bb097a025400d86e9067a0144633879280a30c1400d87931a06283a025d0690036166403240478126106409580ce808b0eac84482ec807b0ba420d85210a32491201dc01502ad00e635b84f3092a3d6c445888f104a20c436f86e305d6040c032800102f600bc320852e80670cd40104031802a008419a8065006243ec69084db01aa0572018cf2d02a63be49be8d3e802b00840008335068200cc00a802f001e00e43dd936f02a2049c01d8e111f7236847648e611e9e0314018403b830e00e40a580210002005407a803902a200cc19a936f001e00bc3dd81270682058c0308c84807300840078001005e0054019833502b64df401c82331e9e3b5c0b78de2807300cc010800f06820c2c01c8ef91f72398409280ef044900e607a803300c200841a080152272061c0b18c84802b00840078001005e0cd41a08061002a47fc01980f500721eec9b7815104e2065411b80fd008201e401e8171192900e607a92f715be06ea019c0210e1600e418f80e100420cd41a08061007200540c3814b0302061401980f502a24dbc3dd831f00021c2c007802f05c600ec3b9804507ee0f7c2fb86110342283451b4045805e081c3b9851306ca190431f87e30142329465980c91ea200c47dd403b805e144c8ff89bd094611d4023804507be17dc1ec819f0406184412d803b009635b46cd8d99114e35ca025c0cb046e02940d087610b2e22a45a488e91fe9)) (q (ReplayFast.packedGroup 6 0x1c007806a8003000c00d800120d2003c01b800b0006004400a80730af60032008c013001e4c2c039802c8003003c01b800b00aa009c1498009002600bc00080110059003e01980370016001c006c07d001d002e01b801f001a002c30f8007002e00643938a2a8033002c00f800716250036006800b00310036018800d29b20034005801d01ea0f9200ec00d0066002c235846d003a21bc4468827217e1c5ca568022801b002c82a800d0bf617fc1d5831307c9003682a801d10de223441380210016187c01c83f7007619141478041001a0f9491580b10c32449c01e83d304ae0a6c12c821f08924ab44c1400d8082187c00e886f111a209c01d86450072415401a84551112410c87580210016000c11683eb0e2e0a6400684490b4e16cc2b6400d84222194436902b06ae4f2c3f787f5078a1e8c006813f13b6072a020c61f003a21bc446803b0072415401a8455001649ec224854310ca00f41f28211173a0d5c9e587ef078a11b409f9060807b48ac2358a7908d900ee82a80210016000c2c2927b0892161c09083aa8073007401084f7000604442f640358016415422840318096000a010c01f00060bfc00583ea803f018400140098012000a00dc4ab0035002e00588d30005002e005801d10de222482186670f0e13f400f8141004205ec01b8173090a559406640218a2a00c200fc007002e002c22e401d8006004c004c1870011005e0018015002e004c004c0090006006c045401780420054019870b0006005c255866101060b2c0558096802f145403a400b802e007400d84c5003e452c005401d802e0074005c01309ca205409e825d0076002a00ec1130005005e00b86bf003a00cc0018007007200f400d914b0026074c01a403d8072005c35f801d000e00cc0018029006a004c0c381d88073005c35f801d000e00cc262801f005200d42828012806b160403d401f80da061c00f402983a6000a00fc01b00da102429f4017802e1b0c014801d803e007400a800300d2017c018401f8c3e000c393801f05fe00dc5094029800600a42c0801f0092004a014c033000625a4014801309f2074c00385108053149c001401f8b02004c0c38064802f13f42fe8003002e2ab48e1852723f6001c444801326e621e49b240178c3e00cc91580410e4e08ba005c007000613940408889010a074c43c95110eaa4dcc28889c503410016015829300d5000e002922b000e005c171801f001604c444488790e8201bc00282e30066000c2c28597215e2c5a001c00b0bfa005c00f8003000a0b8c098888d104e00cc44488790e82222c41280db008a223c3c386b704ba187c0c385150c86130429c8cdb007a240447e80d309d60e9c69893e700b21db461f810d011e05da00fc01f00150016005801f005200d40018001000a061c83480ad0006061c01480350a8e00043c94029802e187c00580030052223444488790e8200e407a82e3000e011c5098603152d011e8c483750036112a01cc00b003a00e400382168073013c0ac80170c3e002c00e87270152352c0278a8c806b00e401b8034808b187c18d85a110bd00f642f812d055d00e600b800b00520b8c35b888b104a223441390bf0f52187c2fe8003030e145433882931092470438b82650c8e07a405a859f0aea3c1441b80391e0627ac3ab4035800600d4039953a806b002c00b8029111221e43a082e3111a209c2fe830b006a0a5c14a8007113e226c19787df007a106c42f805b055d00f62c290af190500d6005801705c61adc2fe86eb0b0a4c3c6724029802e000c88691c3026213f48348b84802f001c005809b002e00cc01a8077062e48ac015401785c600a407a806b0056005c42b803d0e2d005e00180292942018c07a802b00d6002c03b81872a3a00fc35e809b21b6209401e871720261b8442982e10f5a470405985010c6601c400b82d508524a5201ec5850b2e42bc012403980060a4c35e8621001617f40c38515104e046c38b40298126002c04d85fd000601fc0ac806b01e2514c037400b8016001c026400b8016001c014400ba616002c00cc00707d5002e07a803305c6000c002800109fa04c44468827217e1adc28a8007001613a441187f307d211942ff829323821c5c00c80c72971002e00384fd0262222487b818702ae04f44a184d50cd2174c23183e90262222c412888d104e42fc3d486b70c3e061c28a867105261c5c00c8f0704ca16842ba4003806e001c00580030a16004c01c8033002a0084057806505d603e42a8927b05c600f40318095012214d201ec03300be1e6c67140398016000c28584eb002600e4023805d007a001c02684e500c500f603381bd000e00f44379089111201440298456807b00f45de84e5071100f630f805726b634ac01e804480cf001c261815900fa1394029c21506b5011e003850b0026124c00784c302b201f44ad86b7111620940378d2b013e1b7a01cc0070016000c285845509d6004c01c846f1fe2003c3ed84c302b201f47f181c303aa15841ba82ec8073001c00580030a16004c02e800f0986056403e81d512b6015c30f85611a560bb41ed88ed1119000e005801b00da000c043930b0026001c4fd8699001e0564023803900f9008e2c2927b0891002e0058023000e10cc08283cf0142108c80840238016004c00d9009196e00540038013006e) (q (ReplayFast.packedGroup 1 0x1c000800b00990006000800b000e00a400880090026139401b800d0c42003c0018005005600948718587007e1b34319923480231a7c012400d8016) (ReplayFast.packedGroup 0 0x86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34941 : (runProg 6 (evenMask 217) (s34941,get4 s34941 0) p34941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s34941 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R (R Z7842 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z4716,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5817,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u53 Z2758 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3878,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1173,Z5183,Z1173,Z1173⟩,⟨Z2233,Z6054,Z2233,Z2233⟩,⟨(R u121 Z2934 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4259 u26 26),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1435,(R (R Z5313 u26 26) u91 91),Z1435,Z1435⟩,⟨Z2428,Z6426,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7422 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4596,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1789,(R Z5482 u91 91),Z1789,Z1789⟩,⟨Z2663,(R (R Z6805 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3427,(R (R Z7632 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3745,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),Z5070,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z2072 102),Z5837,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2810 53),(R (R (R Z7052 u64 64) u74 74) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4128 u26 26),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),(R Z5207 u26 26),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2265 u42 42),(R (R Z6134 u31 31) u74 74),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z2973 121),(R Z7239 u31 31),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4301 u26 26),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1490,(R Z5339 u26 26),Z1490,Z1490⟩,⟨Z2465,(R Z6518 u110 110),Z2465,Z2465⟩,⟨(R (R Z3209 u94 94) u110 110),Z7468,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R Z885 u26 26),Z4632,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1831 4),(R Z5501 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,(R (R Z6882 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3503,(R (R Z7687 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R Z5096 u91 91),Z1100,Z1100⟩,⟨(R u121 Z2126 121),Z5854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,(R Z7113 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z335 4),Z4170,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1251 57),Z5231,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2287,Z6222,Z2287,Z2287⟩,⟨(R u57 Z3011 57),(R Z7287 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4348 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1638 96),(R Z5399 u26 26),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3325,(R Z7528 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z922,Z4661,Z922,Z922⟩,⟨(R u53 Z1888 53),Z5566,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2710,(R (R Z6916 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3578,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1151 u31 31),Z5166,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2207,Z5966,Z2207,Z2207⟩,⟨(R Z2909 u128 128),(R (R (R Z7171 u64 64) u74 74) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4222,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,Z5295,Z1349,Z1349⟩,⟨(R (R Z2346 u101 101) u110 110),Z6326,(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨(R Z3074 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4393,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5415 u26 26),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2608,Z6718,Z2608,Z2608⟩,⟨Z3375,(R (R Z7587 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z970,Z4688,Z970,Z970⟩,⟨(R u103 Z2012 103),Z5584,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2735 53),Z6956,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R (R Z7847 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1016 68),Z4722,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5821,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u117 Z2781 117),(R Z7031 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1179,Z5189,Z1179,Z1179⟩,⟨Z2237,(R Z6086 u110 110),Z2237,Z2237⟩,⟨(R u121 Z2938 121),Z7215,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4284 u26 26),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1444 u91 91),(R (R Z5323 u26 26) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u103 Z2435 103),(R (R Z6448 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7432,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4606,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1797 103),(R Z5488 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2668,(R Z6825 u110 110),Z2668,Z2668⟩,⟨Z3467,(R (R Z7642 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R Z5079 u26 26),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),(R Z7071 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4153,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1216 96),(R Z5215 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2270 106),(R Z6158 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2977 121),(R (R Z7253 u94 94) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4306 u26 26),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1498 u94 94),(R Z5387 u26 26),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2475 u64 64),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R (R Z7485 u64 64) u110 110) u128 128),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z892,Z4640,Z892,Z892⟩,⟨(R u4 Z1837 4),(R Z5505 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2695,(R Z6886 u74 74),Z2695,Z2695⟩,⟨Z3531,(R (R Z7711 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z5101 u91 91),Z1108,Z1108⟩,⟨(R (R u106 Z2183 106) u110 110),Z5858,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z2884 u64 64),(R Z7123 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4180,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2300,Z6246,Z2300,Z2300⟩,⟨(R u57 Z3015 57),(R (R Z7291 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4354 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5403 u26 26),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6690 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3333,(R (R Z7556 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z935,Z4665,Z935,Z935⟩,⟨(R u102 Z1963 102),Z5570,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2716,Z6929,Z2716,Z2716⟩,⟨Z3583,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3858,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1156,Z5171,Z1156,Z1156⟩,⟨Z2215,Z5982,Z2215,Z2215⟩,⟨(R u57 Z2917 57),Z7180,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z384,Z4232,Z384,Z384⟩,⟨(R Z1367 u31 31),Z5299,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R Z6346 u64 64) u128 128),(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨Z3088,(R (R Z7366 u31 31) u110 110),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z714 15),Z4402,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5423 u91 91),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2613,(R Z6734 u74 74),Z2613,Z2613⟩,⟨Z3382,(R Z7597 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z980 4),Z4696,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2022 103),Z5795,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2739 117),(R Z6972 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3637,(R (R Z7822 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3730,(R (R Z7852 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),Z4732,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2062 103),Z5828,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7035 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1185,(R Z5199 u26 26),Z1185,Z1185⟩,⟨Z2241,(R (R Z6100 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z2942 121),Z7221,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4290 u26 26),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1469 u31 31),(R Z5331 u26 26),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u103 Z2444 103),Z6470,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3178,Z7442,Z3178,Z3178⟩⟩,⟨⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5493 u91 91),Z1805,Z1805⟩,⟨Z2673,(R Z6845 u94 94),Z2673,Z2673⟩,⟨Z3472,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1081,(R Z5084 u26 26),Z1081,Z1081⟩,⟨(R u57 Z2102 57),Z5845,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2843 117),(R (R (R Z7081 u64 64) u74 74) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4162,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u96 Z1222 96),(R Z5219 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2276,Z6174,Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4316 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),(R Z5391 u26 26),(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨Z2485,(R (R Z6628 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3257,(R Z7491 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z905,Z4648,Z905,Z905⟩,⟨(R u68 Z1853 68),Z5555,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,Z6901,Z2700,Z2700⟩,⟨Z3539,(R (R Z7726 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u94 94),Z5112,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5865,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z2895,(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z352 4),Z4184,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,Z5285,Z1316,Z1316⟩,⟨Z2316,Z6282,Z2316,Z2316⟩,⟨(R u121 Z3036 121),Z7304,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4358 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1663 1),(R Z5407 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R (R Z6705 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3351,(R (R Z7566 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z944,Z4673,Z944,Z944⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5575,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u53 Z2722 53),(R Z6937 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,Z5175,Z1161,Z1161⟩,⟨Z2221,(R Z6014 u110 110),Z2221,Z2221⟩,⟨(R u57 Z2922 57),Z7189,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4244,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5304,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u15 Z2405 15),(R Z6386 u110 110),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3099 u128 128),(R (R Z7391 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4410,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u102 Z1750 102),(R Z5427 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2639,Z6751,Z2639,Z2639⟩,⟨Z3412,Z7616,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z987 4),Z4701,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5801,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u117 Z2745 117),Z6990,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3645,(R (R (R Z7829 u64 64) u110 110) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),Z5064,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z2067 102),Z5833,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7042 u74 74),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4124,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1195,(R Z5203 u26 26),Z1195,Z1195⟩,⟨Z2250,(R Z6114 u74 74),Z2250,Z2250⟩,⟨Z2946,(R Z7234 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z546,(R Z4294 u26 26),Z546,Z546⟩,⟨(R Z1473 u31 31),(R Z5335 u26 26),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2456,(R (R Z6492 u64 64) u128 128),Z2456,Z2456⟩,⟨Z3183,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z851 65),Z4626,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z5497 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,(R (R Z6862 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3493,(R (R Z7677 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5088 u91 91),Z1093,Z1093⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5850,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2847 117),(R (R (R Z7094 u64 64) u74 74) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4166,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1231,Z5227,Z1231,Z1231⟩,⟨(R u106 Z2281 106),(R Z6198 u31 31),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3001 57),(R (R Z7277 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4340 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1588 96),(R Z5395 u26 26),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2502 u110 110),Z6646,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R Z3261 u128 128),(R Z7508 u110 110),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z914,Z4654,Z914,Z914⟩,⟨(R u68 Z1860 68),Z5561,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,Z6909,Z2705,Z2705⟩,⟨Z3548,(R (R Z7731 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3829,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1127 u94 94),Z5159,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2193,Z5871,Z2193,Z2193⟩,⟨Z2904,(R (R (R Z7162 u64 64) u74 74) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z366 68),(R Z4192 u26 26),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1338 u74 74),Z5290,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2321,Z6298,Z2321,Z2321⟩,⟨Z3052,Z7329,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4364 u91 91),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5411 u26 26),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,(R (R Z6710 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3357,(R (R Z7577 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z966,Z4680,Z966,Z966⟩,⟨(R u103 Z2008 103),Z5580,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2728 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3596,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,Z5179,Z1165,Z1165⟩,⟨Z2225,(R Z6030 u74 74),Z2225,Z2225⟩,⟨(R u121 Z2930 121),Z7194,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4254 u26 26) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5308,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2413,(R (R Z6400 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3103 u128 128),(R (R Z7396 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4420,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1773,(R Z5476 u91 91),Z1773,Z1773⟩,⟨Z2659,Z6793,Z2659,Z2659⟩,⟨Z3418,(R (R Z7626 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z1002 68),Z4710,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,Z5811,Z2047,Z2047⟩,⟨Z2753,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2753,Z2753⟩,⟨Z3663,(R (R Z7836 u64 64) u128 128),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7843 u110 110),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),Z4717,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2055 u39 39),Z5818,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2760 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3879,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,Z5185,Z1176,Z1176⟩,⟨Z2234,Z6058,Z2234,Z2234⟩,⟨(R u121 Z2935 121),Z7202,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4278 u26 26),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1436,(R (R Z5319 u26 26) u91 91),Z1436,Z1436⟩,⟨(R u103 Z2429 103),(R Z6434 u110 110),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7423,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4598,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1790 u39 39),(R Z5484 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2665,(R Z6809 u31 31),Z2665,Z2665⟩,⟨Z3462,Z7637,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),Z5071,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2073,Z5838,Z2073,Z2073⟩,⟨(R u53 Z2817 53),(R Z7053 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z4130 u91 91),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u96 Z1210 96),(R Z5208 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2266 u42 42),(R Z6142 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2974 121),Z7243,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4302 u26 26),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u94 94),(R Z5382 u26 26),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2467,Z6526,Z2467,Z2467⟩,⟨Z3211,(R (R Z7473 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z887,Z4634,Z887,Z887⟩,⟨(R u4 Z1833 4),(R Z5502 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,(R (R Z6883 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3505,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z1101,(R Z5098 u91 91),Z1101,Z1101⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),(R (R Z7114 u74 74) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4172,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),Z5232,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2293,Z6226,Z2293,Z2293⟩,⟨(R u57 Z3012 57),(R Z7288 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4349 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1640 96),(R Z5400 u26 26),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6672 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3326,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z924,Z4662,Z924,Z924⟩,⟨(R u53 Z1891 53),Z5567,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2713,Z6917,Z2713,Z2713⟩,⟨Z3579,(R (R Z7750 u94 94) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3837,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1153 u31 31),Z5167,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2210,Z5970,Z2210,Z2210⟩,⟨(R Z2910 u128 128),(R (R (R Z7172 u64 64) u74 74) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4224,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1363 u31 31),Z5296,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2347 u101 101),Z6338,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R Z3075 u64 64),Z7350,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4396,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1736 u42 42),(R Z5416 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2609,Z6719,Z2609,Z2609⟩,⟨Z3376,(R (R Z7588 u31 31) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z973 4),Z4692,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2013 103),Z5789,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2736 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3620,(R (R (R Z7814 u64 64) u110 110) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R (R Z7848 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1018,Z4724,Z1018,Z1018⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5822,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7032 u110 110),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨Z2238,Z6090,Z2238,Z2238⟩,⟨(R u121 Z2939 121),Z7216,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4285 u26 26),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1447,(R (R Z5324 u26 26) u91 91),Z1447,Z1447⟩,⟨(R u103 Z2438 103),Z6450,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4608,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1799,(R Z5490 u91 91),Z1799,Z1799⟩,⟨Z2669,Z6826,Z2669,Z2669⟩,⟨Z3469,(R (R Z7648 u94 94) u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R Z5080 u26 26),Z1070,Z1070⟩,⟨(R u57 Z2097 57),Z5842,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2834 117),(R Z7076 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4156,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u96 Z1217 96),(R Z5216 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2271 106),(R Z6162 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4307 u26 26),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R Z5388 u26 26),Z1499,Z1499⟩,⟨(R Z2477 u64 64),(R Z6574 u31 31),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7486,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z895,Z4642,Z895,Z895⟩,⟨(R u4 Z1838 4),(R Z5506 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,(R Z6889 u74 74),Z2697,Z2697⟩,⟨Z3534,(R (R Z7717 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z5860,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R Z2885 u64 64),(R Z7126 u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4181,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5281,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2302,Z6266,Z2302,Z2302⟩,⟨(R u121 Z3026 121),(R (R Z7292 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4355 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5404 u26 26),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6694 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3335,(R (R Z7560 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z938,Z4668,Z938,Z938⟩,⟨(R u102 Z1966 102),Z5571,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2717,(R (R Z6931 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3585,(R (R Z7759 u94 94) u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1157,Z5172,Z1157,Z1157⟩,⟨Z2216,Z5986,Z2216,Z2216⟩,⟨(R u57 Z2918 57),Z7185,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,Z4233,Z387,Z387⟩,⟨Z1394,Z5300,Z1394,Z1394⟩,⟨Z2401,(R (R Z6348 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3092,(R Z7367 u31 31),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z716 15),Z4404,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u102 Z1744 102),(R Z5424 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2623,(R Z6741 u74 74),Z2623,Z2623⟩,⟨Z3384,(R (R Z7601 u31 31) u110 110),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z982 4),Z4698,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2023 103),Z5798,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2741 117),Z6976,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,(R (R Z7826 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R Z5057 u26 26),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2064 103),Z5830,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2786 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3914 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,(R Z5200 u26 26),Z1186,Z1186⟩,⟨Z2242,(R Z6102 u74 74),Z2242,Z2242⟩,⟨(R u121 Z2943 121),Z7224,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4291 u26 26),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1470 u31 31),(R Z5332 u26 26),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2450 u79 79),Z6482,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3179 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4618,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1808 103),(R Z5494 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2674,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2674,Z2674⟩,⟨Z3488,(R (R Z7666 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R Z5085 u26 26),Z1087,Z1087⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5847,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7084 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z281,Z4163,Z281,Z281⟩,⟨(R u96 Z1223 96),(R Z5220 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2278,Z6182,Z2278,Z2278⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7271 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4334 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z5392 u26 26),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2487,Z6630,Z2487,Z2487⟩,⟨(R Z3258 u128 128),(R Z7492 u31 31),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z908,Z4650,Z908,Z908⟩,⟨(R u68 Z1854 68),Z5556,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6902,Z2701,Z2701⟩,⟨Z3540,(R Z7728 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u94 94),Z5113,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z5866,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z2897,(R (R (R Z7151 u64 64) u74 74) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z353 4),Z4188,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5286,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2318,Z6286,Z2318,Z2318⟩,⟨(R u121 Z3037 121),Z7305,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z4359 u91 91),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5408 u26 26),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,(R (R Z6706 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3352,Z7567,Z3352,Z3352⟩⟩,⟨⟨Z947,Z4674,Z947,Z947⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5577,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u53 Z2724 53),Z6938,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1162,Z5176,Z1162,Z1162⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨(R u57 Z2927 57),Z7190,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1417 u26 26) u32 32),Z5305,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2407,Z6390,Z2407,Z2407⟩,⟨(R Z3100 u128 128),(R Z7392 u110 110),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4412,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u106 Z1752 106),(R Z5428 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2646,(R (R Z6763 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3413,(R (R Z7617 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z989 4),Z4704,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5803,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u117 Z2748 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3647,(R (R Z7831 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z5065,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z2068 102),Z5834,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2806,(R Z7047 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),(R Z4125 u26 26),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1198,(R Z5204 u26 26),Z1198,Z1198⟩,⟨Z2252,(R Z6118 u74 74),Z2252,Z2252⟩,⟨(R u57 Z2947 57),Z7235,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4296 u26 26),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1484,(R Z5336 u26 26),Z1484,Z1484⟩,⟨Z2458,(R Z6498 u31 31),Z2458,Z2458⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7458 u31 31),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4628,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R Z5498 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,(R (R Z6868 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3495,(R (R Z7681 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1094,(R Z5093 u91 91),Z1094,Z1094⟩,⟨(R u121 Z2121 121),Z5851,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7105 u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4167,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨(R u106 Z2282 106),Z6206,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3002 57),Z7281,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4342 u91 91),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1594,(R Z5396 u26 26),Z1594,Z1594⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6650 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3263,Z7509,Z3263,Z3263⟩⟩,⟨⟨Z915,Z4656,Z915,Z915⟩,⟨(R u68 Z1862 68),Z5562,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2706,Z6910,Z2706,Z2706⟩,⟨Z3550,(R (R Z7732 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3830,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1128 u94 94),Z5161,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z5954,Z2194,Z2194⟩,⟨(R Z2906 u128 128),(R (R (R Z7166 u64 64) u74 74) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4196 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5291,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2334,Z6302,Z2334,Z2334⟩,⟨Z3068,(R (R Z7331 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R Z4366 u91 91),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5412 u26 26),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R (R Z6712 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩,⟨⟨(R Z967 u91 91),Z4682,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2009 103),Z5581,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2729 53),Z6946,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3599,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,Z5180,Z1167,Z1167⟩,⟨Z2228,Z6034,Z2228,Z2228⟩,⟨(R u121 Z2931 121),(R Z7198 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4256 u26 26) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),Z5309,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2414 15),Z6402,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3104 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z758,Z4590,Z758,Z758⟩,⟨Z1779,(R Z5477 u91 91),Z1779,Z1779⟩,⟨Z2660,Z6798,Z2660,Z2660⟩,⟨Z3420,(R Z7628 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1004 68),Z4711,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2050,Z5812,Z2050,Z2050⟩,⟨(R u53 Z2754 53),(R (R Z7005 u31 31) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3691,(R Z7838 u110 110),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R Z7844 u110 110),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),Z4718,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2056 u38 38),Z5819,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2762 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3880,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,Z5187,Z1177,Z1177⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨(R u121 Z2936 121),Z7212,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R Z4280 u26 26),Z493,Z493⟩,⟨(R u96 Z1438 96),(R (R Z5320 u26 26) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u103 Z2432 103),Z6442,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7425 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4602,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z1792 103),(R Z5485 u91 91),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2666,Z6810,Z2666,Z2666⟩,⟨Z3463,Z7640,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R Z5073 u26 26) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2076,Z5839,Z2076,Z2076⟩,⟨(R u53 Z2819 53),(R (R (R Z7067 u64 64) u74 74) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4132 u91 91),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1212,(R Z5213 u91 91),Z1212,Z1212⟩,⟨(R Z2268 u42 42),(R Z6146 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7246,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4303 u26 26),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u94 94),(R Z5383 u26 26),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2469,(R (R Z6530 u64 64) u128 128),Z2469,Z2469⟩,⟨(R Z3232 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z888 u26 26),Z4636,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1834 4),(R Z5503 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R Z6884 u74 74),Z2693,Z2693⟩,⟨Z3527,(R Z7702 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3792,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R Z5099 u91 91),Z1103,Z1103⟩,⟨(R u106 Z2164 106),Z5856,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2881 u64 64),(R Z7115 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4176,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5233,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R (R Z6230 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u57 Z3013 57),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4352 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1649 96),(R Z5401 u26 26),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6686 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3327,(R Z7536 u31 31),Z3327,Z3327⟩⟩,⟨⟨Z928,Z4663,Z928,Z928⟩,⟨(R (R Z1893 u38 38) u39 39),Z5568,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨Z2714,Z6920,Z2714,Z2714⟩,⟨Z3581,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1154 u31 31),Z5168,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2212,Z5974,Z2212,Z2212⟩,⟨(R Z2911 u128 128),Z7173,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4228,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1364 u31 31),Z5297,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2351,Z6342,Z2351,Z2351⟩,⟨(R Z3077 u64 64),(R (R Z7352 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4398,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5417 u26 26),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2610,(R Z6721 u94 94),Z2610,Z2610⟩,⟨Z3378,(R (R Z7593 u94 94) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z976 4),Z4693,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2020 103),Z5792,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2737 117),Z6968,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3633,(R (R Z7816 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R (R (R Z7850 u64 64) u110 110) u128 128),(R u1 Z13 1)⟩,⟨Z1023,Z4727,Z1023,Z1023⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5824,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u117 Z2783 117),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3884,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1181,(R (R Z5193 u26 26) u91 91),Z1181,Z1181⟩,⟨Z2239,Z6094,Z2239,Z2239⟩,⟨(R u121 Z2940 121),(R Z7217 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4286 u26 26),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1453,(R (R Z5325 u26 26) u91 91),Z1453,Z1453⟩,⟨Z2439,(R Z6458 u31 31),Z2439,Z2439⟩,⟨Z3158,(R Z7435 u31 31),Z3158,Z3158⟩⟩,⟨⟨Z811,Z4612,Z811,Z811⟩,⟨(R u103 Z1802 103),(R Z5491 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2671,(R (R Z6828 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3470,(R Z7649 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5081 u26 26),Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z5843,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7077 u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4160,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1219 96),(R Z5217 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2274,(R (R (R Z6166 u64 64) u74 74) u128 128),Z2274,Z2274⟩,⟨(R u121 Z2979 121),(R (R Z7261 u31 31) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4310 u26 26),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,(R Z5389 u26 26),Z1509,Z1509⟩,⟨(R Z2478 u64 64),(R Z6578 u31 31),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3237 u31 31),(R (R Z7487 u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z899,Z4644,Z899,Z899⟩,⟨(R u68 Z1848 68),Z5552,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,(R Z6895 u74 74),Z2698,Z2698⟩,⟨Z3536,Z7721,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,Z5108,Z1115,Z1115⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5863,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z2891,(R (R (R Z7127 u64 64) u74 74) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z347 4),Z4182,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5282,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2304,Z6270,Z2304,Z2304⟩,⟨(R u121 Z3027 121),Z7295,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z644,(R Z4356 u91 91),Z644,Z644⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5405 u26 26),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2560,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2560,Z2560⟩,⟨Z3337,(R (R (R Z7563 u64 64) u110 110) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z940,Z4670,Z940,Z940⟩,⟨(R u102 Z1969 102),Z5573,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2718,Z6933,Z2718,Z2718⟩,⟨Z3586,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,Z5173,Z1158,Z1158⟩,⟨Z2217,(R Z5990 u94 94),Z2217,Z2217⟩,⟨(R u57 Z2920 57),Z7186,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4238,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1403,Z5301,Z1403,Z1403⟩,⟨Z2402,Z6350,Z2402,Z2402⟩,⟨Z3094,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z718 15),Z4406,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u106 Z1746 106),(R Z5425 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2634,(R (R (R Z6747 u64 64) u74 74) u128 128),Z2634,Z2634⟩,⟨Z3385,(R Z7602 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z984 4),Z4699,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5799,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u117 Z2742 117),Z6980,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,(R Z7827 u110 110),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1041 53),(R Z5058 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2065 103),Z5831,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7037 u74 74),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3954,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1189,(R Z5201 u26 26),Z1189,Z1189⟩,⟨Z2248,(R Z6106 u74 74),Z2248,Z2248⟩,⟨(R u121 Z2944 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4292 u26 26),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1471 u31 31),(R Z5333 u26 26),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,⟨(R Z3180 u64 64),(R Z7447 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4622,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z5495 u91 91),Z1815,Z1815⟩,⟨Z2675,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2675,Z2675⟩,⟨Z3489,(R (R Z7672 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R Z5086 u26 26),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5848,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2845 117),(R Z7092 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4164,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1226 96),(R Z5221 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2279 106),Z6186,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2999,(R Z7274 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R Z4336 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1581 96),(R Z5393 u26 26),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2498,(R Z6638 u110 110),Z2498,Z2498⟩,⟨(R Z3259 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z911,Z4652,Z911,Z911⟩,⟨(R u68 Z1857 68),Z5557,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,Z6905,Z2703,Z2703⟩,⟨Z3546,(R (R (R Z7729 u64 64) u110 110) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,Z5157,Z1125,Z1125⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨Z2898,(R (R (R Z7157 u64 64) u74 74) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z361 68),(R Z4190 u26 26),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u94 94),Z5288,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2319,(R (R Z6290 u64 64) u128 128),Z2319,Z2319⟩,⟨(R u121 Z3039 121),(R (R Z7306 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4360 u91 91),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u1 Z1668 1),(R Z5409 u26 26),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,(R (R Z6708 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3353,Z7575,Z3353,Z3353⟩⟩,⟨⟨Z950,Z4676,Z950,Z950⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5578,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u53 Z2725 53),Z6943,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,Z5177,Z1163,Z1163⟩,⟨Z2223,Z6022,Z2223,Z2223⟩,⟨(R u57 Z2928 57),Z7191,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1418 u26 26),Z5306,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u15 Z2408 15),Z6394,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3101 u128 128),(R (R (R Z7394 u64 64) u110 110) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4414,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5429 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2649,(R (R Z6778 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3415,Z7621,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z990 4),Z4705,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5807,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u117 Z2750 117),(R Z6995 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3649,(R (R Z7832 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),Z5067,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z2070 102),Z5835,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2807 53),(R Z7050 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z228,(R Z4126 u26 26),Z228,Z228⟩,⟨(R Z1203 u32 32),(R Z5205 u26 26),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2259,(R Z6122 u74 74),Z2259,Z2259⟩,⟨(R u57 Z2948 57),Z7236,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4298 u26 26),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R Z5337 u26 26),Z1485,Z1485⟩,⟨Z2461,Z6506,Z2461,Z2461⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z7460 u31 31) u64 64) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z859,Z4629,Z859,Z859⟩,⟨(R u4 Z1827 4),(R Z5499 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,(R (R Z6873 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3498,(R (R (R Z7684 u64 64) u110 110) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R Z5094 u91 91),Z1098,Z1098⟩,⟨(R u121 Z2123 121),Z5852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,(R (R (R Z7106 u64 64) u74 74) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z328 u79 79),Z4168,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1248 57),Z5229,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2284 106),Z6210,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3003 57),(R (R Z7282 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,(R Z4344 u91 91),Z599,Z599⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5397 u26 26),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6652 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3317,(R (R Z7511 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z916,Z4658,Z916,Z916⟩,⟨(R u68 Z1863 68),Z5563,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2707,Z6914,Z2707,Z2707⟩,⟨Z3574,(R (R (R Z7737 u31 31) u94 94) u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3832,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1129,Z5163,Z1129,Z1129⟩,⟨Z2196,(R Z5958 u74 74),Z2196,Z2196⟩,⟨(R Z2907 u128 128),(R (R Z7168 u74 74) u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4200,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5292,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2342 u101 101) u110 110),Z6306,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨Z3072,Z7340,Z3072,Z3072⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),Z4388,(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨(R Z1706 u101 101),(R Z5413 u26 26),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2602,(R Z6713 u74 74),Z2602,Z2602⟩,⟨Z3372,Z7582,Z3372,Z3372⟩⟩,⟨⟨(R Z968 u91 91),Z4684,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2010 103),Z5582,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2731 53),Z6947,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3601,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1169,Z5181,Z1169,Z1169⟩,⟨Z2230,Z6046,Z2230,Z2230⟩,⟨(R u121 Z2932 121),Z7199,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4257 u26 26),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1432 96),Z5310,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2417 15),Z6406,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7410 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4592,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1787 u39 39),(R Z5479 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2661,Z6799,Z2661,Z2661⟩,⟨Z3422,(R (R (R Z7629 u64 64) u110 110) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1006 68),Z4712,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5813,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u53 Z2755 53),(R Z7006 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3692,(R (R (R Z7839 u64 64) u110 110) u128 128),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),Z4720,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5820,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u117 Z2780 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3881,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1178,Z5188,Z1178,Z1178⟩,⟨Z2236,Z6078,Z2236,Z2236⟩,⟨(R u121 Z2937 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4282 u26 26),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1439 96),(R (R Z5321 u26 26) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2433,(R (R Z6446 u64 64) u128 128),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7430 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4604,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1796 103),(R Z5486 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2667,(R (R Z6817 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3465,Z7641,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z5074 u26 26),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z5840,Z2083,Z2083⟩,⟨(R u53 Z2821 53),(R Z7070 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4134,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1213 96),(R Z5214 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2269 106),(R (R Z6154 u74 74) u110 110),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2976 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4304 u26 26),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u94 94),(R Z5386 u26 26),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,(R (R Z6532 u64 64) u128 128),Z2472,Z2472⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z890 u26 26),Z4638,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1836 4),(R Z5504 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,(R Z6885 u74 74),Z2694,Z2694⟩,⟨Z3530,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R Z5100 u91 91),Z1105,Z1105⟩,⟨(R u106 Z2176 106),Z5857,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2883 u64 64),(R (R (R Z7117 u64 64) u74 74) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4178,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2299,(R (R Z6232 u64 64) u128 128),Z2299,Z2299⟩,⟨(R u57 Z3014 57),Z7290,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4353 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5402 u26 26),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6688 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z930,Z4664,Z930,Z930⟩,⟨(R u102 Z1962 102),Z5569,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2715,Z6924,Z2715,Z2715⟩,⟨Z3582,(R (R Z7755 u94 94) u110 110),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1155 u31 31),Z5170,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2214,Z5978,Z2214,Z2214⟩,⟨(R u57 Z2914 57),Z7176,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1366 u31 31),Z5298,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R Z6345 u64 64) u128 128),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3086,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z712 15),Z4400,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u106 Z1740 106),(R Z5422 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2611,(R (R Z6730 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3380,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z978 4),Z4694,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2021 103),Z5794,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2738 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3635,(R (R Z7817 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),Z4730,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2061 103),Z5826,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2784 117),Z7034,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R Z5194 u26 26),Z1182,Z1182⟩,⟨Z2240,(R (R Z6098 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2941 121),Z7220,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z517,(R Z4288 u26 26),Z517,Z517⟩,⟨Z1455,(R (R Z5326 u26 26) u91 91),Z1455,Z1455⟩,⟨(R u103 Z2441 103),Z6466,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3177,Z7439,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z814 1),Z4614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1803 103),(R Z5492 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2672,(R (R Z6838 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3471,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1078,(R Z5082 u26 26),Z1078,Z1078⟩,⟨(R u57 Z2100 57),Z5844,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2836 117),(R Z7080 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4161,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1221,(R Z5218 u91 91),Z1221,Z1221⟩,⟨Z2275,(R (R (R Z6168 u64 64) u74 74) u128 128),Z2275,Z2275⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7262 u31 31),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4312 u26 26),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5390 u26 26),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R Z2479 u64 64),(R (R (R Z6600 u31 31) u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3256,(R (R Z7488 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z901,Z4646,Z901,Z901⟩,⟨(R u68 Z1851 68),Z5554,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,(R (R (R Z6900 u64 64) u74 74) u128 128),Z2699,Z2699⟩,⟨Z3538,(R (R Z7722 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,Z5109,Z1118,Z1118⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5864,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2892,(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z351 4),Z4183,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),Z5283,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2313,(R Z6278 u110 110),Z2313,Z2313⟩,⟨(R u121 Z3028 121),Z7299,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4357 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5406 u26 26),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2576,Z6702,Z2576,Z2576⟩,⟨Z3341,(R (R Z7565 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z942,Z4672,Z942,Z942⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5574,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u53 Z2721 53),Z6934,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,Z5174,Z1160,Z1160⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨(R u57 Z2921 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨Z2404,Z6354,Z2404,Z2404⟩,⟨Z3098,(R (R Z7387 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z720 15),Z4408,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5426 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2635,Z6750,Z2635,Z2635⟩,⟨Z3388,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z986 4),Z4700,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5800,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u117 Z2743 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3644,(R Z7828 u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),Z5059,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2066 103),Z5832,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2788 117),(R Z7038 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4122,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1192,(R Z5202 u26 26),Z1192,Z1192⟩,⟨Z2249,(R Z6110 u74 74),Z2249,Z2249⟩,⟨(R u121 Z2945 121),Z7227,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4293 u26 26),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1472,(R Z5334 u26 26),Z1472,Z1472⟩,⟨Z2455,(R (R Z6490 u64 64) u128 128),Z2455,Z2455⟩,⟨(R Z3182 u64 64),(R (R Z7449 u94 94) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4624,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5496 u91 91),Z1818,Z1818⟩,⟨Z2677,Z6860,Z2677,Z2677⟩,⟨Z3491,(R Z7674 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R Z5087 u26 26),Z1090,Z1090⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5849,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7093 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4165,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1228 96),Z5226,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2280 106),Z6190,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3000 57),Z7276,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4338 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1583 96),(R Z5394 u26 26),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6642,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R Z3260 u128 128),Z7507,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z913,Z4653,Z913,Z913⟩,⟨(R u68 Z1859 68),Z5559,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,(R Z6908 u31 31),Z2704,Z2704⟩,⟨Z3547,Z7730,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3828,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1126 u94 94),Z5158,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2191,Z5870,Z2191,Z2191⟩,⟨Z2901,(R Z7161 u74 74),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z365 68),(R Z4191 u26 26),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5289,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2320,(R (R Z6292 u64 64) u128 128),Z2320,Z2320⟩,⟨(R Z3050 u91 91),(R (R Z7319 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R Z4362 u91 91),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5410 u26 26),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,(R (R Z6709 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3355,Z7576,Z3355,Z3355⟩⟩,⟨⟨(R Z964 u91 91),Z4678,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5579,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u53 Z2726 53),Z6944,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3595,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1164,Z5178,Z1164,Z1164⟩,⟨Z2224,(R (R Z6026 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z2929 57),(R Z7193 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4252,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1419 u32 32),Z5307,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2411 15),(R (R Z6398 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3102,Z7395,Z3102,Z3102⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4416,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨Z1765,(R Z5475 u91 91),Z1765,Z1765⟩,⟨Z2658,(R (R Z6792 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3417,(R (R Z7622 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z999 68),Z4709,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,⟨(R u117 (R Z2752 u101 101) 117),(R (R Z6997 u94 94) u110 110),(R u117 (R Z2752 u101 101) 117),(R u117 (R Z2752 u101 101) 117)⟩,⟨Z3651,Z7835,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),Z5069,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z2071 102),Z5836,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2808 53),(R Z7051 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4127 u26 26),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),(R Z5206 u26 26),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u42 42),(R Z6126 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2951 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4300 u26 26),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,(R Z5338 u26 26),Z1487,Z1487⟩,⟨Z2463,Z6510,Z2463,Z2463⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z7467 u64 64) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z864,Z4630,Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z5500 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2683,Z2683⟩,⟨Z3501,(R (R Z7686 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R Z5095 u91 91),Z1099,Z1099⟩,⟨(R u121 Z2125 121),Z5853,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2869,(R Z7112 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z334,Z4169,Z334,Z334⟩,⟨(R u57 Z1250 57),Z5230,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2285,(R Z6218 u110 110),Z2285,Z2285⟩,⟨(R u57 Z3010 57),(R (R Z7286 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4346 u91 91),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 Z1637 96),(R Z5398 u26 26),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6666,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3319,(R (R Z7521 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z917,Z4660,Z917,Z917⟩,⟨(R u68 Z1864 68),Z5564,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2709,Z6915,Z2709,Z2709⟩,⟨Z3575,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3833,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,Z5165,Z1135,Z1135⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨Z2908,(R (R (R (R Z7169 u64 64) u74 74) u110 110) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z372 68),Z4220,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1343,Z5294,Z1343,Z1343⟩,⟨(R (R Z2345 u101 101) u110 110),Z6322,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R Z3073 u64 64),Z7341,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4392,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,(R Z5414 u26 26),Z1712,Z1712⟩,⟨Z2607,Z6717,Z2607,Z2607⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩,⟨⟨(R Z969 u91 91),Z4686,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2011 103),Z5583,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2732 53),(R Z6949 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3603,(R (R (R Z7795 u31 31) u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,Z5182,Z1172,Z1172⟩,⟨Z2232,Z6050,Z2232,Z2232⟩,⟨(R u121 Z2933 121),Z7200,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4258 u26 26),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1433 96),Z5312,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2420 15),(R Z6414 u31 31),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7421,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4594,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1788 u39 39),(R Z5481 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2662,Z6803,Z2662,Z2662⟩,⟨Z3424,(R (R Z7631 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1008 68),Z4714,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5814,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u53 Z2757 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3696,(R (R Z7841 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34941 ok34941)
