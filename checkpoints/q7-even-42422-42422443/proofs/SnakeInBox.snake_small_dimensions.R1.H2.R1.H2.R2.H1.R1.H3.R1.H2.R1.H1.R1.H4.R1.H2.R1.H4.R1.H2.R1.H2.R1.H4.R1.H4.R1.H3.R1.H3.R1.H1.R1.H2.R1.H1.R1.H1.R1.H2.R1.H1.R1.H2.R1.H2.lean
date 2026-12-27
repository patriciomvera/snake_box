import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s23744 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13691297868) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 9298239994716249522262) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 127555697705016) (lf 62128917192781) (lf 62128917192781)) (lf 1085497268139327664)) (node (node (lf 10403045515) (lf 16107044892) (lf 10403045515) (lf 10403045515)) (node (lf 837768498751226002) (lf 7305586271203111387150) (lf 837768498751226002) (lf 837768498751226002)) (lf 66526426882133) (lf 1121530463204868280)) (node (node (lf 83418980732527781374738436) (lf 16912449580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308721) (lf 114359142055956) (lf 12819308721) (lf 12819308721)) (lf 1013431976714698912) (lf 3457325)) (node (node (lf 4228128791) (lf 138550948364346) (lf 4228128791) (lf 4228128791)) (node (lf 647243) (lf 101165807632416) (lf 647243) (lf 647243)) (lf 1958125) (lf 3359083))) (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 2056412) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353741) (lf 118760007204926) (lf 132506252353741) (lf 132506252353741)) (lf 2023635)) (node (node (lf 3154255887) (lf 1135019264605519900) (lf 3154255887) (lf 3154255887)) (node (lf 1098977826827436180) (lf 96766553096206) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 123709622509721) (lf 210015244697710)) (node (node (lf 117657945956486) (lf 1144052852273938476) (lf 117657945956486) (lf 117657945956486)) (node (lf 1613893) (lf 999895884366217238) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 3391803)) (node (node (lf 11476967587) (lf 17046683732) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 14899478560) (lf 121509793849485) (lf 121509793849485)) (lf 8389500973) (lf 3408249))) (node (node (node (lf 1237127) (lf 1135033558861054054) (lf 1237127) (lf 1237127)) (node (lf 96218744414351) (lf 693631312455745548) (lf 96218744414351) (lf 96218744414351)) (node (lf 117661905731730) (lf 14765719640) (lf 117661905731730) (lf 117661905731730)) (lf 2072821)) (node (node (lf 3288473613) (lf 1144031961552699420) (lf 3288473613) (lf 3288473613)) (node (lf 11584834534455804051498) (lf 14899331086) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 138553499295948) (lf 3383707)) (node (node (lf 14563877015) (lf 1116988373153251374) (lf 14563877015) (lf 14563877015)) (node (lf 127007486189767) (lf 14765178902) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755017) (lf 3490125)) (node (node (lf 127005338427555) (lf 136355548954736) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898083468) (lf 96768163708966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735087) (lf 3408255))) (node (node (node (lf 1253521) (lf 139646432804892) (lf 1253521) (lf 1253521)) (node (lf 11215841098488869093392) (lf 990896381021896716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 135804250415303) (lf 2039929)) (node (node (lf 1204243) (lf 12080021548) (lf 1204243) (lf 1204243)) (node (lf 68723570860077) (lf 90169885884436) (lf 68723570860077) (lf 68723570860077)) (lf 53332287299617) (lf 3293461)) (node (node (lf 102264984453258) (lf 9298086853637220974644) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973352521) (lf 10335256602) (lf 5973352521) (lf 5973352521)) (lf 16712016073) (lf 3440987)) (node (node (lf 11342766245) (lf 9298239979323086733370) (lf 11342766245) (lf 11342766245)) (node (lf 131406606491847) (lf 107763951239216) (lf 131406606491847) (lf 131406606491847)) (lf 62129722695761) (lf 1105964)))) (node (node (node (node (lf 1138821) (lf 1089620) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 16845553686) (lf 12550758539) (lf 12550758539)) (node (lf 101553901283135817486237712) (lf 120959432949820) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958515)) (node (node (lf 13624369291) (lf 918836583665713180) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 5903651735997144842254) (lf 33538930286629) (lf 33538930286629)) (lf 66526426882073) (lf 2072701)) (node (node (lf 810731505810817156) (lf 1116994970222805036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954111648) (lf 14899380244) (lf 104465954111648) (lf 104465954111648)) (lf 15906709669) (lf 3440943)) (node (node (lf 4228079631) (lf 131955086458956) (lf 4228079631) (lf 4228079631)) (node (lf 13758980235) (lf 10737909792) (lf 13758980235) (lf 13758980235)) (lf 2056431) (lf 3285391))) (node (node (node (lf 172037) (lf 963872583764852794) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169894) (lf 16846225512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353681) (lf 7674737355146901635140) (lf 132506252353681) (lf 132506252353681)) (lf 1728691)) (node (node (lf 113811198713999) (lf 1080977167783411740) (lf 113811198713999) (lf 113811198713999)) (node (lf 11511308765289616048152) (lf 120955809005582) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 136904298930329) (lf 1720444884563640382)) (node (node (lf 2214797335) (lf 102266258800686) (lf 2214797335) (lf 2214797335)) (node (lf 11953868503918762827780) (lf 10066821142) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 131407277777095) (lf 3522875)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (node (lf 130306960662733) (lf 101166076067876) (lf 130306960662733) (lf 130306960662733)) (lf 16175177933) (lf 3506553))) (node (node (node (lf 598033) (lf 98959536521244) (lf 598033) (lf 598033)) (node (lf 131404458745999) (lf 720652910220017676) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 15571058792) (lf 1761367) (lf 1761367)) (lf 8523817079)) (node (node (lf 5436219409) (lf 1117019159478976540) (lf 5436219409) (lf 5436219409)) (node (lf 11584834533905444192282) (lf 82473304375316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16913244364) (lf 3260681)) (node (node (lf 12416458905) (lf 9371981913024715604014) (lf 12416458905) (lf 12416458905)) (node (lf 8486430125394151096454) (lf 720660606801412122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282196226605859799080) (lf 3244369)) (node (node (lf 1035923583082487942) (lf 139654620758136) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551566) (lf 104464745218086) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16175194319) (lf 1105925))) (node (node (node (lf 1646745) (lf 837768490630152220) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 118756651761676) (lf 11879702673) (lf 11879702673)) (lf 122609976631447) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 1080962874132037676) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810909) (lf 855765297222090772) (lf 68723570810909) (lf 68723570810909)) (lf 123710025212121) (lf 3293463)) (node (node (lf 33537319477275) (lf 9298122882434240004148) (lf 33537319477275) (lf 33537319477275)) (node (lf 14027399367) (lf 108861986488346) (lf 14027399367) (lf 14027399367)) (lf 9150666052579047833768) (lf 3318163)) (node (node (lf 11879653541) (lf 1135020364117213262) (lf 11879653541) (lf 11879653541)) (node (lf 8191291231262545068174) (lf 14765391920) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 111225344864161882050265136) (lf 1144009971790233646)))) (node (node (node (node (lf 1138823) (lf 15436128358) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 16845684774) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858316945) (lf 120960775290940) (lf 114912858316945) (lf 114912858316945)) (lf 811091)) (node (node (lf 80999653353768227677749252) (lf 1080966172666970140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568025198314593337364) (lf 84671925010446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 66526426865737) (lf 208915598770236)) (node (node (lf 98966248267908) (lf 1135020364117164076) (lf 98966248267908) (lf 98966248267908)) (node (lf 104465954111648) (lf 990876590483390486) (lf 104465954111648) (lf 104465954111648)) (lf 134156258181316) (lf 3244337)) (node (node (lf 6509830173) (lf 123159127523406) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921869) (lf 107762877497376) (lf 44535388921869) (lf 44535388921869)) (lf 2056363) (lf 3482023))) (node (node (node (lf 1220741) (lf 1035940073407561804) (lf 1220741) (lf 1220741)) (node (lf 97318524510375) (lf 5682263784414951669772) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906966672) (lf 14899773508) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8121131093)) (node (node (lf 927837190414786694) (lf 117653516222492) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416622745) (lf 104463134605326) (lf 12416622745) (lf 12416622745)) (lf 1117012018962432152) (lf 1148555360443678910)) (node (node (lf 3825410069) (lf 126455514972206) (lf 3825410069) (lf 3825410069)) (node (lf 1630279) (lf 107762206408726) (lf 1630279) (lf 1630279)) (lf 1108016365787996358) (lf 3195205)) (node (node (lf 12148088997) (lf 131956428636256) (lf 12148088997) (lf 12148088997)) (node (lf 121509793800333) (lf 990896382632509476) (lf 121509793800333) (lf 121509793800333)) (lf 7584211047) (lf 3391869))) (node (node (node (lf 1187975) (lf 113254932512796) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651726) (lf 87970325725196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12618104419557713690646) (lf 8523800663)) (node (node (lf 14026940559) (lf 1144046255204073500) (lf 14026940559) (lf 14026940559)) (node (lf 1126004372998078618) (lf 999883789603913748) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 140202833862863) (lf 3244301)) (node (node (lf 3959660571) (lf 117659824472116) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 87971265249306) (lf 1646665) (lf 1646665)) (lf 136905372803303) (lf 3424599)) (node (node (lf 3825541159) (lf 9298086856935755857978) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300559) (lf 14899527718) (lf 114912858300559) (lf 114912858300559)) (lf 16040911023) (lf 1105948))) (node (node (node (lf 1006739467) (lf 1144013269854748700) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026295952) (lf 127552744914956) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 9076798002144061571270) (lf 136905641238745)) (node (node (lf 12013723795) (lf 13690830892) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705583) (lf 9932603412) (lf 69823216705583) (lf 69823216705583)) (lf 123710025179297) (lf 3178785)) (node (node (lf 18143888187405) (lf 9372080995515052818484) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 118757591285786) (lf 14564270277) (lf 14564270277)) (lf 892971) (lf 3514795)) (node (node (lf 15637815465) (lf 1144031961552699476) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092016033906830) (lf 12348522552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057856721) (lf 1008905281503756340)))) (node (node (node (node (lf 1204363) (lf 16107233392) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 2056252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573265) (lf 1818684) (lf 123709085573265) (lf 123709085573265)) (lf 2056437)) (node (node (lf 918813498284261508) (lf 927853678659469340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 828761849185206420) (lf 87970459942926) (lf 828761849185206420) (lf 828761849185206420)) (lf 103972048106303450790821912) (lf 139105000128748)) (node (node (lf 10256777027746147745798) (lf 1135024762163740716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 999887088273063958) (lf 13356277955) (lf 13356277955)) (lf 134156257886372) (lf 3227961)) (node (node (lf 15100813457) (lf 15033172052) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082885) (lf 118757993938976) (lf 114912724082885) (lf 114912724082885)) (lf 8389533805) (lf 3424627))) (node (node (node (lf 188423) (lf 136348368306260) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 990873291277369356) (lf 97318524477583) (lf 97318524477583)) (node (lf 696403) (lf 127556637229126) (lf 696403) (lf 696403)) (lf 7852433461)) (node (node (lf 2214731791) (lf 136347495596060) (lf 2214731791) (lf 2214731791)) (node (lf 16711622809) (lf 114358739402766) (lf 16711622809) (lf 16711622809)) (lf 23220338714) (lf 3162371)) (node (node (lf 5973155865) (lf 139649654702126) (lf 5973155865) (lf 5973155865)) (node (lf 56630687948871) (lf 999913476552523798) (lf 56630687948871) (lf 56630687948871)) (lf 1908841) (lf 3162439)) (node (node (lf 56628003266595) (lf 131956831289446) (lf 56628003266595) (lf 56628003266595)) (node (lf 8117504253868195217548) (lf 118758262374436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523735143) (lf 3506557))) (node (node (node (lf 1187973) (lf 126450682658844) (lf 1187973) (lf 1187973)) (node (lf 26941189365777) (lf 855760899175579660) (lf 26941189365777) (lf 26941189365777)) (lf 119311441748119) (lf 16712130775)) (node (node (lf 11879587985) (lf 810743593928343596) (lf 11879587985) (lf 11879587985)) (node (lf 33539064504365) (lf 7969714097152671875092) (lf 33539064504365) (lf 33539064504365)) (lf 139653010940110) (lf 3162383)) (node (node (lf 102264984453258) (lf 138550545711156) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047028807) (lf 96767358402586) (lf 7047028807) (lf 7047028807)) (lf 136904835915945) (lf 3211609)) (node (node (lf 7046766629) (lf 8265105217603160948794) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945487) (lf 122057602334768) (lf 122609573945487) (lf 122609573945487)) (lf 9372026984762097385646) (lf 138547391594524))) (node (node (node (lf 9597722763) (lf 688156) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 5682272792713718054926) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061472918) (lf 1121531563521933528)) (node (node (lf 7748434236364146507923) (lf 15033172012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 990899680093700116) (lf 17114325179) (lf 17114325179)) (lf 123709890896033) (lf 3260709)) (node (node (lf 2214813719) (lf 123157785346106) (lf 2214813719) (lf 2214813719)) (node (lf 15638143177) (lf 127553684439066) (lf 15638143177) (lf 15638143177)) (lf 811083) (lf 3457383)) (node (node (lf 3959791659) (lf 1144050653250650196) (lf 3959791659) (lf 3959791659)) (node (lf 53331750412361) (lf 118759604551736) (lf 53331750412361) (lf 53331750412361)) (lf 1085498367919587536) (lf 12482723845))))) (node (node (node (node (node (lf 286731) (lf 13691314252) (lf 286731) (lf 286731)) (node (lf 12550791339) (lf 9298276023513268551766) (lf 12550791339) (lf 12550791339)) (node (lf 53331750395921) (lf 120959030247484) (lf 53331750395921) (lf 53331750395921)) (lf 974965)) (node (node (lf 11476787339) (lf 16643981340) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 990874390923231246) (lf 1482805) (lf 1482805)) (lf 48934106603545) (lf 2072827)) (node (node (lf 83418980840614172431630340) (lf 17046683692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308705) (lf 118757188632596) (lf 12819308705) (lf 12819308705)) (lf 1013431976446263456) (lf 3522861)) (node (node (lf 4228128783) (lf 139650460008506) (lf 4228128783) (lf 4228128783)) (node (lf 614467) (lf 855771894291857440) (lf 614467) (lf 614467)) (lf 2056429) (lf 3391851))) (node (node (node (lf 1597603) (lf 16912539772) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 1818723) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 14765506622) (lf 123709085556881) (lf 123709085556881)) (lf 2023603)) (node (node (lf 5301739535) (lf 113255335444508) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296204436) (lf 7305739393590442262542) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 136903762043081) (lf 1720444884563640382)) (node (node (lf 117657878806662) (lf 98967723868206) (lf 117657878806662) (lf 117657878806662)) (node (lf 97926090784102505085681668) (lf 96767089967126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 108203214782563847118798886) (lf 3440955)) (node (node (lf 12013838499) (lf 123159664394326) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 127554087092256) (lf 121510062301381) (lf 121510062301381)) (lf 7315497005) (lf 3424633))) (node (node (node (lf 1368199) (lf 1144046255673950320) (lf 1368199) (lf 1368199)) (node (lf 105015105904783) (lf 7010456379322219577356) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 14899937368) (lf 48933972254741) (lf 48933972254741)) (lf 16980549813)) (node (node (lf 5435957261) (lf 1080987063388209180) (lf 5435957261) (lf 5435957261)) (node (lf 11584834534455804051482) (lf 127552879132686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15034196172) (lf 3178761)) (node (node (lf 10805780629) (lf 8265105211006091182126) (lf 10805780629) (lf 10805780629)) (node (lf 118211393151171) (lf 1044957169407819798) (lf 118211393151171) (lf 118211393151171)) (lf 66527500754985) (lf 3440975)) (node (node (lf 783718705347707014) (lf 138554572243056) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1695823) (lf 101166210285606) (lf 1695823) (lf 1695823)) (lf 7449731119) (lf 3441023))) (node (node (node (lf 1384593) (lf 11677319196) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 999903580276637708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 119311441649815) (lf 66528440164409)) (node (node (lf 1543675923) (lf 927840484519739436) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860061) (lf 91269397528596) (lf 68723570860061) (lf 68723570860061)) (lf 193520556769360) (lf 3326229)) (node (node (lf 102264984453258) (lf 1116991671688134708) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047094345) (lf 990896381961420826) (lf 7047094345) (lf 7047094345)) (lf 16712016041) (lf 3473755)) (node (node (lf 11879653543) (lf 9298276008120105762874) (lf 11879653543) (lf 11879653543)) (node (lf 122609439662223) (lf 108863462883376) (lf 122609439662223) (lf 122609439662223)) (lf 62129454063665) (lf 138547391594540)))) (node (node (node (node (lf 1204357) (lf 14362386518) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 16845586458) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901350691461298454544) (lf 13153894460) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974947)) (node (node (lf 7453250302387237781643) (lf 927843783054671900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 7010456380421731205134) (lf 33538930286613) (lf 33538930286613)) (lf 53332287332425) (lf 208915598835820)) (node (node (lf 83572884127876) (lf 1135009369000722476) (lf 83572884127876) (lf 83572884127876)) (node (lf 12752191664) (lf 127553281785876) (lf 12752191664) (lf 12752191664)) (lf 16443580581) (lf 3457327)) (node (node (lf 4228046863) (lf 139651667968076) (lf 4228046863) (lf 4228046863)) (node (lf 13893198019) (lf 990896382364074016) (lf 13893198019) (lf 13893198019)) (lf 1958091) (lf 3375473))) (node (node (node (lf 303109) (lf 963872580610506759) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169870) (lf 5460875833932270125068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906966728) (lf 990900782826569796) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1126035163149123762)) (node (node (lf 783705509597364358) (lf 1117005965339246620) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1405189058262794264) (lf 9529950222) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1117015867454570696) (lf 140204310257855)) (node (node (lf 3825410071) (lf 113261375242286) (lf 3825410071) (lf 3825410071)) (node (lf 13758931139) (lf 990896381692985366) (lf 13758931139) (lf 13758931139)) (lf 135805324288199) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 138552827412566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 120957285400612) (lf 121510062301325) (lf 121510062301325)) (lf 2072813) (lf 3187075))) (node (node (node (lf 598041) (lf 360476) (lf 598041) (lf 598041)) (node (lf 7010555477762724118670) (lf 7010483400919983849484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 15571075176) (lf 48934106488855) (lf 48934106488855)) (lf 8121147495)) (node (node (lf 9731956877) (lf 1135033558256893980) (lf 9731956877) (lf 9731956877)) (node (lf 105015911276699) (lf 693635710502256660) (lf 105015911276699) (lf 105015911276699)) (lf 138553499295948) (lf 3293449)) (node (node (lf 14563942553) (lf 102266661453876) (lf 14563942553) (lf 14563942553)) (node (lf 8486466154191170060422) (lf 7010483408616565243930) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175145191) (lf 3391829)) (node (node (lf 1035923583015338118) (lf 139654889193596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758518798) (lf 108862791794726) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16175194287) (lf 8925839388))) (node (node (node (lf 1646761) (lf 1008905279020367900) (lf 1646761) (lf 1646761)) (node (lf 16174686383) (lf 122060555780108) (lf 16174686383) (lf 16174686383)) (lf 135804653068487) (lf 13872496543863466164280)) (node (node (lf 12013707411) (lf 1135006070465789996) (lf 12013707411) (lf 12013707411)) (node (lf 68723570745373) (lf 972858889278554132) (lf 68723570745373) (lf 68723570745373)) (lf 123710025212113) (lf 3408159)) (node (node (lf 15944730714125) (lf 9298167918430513791028) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270279) (lf 990906277566218266) (lf 14564270279) (lf 14564270279)) (lf 909421) (lf 3375457)) (node (node (lf 12416524453) (lf 1144027563506171982) (lf 12416524453) (lf 12416524453)) (node (lf 8781587041621250719886) (lf 14899609648) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 13577312605488510795824) (lf 12080685108)))) (node (node (node (node (lf 1204359) (lf 16107044869) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 11811971120) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573321) (lf 14496235580) (lf 123709085573321) (lf 123709085573321)) (lf 679987)) (node (node (lf 81000833945388945089052676) (lf 1116994970222805020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 7010483402019495477262) (lf 101716973740197) (lf 101716973740197)) (lf 66526963769417) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 1144027563506122796) (lf 1237015) (lf 1237015)) (node (lf 12349472928) (lf 84672461881366) (lf 12349472928) (lf 12349472928)) (lf 134156258181284) (lf 3309873)) (node (node (lf 6509830169) (lf 131955220676686) (lf 6509830169) (lf 6509830169)) (node (lf 44535388872717) (lf 108862389141536) (lf 44535388872717) (lf 44535388872717)) (lf 1663147) (lf 3506545))) (node (node (node (lf 1351813) (lf 1080976069681348684) (lf 1351813) (lf 1351813)) (node (lf 105015240155307) (lf 6124985642184786214924) (lf 105015240155307) (lf 105015240155307)) (node (lf 8855446076609906933904) (lf 118760544075846) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8121131061)) (node (node (lf 927837190347636870) (lf 123151745450012) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16711622837) (lf 107761669537806) (lf 16711622837) (lf 16711622837)) (lf 9150593986187843141784) (lf 1148555360443547838)) (node (node (lf 5972893717) (lf 131953073193006) (lf 5972893717) (lf 5972893717)) (node (lf 56630151028807) (lf 990900779739562006) (lf 56630151028807) (lf 56630151028807)) (lf 1108016365787996326) (lf 3227973)) (node (node (lf 810740302977712260) (lf 136354475212896) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130305886822541) (lf 999903581887250468) (lf 130305886822541) (lf 130305886822541)) (lf 8523751535) (lf 3416479))) (node (node (node (lf 1253511) (lf 5637505052) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715618958) (lf 90169349013516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12618104419007622332438) (lf 7986798679)) (node (node (lf 10805715085) (lf 1135043453861691420) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998013082) (lf 84672327663636) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 140202699579599) (lf 3260685)) (node (node (lf 237595) (lf 123157382692916) (lf 237595) (lf 237595)) (node (lf 4899528773) (lf 90170288537626) (lf 4899528773) (lf 4899528773)) (lf 132506789404873) (lf 3473751)) (node (node (lf 7046766631) (lf 963872580610719802) (lf 7046766631) (lf 7046766631)) (node (lf 122609573945543) (lf 127554489745446) (lf 122609573945543) (lf 122609573945543)) (lf 17114718415) (lf 113258757996572))) (node (node (node (lf 1812045835) (lf 12482723868) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 990873291411587086) (lf 1466419) (lf 1466419)) (lf 8191327264458147414166) (lf 136905641238713)) (node (node (lf 14161207443) (lf 13825065004) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 990896381558767636) (lf 8523341883) (lf 8523341883)) (lf 123710025113761) (lf 3211553)) (node (node (lf 33537319477269) (lf 113262180548666) (lf 33537319477269) (lf 33537319477269)) (node (lf 15638012101) (lf 14765211674) (lf 15638012101) (lf 15638012101)) (lf 909411) (lf 3359079)) (node (node (lf 15637881001) (lf 1135033558256894036) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 104465953177656) (lf 1712209) (lf 1712209)) (lf 132507057856689) (lf 1035926879268028468)))) (node (node (node (node (lf 1335435) (lf 16643981317) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 16846028880) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178595473) (lf 15570108476) (lf 132505178595473) (lf 132505178595473)) (lf 2007251)) (node (node (lf 112159649513604) (lf 963882476215304220) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098979476296319140) (lf 90169483231246) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 103972048137830297584074776) (lf 139105000128732)) (node (node (lf 83573018345606) (lf 1135030259721961516) (lf 83573018345606) (lf 83573018345606)) (node (lf 13624713411) (lf 87970996813846) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 3277113)) (node (node (lf 123156108083344) (lf 16107044948) (lf 123156108083344) (lf 123156108083344)) (node (lf 121510062301387) (lf 122060555943968) (lf 121510062301387) (lf 121510062301387)) (lf 7584194637) (lf 3506547))) (node (node (node (lf 319495) (lf 136347495596039) (lf 319495) (lf 319495)) (node (lf 105015240155279) (lf 81373255860236) (lf 105015240155279) (lf 105015240155279)) (node (lf 712787) (lf 14765654096) (lf 712787) (lf 712787)) (lf 16980582645)) (node (node (lf 3288473615) (lf 138546787287068) (lf 3288473615) (lf 3288473615)) (node (lf 1116994424494424216) (lf 118756785979406) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 23220273178) (lf 3293443)) (node (node (lf 10268893333) (lf 8486430111093989425198) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 114359276273686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642343) (lf 3211591)) (node (node (lf 10846892702916925472774) (lf 136354877866086) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8707800064226900869260) (lf 122060555976740) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449927759) (lf 3539325))) (node (node (node (lf 1253509) (lf 131948911886364) (lf 1253509) (lf 1253509)) (node (lf 62125695688749) (lf 120955674787852) (lf 62125695688749) (lf 62125695688749)) (lf 122610110881991) (lf 17114783975)) (node (node (lf 14027071633) (lf 11677319212) (lf 14027071633) (lf 14027071633)) (node (lf 33539064504349) (lf 990879888884105236) (lf 33539064504349) (lf 33539064504349)) (lf 1144037465621446862) (lf 3178773)) (node (node (lf 10403070090) (lf 139650057355316) (lf 10403070090) (lf 10403070090)) (node (lf 5436416069) (lf 101165404979226) (lf 5436416069) (lf 5436416069)) (lf 16712081641) (lf 3277145)) (node (node (lf 3825606697) (lf 8855401027962940342330) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967695) (lf 11811651632) (lf 131405666967695) (lf 131405666967695)) (lf 1974385) (lf 139646903238684))) (node (node (node (lf 10403029131) (lf 14362001436) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 5903633721598635327502) (lf 12148170899) (lf 12148170899)) (lf 9076798001593970114710) (lf 1121531563521933496)) (node (node (lf 1220629) (lf 15435874348) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 107762072190996) (lf 17114325167) (lf 17114325167)) (lf 123709622460577) (lf 3309861)) (node (node (lf 2214813711) (lf 126456320278586) (lf 2214813711) (lf 2214813711)) (node (lf 1663051) (lf 90170691190816) (lf 1663051) (lf 1663051)) (lf 811051) (lf 3506535)) (node (node (lf 3154468899) (lf 8486511197877514797142) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192783) (lf 122060556140600) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587504) (lf 12483338298))))) (node (node (node (node (node (lf 548899) (lf 13825515598) (lf 548899) (lf 548899)) (node (lf 11745452171) (lf 16845488142) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 122058541875260) (lf 62128917192721) (lf 62128917192721)) (lf 958563)) (node (node (lf 13624270987) (lf 16912449564) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 999881590177972238) (lf 31339638579221) (lf 31339638579221)) (lf 53332287348809) (lf 2089211)) (node (node (lf 83418980840616371656237060) (lf 927843783054671916) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819243169) (lf 122060555845652) (lf 12819243169) (lf 12819243169)) (lf 1013430876934635680) (lf 3359023)) (node (node (lf 1812127759) (lf 117661435084876) (lf 1812127759) (lf 1812127759)) (node (lf 13893214411) (lf 120957016965152) (lf 13893214411) (lf 13893214411)) (lf 1941707) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 17046741118) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994319) (lf 2056414) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579089) (lf 14899724350) (lf 132505178579089) (lf 132505178579089)) (lf 2056403)) (node (node (lf 5301985295) (lf 1008919572671741980) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 999900281875922958) (lf 1515577) (lf 1515577)) (lf 136903762043033) (lf 210015244697662)) (node (node (lf 1253401) (lf 810743596075876398) (lf 1253401) (lf 1253401)) (node (lf 11953832472922519257092) (lf 101165136543766) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 108203214782563297027211302) (lf 3473723)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 91270471270436) (lf 130306155323589) (lf 130306155323589)) (lf 1974509) (lf 3449251))) (node (node (node (lf 1630343) (lf 1144052852743716988) (lf 1630343) (lf 1630343)) (node (lf 105015105872015) (lf 990876589812301836) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623812) (lf 127557845188696) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2007221)) (node (node (lf 3288604689) (lf 1135030259721961500) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455803985946) (lf 990874391325884436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16913268957) (lf 3211529)) (node (node (lf 12416393365) (lf 8486466139891008454702) (lf 12416393365) (lf 12416393365)) (node (lf 127008023109831) (lf 14899396630) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642313) (lf 3457359)) (node (node (lf 8486285992611741450374) (lf 139654083887216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 120957419618342) (lf 44535523106831) (lf 44535523106831)) (lf 16175194343) (lf 3473791))) (node (node (node (lf 1646737) (lf 1035923578652311580) (lf 1646737) (lf 1646737)) (node (lf 11216124826914660876304) (lf 104463000387596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 135804250415255) (lf 66528305946681)) (node (node (lf 1812111379) (lf 963869282075574316) (lf 1812111379) (lf 1812111379)) (node (lf 33538661785629) (lf 96766955749396) (lf 33538661785629) (lf 33538661785629)) (lf 193520556769312) (lf 3162391)) (node (node (lf 18143888236565) (lf 1135006070466052148) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047159881) (lf 999903581216161818) (lf 7047159881) (lf 7047159881)) (lf 136905372803273) (lf 3490139)) (node (node (lf 12416524455) (lf 9372080998813587701818) (lf 12416524455) (lf 12416524455)) (node (lf 131406606491791) (lf 114361021104176) (lf 131406606491791) (lf 131406606491791)) (lf 13577312605488510992464) (lf 139646903238700)))) (node (node (node (node (lf 1335429) (lf 15033475168) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 16845635616) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573325) (lf 13288128572) (lf 123709085573325) (lf 123709085573325)) (lf 974931)) (node (node (lf 1155085) (lf 102260219002908) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 990876589946519566) (lf 31339638464533) (lf 31339638464533)) (lf 66526963769429) (lf 1711436585663037500)) (node (node (lf 810731505810817156) (lf 1144016568389681196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12752191648) (lf 5903651740395191353366) (lf 12752191648) (lf 12752191648)) (lf 15637979301) (lf 3506479)) (node (node (lf 1288063580436119566) (lf 13825114190) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 13893197963) (lf 999903581618815008) (lf 13893197963) (lf 13893197963)) (lf 1958059) (lf 3408241))) (node (node (node (lf 565253) (lf 927853682350473292) (lf 565253) (lf 565253)) (node (lf 91277957943850287122137102) (lf 990869992742436876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8265082710607389065360) (lf 990906280384790596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007157)) (node (node (lf 927820697673220230) (lf 1135020364117164060) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11511308765289616048152) (lf 990896381156114446) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1008925627905540248) (lf 140203773386943)) (node (node (lf 5972893719) (lf 117659421818926) (lf 5972893719) (lf 5972893719)) (node (lf 13758963909) (lf 999903580947726358) (lf 13758963909) (lf 13758963909)) (lf 128108608413863) (lf 3547567)) (node (node (lf 10773132750418740527108) (lf 139652339056726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130306155323533) (lf 122056797028388) (lf 130306155323533) (lf 130306155323533)) (lf 1941709) (lf 3219847))) (node (node (node (lf 598057) (lf 102258474057756) (lf 598057) (lf 598057)) (node (lf 8781505959783715651750) (lf 990879888347234316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12618104419557713788998) (lf 8121147479)) (node (node (lf 10805715087) (lf 1144040757645852700) (lf 10805715087) (lf 10805715087)) (node (lf 105015911211163) (lf 7010456383720266088468) (lf 105015911211163) (lf 105015911211163)) (lf 123710025162959) (lf 3326217)) (node (node (lf 14564139161) (lf 113261777895476) (lf 14564139161) (lf 14564139161)) (node (lf 8486466157489772093574) (lf 990879889286758426) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16712016103) (lf 3424597)) (node (node (lf 1384489) (lf 927843783457488954) (lf 1384489) (lf 1384489)) (node (lf 12322920480632667160590) (lf 114360350015526) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 17114718439) (lf 95666571690012))) (node (node (node (lf 7379454317793767374980) (lf 1080962874132037660) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 14765096972) (lf 16174686377) (lf 16174686377)) (lf 122609976533143) (lf 13872496543863466033208)) (node (node (lf 14161191059) (lf 1144013269854748716) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 120956211658772) (lf 1564735) (lf 1564735)) (lf 123710025212065) (lf 3490079)) (node (node (lf 33537051025429) (lf 9298239976024551850036) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638012103) (lf 999913476820959258) (lf 15638012103) (lf 15638012103)) (lf 893027) (lf 3408225)) (node (node (lf 15637749925) (lf 1117010363385823316) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 127555160834096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192074417) (lf 927840488210939956)))) (node (node (node (node (lf 1335431) (lf 16107217008) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 16845766704) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595529) (lf 14899970108) (lf 132505178595529) (lf 132505178595529)) (lf 13651122103079349665842)) (node (node (lf 81000834017453136398098436) (lf 1135009369000722460) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973625493) (lf 990879888481452046) (lf 101716973625493) (lf 101716973625493)) (lf 66526963769369) (lf 1711436585663037500)) (node (node (lf 5838675991) (lf 139646433132588) (lf 5838675991) (lf 5838675991)) (node (lf 1597507) (lf 7010483406417541988374) (lf 1597507) (lf 1597507)) (lf 129757942939812) (lf 3424565)) (node (node (lf 10625756950164750401552) (lf 136353267253326) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124497688531386436) (lf 990906277968871456) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1126030764565676202) (lf 3359091))) (node (node (node (lf 1613957) (lf 1144026464464650316) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 666609714691473420) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609772716176) (lf 14765572166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389566549)) (node (node (lf 1187857) (lf 126450682986524) (lf 1187857) (lf 1187857)) (node (lf 136901614280873) (lf 999907978457432078) (lf 136901614280873) (lf 136901614280873)) (lf 1117015867454455960) (lf 1148555359906676926)) (node (node (lf 3825475609) (lf 136351119769646) (lf 3825475609) (lf 3825475609)) (node (lf 56630687899719) (lf 108861718052886) (lf 56630687899719) (lf 56630687899719)) (lf 1108013067185733798) (lf 3260741)) (node (node (lf 1368103) (lf 138553498501216) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 104464611000356) (lf 130306960629901) (lf 130306960629901)) (lf 7584211023) (lf 3441021))) (node (node (node (lf 1384583) (lf 117653515894812) (lf 1384583) (lf 1384583)) (node (lf 8781505959233624260750) (lf 96766418878476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 122610110882003) (lf 17114800375)) (node (node (lf 11879456909) (lf 1144050653250650140) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 720657308266528788) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123160269340878) (lf 3293453)) (node (node (lf 3959660571) (lf 131953475846196) (lf 3959660571) (lf 3959660571)) (node (lf 5436416071) (lf 91269800181786) (lf 5436416071) (lf 5436416071)) (lf 132506789404841) (lf 3490135)) (node (node (lf 3288670245) (lf 1116994970223018042) (lf 3288670245) (lf 3288670245)) (node (lf 114912858267791) (lf 101166881374256) (lf 114912858267791) (lf 114912858267791)) (lf 17114718383) (lf 117656804573212))) (node (node (node (lf 2885787659) (lf 13690830876) (lf 2885787659) (lf 2885787659)) (node (lf 3959857203) (lf 999880490666328078) (lf 3959857203) (lf 3959857203)) (lf 9076798002144061571222) (lf 136905641107641)) (node (node (lf 12013756563) (lf 688172) (lf 12013756563) (lf 12013756563)) (node (lf 8523341871) (lf 999903580813508628) (lf 8523341871) (lf 8523341871)) (lf 123709890961617) (lf 3244321)) (node (node (lf 33537319477261) (lf 12482936890) (lf 33537319477261) (lf 33537319477261)) (node (lf 14564335817) (lf 1044957169676255258) (lf 14564335817) (lf 14564335817)) (lf 909387) (lf 3408231)) (node (node (lf 8560118009301034123428) (lf 1144046255204073556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750412365) (lf 108863999754296) (lf 53331750412365) (lf 53331750412365)) (lf 132507057660081) (lf 1116991671687872519)))) (node (node (node (node (lf 1597579) (lf 16644087928) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 16846094424) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 108864402407486) (lf 123709085556937) (lf 123709085556937)) (lf 2007219)) (node (node (lf 112159850864772) (lf 1008918473160097820) (lf 112159850864772) (lf 112159850864772)) (node (lf 1098979476296319124) (lf 91268994875406) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123709622509769) (lf 139105000063196)) (node (node (lf 963853893275631750) (lf 1135039055815114796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624729795) (lf 90170020102166) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3309881)) (node (node (lf 3422871587) (lf 16643981396) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082829) (lf 14765260832) (lf 114912724082829) (lf 114912724082829)) (lf 7584194605) (lf 3252619))) (node (node (node (lf 581639) (lf 1144037459580928096) (lf 581639) (lf 581639)) (node (lf 131404458762415) (lf 7010438364923710062604) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 14899871824) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 5435957263) (lf 139646433132572) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 14765113358) (lf 1531963) (lf 1531963)) (lf 190221015138330) (lf 3416479)) (node (node (lf 10805780631) (lf 9298086850338686091310) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821732469624815622) (lf 118757322850326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454243913) (lf 3342663)) (node (node (lf 88859811084653856798556166) (lf 138553901154406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132620) (lf 14899511332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449927727) (lf 3359103))) (node (node (node (lf 1384581) (lf 136347495268380) (lf 1384581) (lf 1384581)) (node (lf 62125695688745) (lf 122055186415628) (lf 62125695688745) (lf 62125695688745)) (lf 135804653084887) (lf 17114783959)) (node (node (lf 14027202705) (lf 1116988373152940076) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860085) (lf 999887088138846228) (lf 68723570860085) (lf 68723570860085)) (lf 139652943757518) (lf 3195157)) (node (node (lf 12483518610) (lf 8855274923874838855732) (lf 12483518610) (lf 12483518610)) (node (lf 5973286981) (lf 855768595756974106) (lf 5973286981) (lf 5973286981)) (lf 16175145161) (lf 3359067)) (node (node (lf 7046832169) (lf 9150548933142830039098) (lf 7046832169) (lf 7046832169)) (node (lf 122609439695047) (lf 990896383437815856) (lf 122609439695047) (lf 122609439695047)) (lf 62129856913489) (lf 95666571690028))) (node (node (node (lf 11476770955) (lf 15033171996) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 6124994650483552600078) (lf 12550824099) (lf 12550824099)) (lf 1777753) (lf 1121531563521802424)) (node (node (lf 46732801187861) (lf 16107044908) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551866543) (lf 108861583835156) (lf 140200551866543) (lf 140200551866543)) (lf 8302034753247350751392) (lf 3162407)) (node (node (lf 4228128795) (lf 131953878499386) (lf 4228128795) (lf 4228128795)) (node (lf 5302231115) (lf 91270202834976) (lf 5302231115) (lf 5302231115)) (lf 614443) (lf 3178857)) (node (node (lf 3959808043) (lf 9298167937122211463254) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412305) (lf 14765457464) (lf 53331750412305) (lf 53331750412305)) (lf 1085498367919390896) (lf 12482723847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13825531982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 16845537300) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298487368) (lf 12751192124) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 958547)) (node (node (lf 11476885643) (lf 17046683676) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 82472901722126) (lf 33538661834773) (lf 33538661834773)) (lf 66526963769431) (lf 2056379)) (node (node (lf 99516071190675) (lf 1080966172666970156) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416589985) (lf 14765162516) (lf 12416589985) (lf 12416589985)) (lf 843875) (lf 3408175)) (node (node (lf 4228079639) (lf 123158993305676) (lf 4228079639) (lf 4228079639)) (node (lf 13758980291) (lf 122056528592928) (lf 13758980291) (lf 13758980291)) (lf 1941675) (lf 3506539))) (node (node (node (lf 106501) (lf 963872580610506757) (lf 106501) (lf 106501)) (node (lf 34637770711055) (lf 15570108515) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353737) (lf 127556100358206) (lf 132506252353737) (lf 132506252353737)) (lf 2056371)) (node (node (lf 81605370723237347941498886) (lf 1035941170838618140) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1405154423310975000) (lf 101164599672846) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 136904298930377) (lf 210015244632126)) (node (node (lf 1677910037) (lf 9297969756748374245422) (lf 1677910037) (lf 1677910037)) (node (lf 11953868501719538221060) (lf 120956345876502) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 135805726957799) (lf 3506491)) (node (node (lf 12013854883) (lf 131955757547606) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 96768029491236) (lf 114912724033677) (lf 114912724033677)) (lf 16980517101) (lf 3473785))) (node (node (node (lf 335889) (lf 95660598984732) (lf 335889) (lf 335889)) (node (lf 131403384938639) (lf 84671790792716) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623764) (lf 1818844) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023543)) (node (node (lf 5436088337) (lf 1080990361923141660) (lf 5436088337) (lf 5436088337)) (node (lf 11584825526706189451290) (lf 999881590580625428) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 138553499295948) (lf 3227913)) (node (node (lf 14563877013) (lf 9298122879135705120814) (lf 14563877013) (lf 14563877013)) (node (lf 7896134315035445444742) (lf 127553416003606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13282196222757367775272) (lf 3490127)) (node (node (lf 1035920284480454790) (lf 138555109113976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551622) (lf 11140562982) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114734831) (lf 3506559))) (node (node (node (lf 1384601) (lf 12080021532) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 114358605185036) (lf 11879702697) (lf 11879702697)) (lf 122609976631495) (lf 66527500640313)) (node (node (lf 10134659219) (lf 1008905279020367916) (lf 10134659219) (lf 10134659219)) (node (lf 68723570810925) (lf 101165002326036) (lf 68723570810925) (lf 68723570810925)) (lf 193520556703776) (lf 3211543)) (node (node (lf 18143888236557) (lf 1144013269855010868) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490512069) (lf 104463939911706) (lf 13490512069) (lf 13490512069)) (lf 136905372803241) (lf 3539291)) (node (node (lf 15637749927) (lf 7896134317226884448332) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297862) (lf 118759067680816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312605488510992432) (lf 11678031918)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 16845668388) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595533) (lf 13959299132) (lf 132505178595533) (lf 132505178595533)) (lf 974899)) (node (node (lf 42334217805837) (lf 963872580610506780) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 999883789201260558) (lf 33538661720085) (lf 33538661720085)) (lf 53332287332377) (lf 208915598835772)) (node (node (lf 98966046916740) (lf 1135019264605519916) (lf 98966046916740) (lf 98966046916740)) (node (lf 12752126112) (lf 7010456384819777716246) (lf 12752126112) (lf 12752126112)) (lf 16443285669) (lf 3211569)) (node (node (lf 1318945) (lf 117661569302606) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 104464342564896) (lf 1679437) (lf 1679437)) (lf 2056395) (lf 3457393))) (node (node (node (lf 1155205) (lf 963882479369502796) (lf 1155205) (lf 1155205)) (node (lf 91277957943849737030778894) (lf 78074720927756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855378520966094717072) (lf 14765555780) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389599349)) (node (node (lf 7600842263877932630150) (lf 1144027563506122780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622761) (lf 999903580410855438) (lf 12416622761) (lf 12416622761)) (lf 1117015867454570648) (lf 1148555360443678942)) (node (node (lf 2214797333) (lf 123156980039726) (lf 2214797333) (lf 2214797333)) (node (lf 918844288368394372) (lf 104463671476246) (lf 918844288368394372) (lf 918844288368394372)) (lf 135805189808295) (lf 3178821)) (node (node (lf 10773132750418941878276) (lf 126458870415456) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 130306960629957) (lf 11006345252) (lf 130306960629957) (lf 130306960629957)) (lf 16980484301) (lf 3375485))) (node (node (node (lf 79791760605869320014184452) (lf 112155286667292) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 999887087601975308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12618104419557713788950) (lf 8523800679)) (node (node (lf 11879456911) (lf 1135039055815114780) (lf 11879456911) (lf 11879456911)) (node (lf 1126004372998078634) (lf 990876590349172756) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 140202833862871) (lf 3195149)) (node (node (lf 1269787) (lf 12080283700) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 999887088541499418) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15638257865) (lf 3408215)) (node (node (lf 3288670247) (lf 9150512904345811009594) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945547) (lf 118758396592166) (lf 122609573945547) (lf 122609573945547)) (lf 16040911055) (lf 1089564))) (node (node (node (lf 1138699) (lf 1135006070465789980) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 14899314700) (lf 16174686353) (lf 16174686353)) (lf 135804653068439) (lf 136905775456473)) (node (node (lf 10403111059) (lf 12482723884) (lf 10403111059) (lf 10403111059)) (node (lf 4228341807) (lf 122055723286548) (lf 4228341807) (lf 4228341807)) (lf 123710025179345) (lf 3522847)) (node (node (lf 33537051025421) (lf 9372026952319524274228) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027399365) (lf 114359544709146) (lf 14027399365) (lf 14027399365)) (lf 893003) (lf 3490145)) (node (node (lf 12416589993) (lf 1135024762163740756) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125265038) (lf 120958627577912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507191877809) (lf 963869285229969460)))) (node (node (node (node (lf 1597575) (lf 16107044871) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 16845832248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353743) (lf 1802300) (lf 132506252353743) (lf 132506252353743)) (lf 2023669)) (node (node (lf 79174300680324) (lf 1144016568389681180) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702591025317) (lf 999887087736193038) (lf 134702591025317) (lf 134702591025317)) (lf 103971162662587912732344344) (lf 1139548161054703836)) (node (node (lf 5838659603) (lf 1117010363385823276) (lf 5838659603) (lf 5838659603)) (node (lf 4765294659) (lf 990879889018322966) (lf 4765294659) (lf 4765294659)) (lf 134155989450916) (lf 3211577)) (node (node (lf 15100813465) (lf 138552290541646) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386380) (lf 114359947362336) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1941613) (lf 3391859))) (node (node (node (lf 122887) (lf 1144027563976278094) (lf 122887) (lf 122887)) (node (lf 105015240155303) (lf 7010429357724455305228) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 14899789894) (lf 5839167571) (lf 5839167571)) (lf 8389566517)) (node (node (lf 1140973581) (lf 131948912214044) (lf 1140973581) (lf 1140973581)) (node (lf 16711622825) (lf 108861181181966) (lf 16711622825) (lf 16711622825)) (lf 23220338762) (lf 9408965512754617893054)) (node (node (lf 5972959257) (lf 138550143057966) (lf 5972959257) (lf 5972959257)) (node (lf 56630687883331) (lf 990906277297782806) (lf 56630687883331) (lf 56630687883331)) (lf 1108016365720617126) (lf 3342661)) (node (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854109071898132676) (lf 114360215797796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584210991) (lf 3473789))) (node (node (node (lf 1646727) (lf 123151745122332) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 101164465455116) (lf 1450033) (lf 1450033)) (lf 119311441748167) (lf 16712130791)) (node (node (lf 14026940557) (lf 1144052852273938460) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 7010483405318030360596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 139653010940118) (lf 3326221)) (node (node (lf 483355) (lf 136351522422836) (lf 483355) (lf 483355)) (node (lf 5973286983) (lf 999895884634652698) (lf 5973286983) (lf 5973286983)) (lf 136904835915977) (lf 3178841)) (node (node (lf 3825541157) (lf 1144016568389894202) (lf 3825541157) (lf 3825541157)) (node (lf 131406606508239) (lf 120958090706992) (lf 131406606508239) (lf 131406606508239)) (lf 16040714415) (lf 126452897726492))) (node (node (node (lf 5033271307) (lf 13825064988) (lf 5033271307) (lf 5033271307)) (node (lf 12550840499) (lf 81373390077966) (lf 12550840499) (lf 12550840499)) (lf 9076770979996205891734) (lf 136904835801273)) (node (node (lf 14161240211) (lf 14362001452) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 104463537258516) (lf 12819325103) (lf 12819325103)) (lf 123709890961569) (lf 3277089)) (node (node (lf 33537050976269) (lf 117660227125306) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638077641) (lf 14899429402) (lf 15638077641) (lf 15638077641)) (lf 909355) (lf 3424615)) (node (node (lf 3154485291) (lf 1135043453861691476) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434573) (lf 114361557975096) (lf 62127843434573) (lf 62127843434573)) (lf 132506789224625) (lf 1135006071070359604)))) (node (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 1802339) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178579145) (lf 114361960628286) (lf 132505178579145) (lf 132505178579145)) (lf 2056439)) (node (node (lf 1171471) (lf 1117004865827602460) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 7305703364793423233038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136904298930391) (lf 2089087)) (node (node (lf 963853893275631750) (lf 1135043453861691436) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 945866985711370435) (lf 91269531746326) (lf 945866985711370435) (lf 945866985711370435)) (lf 65427854647335) (lf 3359035)) (node (node (lf 11208532131) (lf 16912449620) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 1044957170078908448) (lf 112713566560397) (lf 112713566560397)) (lf 8389501005) (lf 3375481))) (node (node (node (lf 1171591) (lf 1080990363332509798) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 82472767504396) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 127557308317776) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 2214731789) (lf 1135024762163740700) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399027) (lf 1044957168870948878) (lf 34638710399027) (lf 34638710399027)) (lf 139103322218701) (lf 3514795)) (node (node (lf 12416393367) (lf 963865983540953134) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821735768226848774) (lf 122060555862038) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129454243881) (lf 3375437)) (node (node (lf 127005338443943) (lf 139653412798566) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854107422429315212) (lf 127554355527716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523735119) (lf 3383707))) (node (node (node (lf 1646725) (lf 138546786959388) (lf 1646725) (lf 1646725)) (node (lf 62125695688721) (lf 9395732492) (lf 62125695688721) (lf 62125695688721)) (lf 122610110881943) (lf 16577781975)) (node (node (lf 7674638256168252850316) (lf 1135002771930857516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064438813) (lf 87970862596116) (lf 33539064438813) (lf 33539064438813)) (lf 1843297) (lf 3277077)) (node (node (lf 12483518602) (lf 9297996781644673400884) (lf 12483518602) (lf 12483518602)) (node (lf 7047028805) (lf 120956614311962) (lf 7047028805) (lf 7047028805)) (lf 16175145129) (lf 3391835)) (node (node (lf 7046897705) (lf 9298122885732774887482) (lf 7046897705) (lf 7046897705)) (node (lf 122609439694991) (lf 104465416306736) (lf 122609439694991) (lf 122609439694991)) (lf 62129856716849) (lf 1089580))) (node (node (node (lf 13624254603) (lf 15435874332) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 7010438366023221690382) (lf 12550824083) (lf 12550824083)) (lf 53332287348821) (lf 1121531562716496056)) (node (node (lf 83417800140907063963435012) (lf 16643981356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139650796044462) (lf 990906277163565076) (lf 139650796044462) (lf 139650796044462)) (lf 1013431976714764448) (lf 3309863)) (node (node (lf 2214780943) (lf 136351925076026) (lf 2214780943) (lf 2214780943)) (node (lf 630859) (lf 96767761055776) (lf 630859) (lf 630859)) (lf 13355938164704931299370) (lf 3309929)) (node (node (lf 3154468875) (lf 8855473100950141190230) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418185) (lf 14899675192) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367650955440) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p23744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2140564da98c7a156c33c4da78cb217242a88d389b4b16f432786a89b472f441118ac09b432ac41118bc898d718f463585109b3f2b9c0b28b5a8d03196423a861b0cf919fe33f86170d0136762828d6d894e35b26cdc16502e229126ccc5c9070a0fb26cbcb0502e229aa6cacb4d162e061454a4d938022004c0ad4d918b92103c2fe4d8f826232c26c6c0351ae9362e32a8d789b131e443804d87975e2bc41468bf099730e0462a478199721e02630c1fd18c1361656f8a5102d62d426c1c43b097134de3468cb91a6d2d263c8874494932904524816b169129060b2817114811a4e349871e9b03115c3154d73806200cc6b94d7f8b1a17f26beccb70e491c8e39186149af713342814d798b8e1ac26bbc5cb04d617ea6bac63d0ab614426b9c2b3053d35c63ce86c7009d102e2058d559aaa013a6b7c13f00d9355e6ae8d570cf91b963d586e49adb12a40364d578292355a3cbc7b30f2e18526b5c7590dbb1eb436e4d69809e024436786c49acf1bd40ca4d658282046a6b1c42900d9358613a89588f331e943cc86148db31eac36c4cd38c9e16e41f583310d52334c2904cbd8ca6113465e85208d9f1eb43674d5f817a32c26aec14b1aaf036403646199aba187c2c486191aae156c2fd85f90a2219ec28981ef01ba00d4036801503de0acc0d94d5d8c3e162430c85650bf20dd433c4d5b81b601b26acc18f0625355e2ad861f0c3219e40a6867a995b013c656875a9aab1b1c3ce87489aa703440364d51829a01b20afc26b062105760af801902b9353e137826d00d935360fc82e10589352e2e582509a93315431a856f0d15351e0c884e699b309fc13e8cd899cf1a142ea8ce68e531ca4396876698eb1a1432d85cd0d611d7663a875c9a3334643584d458f4a1d426a1c7710e8d35060a681ef1a7f03740364d3d8e5a1ca269dc7910ef134e61a285309a6f1ef438f86a30c1e0b0269acc790f5d34ce0ab84ba9a63193c2dc86a09a5f033c0564d2d86721482668c76f19a134ae040815a8d33169c34c4d298702349e21d84b69a4b32b40274d238dea1c663ce87189a430294560471d8ed21c72227c43b089d347e34382fd0d6934762d485f89a3716cc3604d198c460b3a68bc5b30d4134560a482ba9a27172c2fe4d118f0a15fa687c5c70d5d34362e5824c9a1719743574d09867230da4b1c63512c51af635e87b09a0f0fdc2f54d0586fe3152681c37f0b3e332a680c68704060bdc1694ce184061652360c76f19a21d7435086c10c06338267fc7bf0eb9334625d84b90aea334267bc75f0f6233da67ec191174133ee0328069033533e62e386b48edf1ef43e086c10d7a1ebc3af8cf68d7f1afc3b74caf809e32bc1564cf7897612e42b786070d1533d60778122895f131c62344ab895601a425744798d0e197417c86b288e711e4310847299e70e341c5802499e31a2c6608cef8c9e16e43514ced8a0e1492675c5cf068a197c29b46958c6a1a52674ca6302ee3012673c2fd0d6133960f381e10a25331e03581e703c2331a671cce30afd1e063ae8781096e18442bf4ce38f0e12dc3b2c6bf0ec933863d7868a99bf167c637ccdf0d161ebc360875d0f7a31ba66fc3810b7e180c30386a119bb10c425b4cdb8f661d7a66cc389070e009266bc6a1086310c43af4cd58042056a62bc38118ad334e65f87c299a318343504ccf8ca21a821cbc59d07ee0df40478396999b179c3d887b30f191e2e628878a8e0b1c143df878a99971f0435e875f0f7a1b043d7868b0c0e12da664c5b30d45331e2c2838507160cbc28a4cc58f5e1b043de86a09987080c1284cc199721ef265fc7a50eed08a60fb825b045132f63bc87910ea51cfe3ae87bf0e7d32ee3ae8cb98f7e1eba116c6a9196a08b265bc7910e1532d638587910f89047605980b10032018408e4cb3838617440e34cb18556013c657c71b195b1e2436442a386320d2214cc2990c3a0a8a655c04303c608dc0e140ed81da03ac3154ca984ee0b3a653c0310c7e0442652c45508ba18aa651c031028a01b264bc52d06da325a650c19f0366327e322829c993b0f3c277842c87bb0f7418e8346989b0f746264c9b870a165264bc043192d04260748108993303a40a28108992f071c011834a88cf11ac233862a992b0da41e98432992701141b6806c99232e8c2f18b96812f00bc04b4c8f83c2010c0cf81c6991b010c0f181c88e731eac39c4c8b8d0a19546424c89990e12ec161875d0c121a4e36087af0d25321e38f87270d821afc3d78765097212ec303856f0d2532162ea82fb0d61320e17780a50319320630984bc98ff1a0c2d586410d311e5615b82b900d915c61bb806c8adb15b434987af0d821c7c3ca82c10af618522b6c56d0ae2185416087238f321e943914c7d81ce043a63dc061095931e63df871e98ef319c2714c758f7e1daa218c6bd0f8110ae2158065086131ce2d784c298e309dc1504c6f8b7e0e04350860d096d31660a98c5898db0acc14e4c6b86e219e2634c1570591319e628876a8d371a0c34d4c658c6e1684173868c98c71f04390c7b30e41318613a82c098bf1a0c34c4c5d8eba1d7c36086bd0f5e1f04345856b0d41316e0ab81fd0972184c1644c5986fe12ea62bc611096d1e0e2bf87c10f661e0a62ac439096d314e0ab82c498a31efc3de4c4f8d7e1f1a626c31d069d) (q (ReplayFast.packedGroup 6 0x6dc2efcb3b12622c8a0fac9b91266271417a8cef0f861e943a889c1102a07d42ef81c900da2f0c3338dcd09662f3a2efc9c10e3e269a0fac9c1137214e44d386530a3a371411185df0cce1c020d8c1f50362331a12ec933134e26e42e9834d13262a7c19c806317c630dc0e486ad1796088460e421b9372270c10d825d0eee04844098817134e198449989c505ea141c3298cef0f8a1e443bc8747036e16f42908335103620542b1806d19ee137c05a84d71ab32d145518bfe99ef37344d84cc791fa31944aa481b987e30045f68d5f168d1dde4d381210d0a1954358881b16461ddc0c28b59179b0be40ae4a279266269c4dc834d1326029419c8ab7144e02ca40dc6851372194c49985bd0a0e10ec3bb82230a461dd43d9875f19ee12dc0c2837b163e16540d281ca8eef1a1432a86b105da0be44be815719ee1ecc3758d5903191b2617a8da484bb086c4dc89a70ca624cc2de85071386205409089c104ba18bc03181cd153e206c0f38bcd0d92148c5088b1f0ee61ddc6e387bf0f4a2a743cf87c3031619a46778487138a1e144d84bcd953e0f0c4dc85071266269c40b881302422f9450a8b231b8e04545508db50316028451484df0f0a097c4e28be307ba334a514c9c1134e12cc4d8848717cd1b264e089b9134e194c49985bd0a0e048411082230d9226944e28da50f7a1f143df87910f3e1de4334844b0a41269654f89c1134e1a143c28dc7096626c42438aba9037194c2de850714522fb45a38dc71586088c5e9852303961dcc01187bf06961e7c61c844b0cd11e1634284d11b8e36d210dc9c3102a086c3c2881b178228540e481cb034a018c2ca8cc71349206e33089a7102e204c09081dd1036018c05a81c9179a2f0c58f83631545206e0ee86610a7226e44d38653126616f428388171026048440d8a9f103e271417a8da50f8a1e443bc852506620d646db81cb003602ac1f583851a0626226dbcbcd163e357e0648aa3822a32c254fc933134e26e41a689930162029450dc339156d206e49989b9142e2f0c40d81cb034a165440f8385138a262417a8d031b49269649989a713720d344c980b1014a0ce454f46b98d72001a498c0c904bd207e33f86850caa1abc26884ac903724cc4d389b9069a264c05880a506722a8a3c2c21b134e20544e0825d0e3f12c440a871f0cce2f3c64781cb19ca2ee400f8645021a25541468b028e3f2fe4388c4811335086e4dc8817102604840e9851d0436198412c8beb17aa2f945918be302560d8c1a683e31abe2a8212cc5390cfe11f44dc851d134e194c499822104b227146d287c30f4a1d44380c43b08991b1e0c8888084b3195410fc63d0cf5086e4dc8933037214740e981b50a7216f428389c3134e205440b88130242270412e8dc50a82018c0fa8223043e08840d481b112aa23f417385a104b21b243638c650256045c3db87af009e1e443df86c30e021e1438f87bd0f56086c2bf8c6119de1ae403b897d138a001c17c831506963072364ca871412371a363caa717ea0996055801d069509762b48dbd04ba01b413289c10ad23712132c9c10a7e04840e4893304ca2f0c33384b1179d09964dc8541134e077405a851d044608842ef86671036099409a81151635099640b8813009e1b1c364879d0f121c4438d82649037033455b8abb069a12cc2788db484cb0994153831118ca0b9c3d787bf0e3e1ef46308cef12fa0be44e245df954e2fd41a683e317fd14fe0e4856912662f4c1118ac3019a0c4a12fc355081509760e485df1262018409289351376206c40f825d17da14f429f81c917822f9428e8be30696007401080ab02462a8405e89a484bb370c12f825d0446286c2f1853d19622fda50dcc3f18022b0c65880ab06aa00741a58c389263177c0e4812100da02d449a89bb1036207c4988bed0a7a14fc4d2cbd5134a2c8a498c121103e206c4dd80b51b86097411189310bc614f45fb8b3b134b04ac6584931824226a42588dba8bbf07244d280610bbe36dc0a5814116fe2c8c0bf8179154237045ac45df80c2370c49885df19ea04f40918ba3003202ac6df49318a76178c4988a1b04462ae46e3c0ab144f020c3d8c0850b29177e0e7803b024a01842cc8a27187e30045a385df0192371c23e814b028e2e8c58580e30f6224c41118179158637045bc47b1805218bc32586690f4e1e843c887b30ef21ec4290868d06aa05cc145804f01fe1b743624dc79b9e096c1118dc69b9f31145a3892d1b76121c0bf892f032e32424d2c1c900da26946e2c4b11b6d26966e189a50a7624c412d88fa934b04846e28931134a088c6dd84b31b9b06641894dc5824218bc2cc864b1b8a096c1118dc708fa372e3348dc98f421ecc3d8868a9b8f36ec47b4dc58c9630fc2ef8121144e18bc4968dc508fa12cc33487a70f3e1e443df87790f7a34b44958c4b1a2e134449c4dc5925a2d1c6dd8c4502fe121c6488199125d2d565aa8b7d02f62a726e1cbd30bc62f326e0c081015536fe561817b16f136f62b489c31b7a271c4de853b17d936f649b825b120136ee5a38c451586112c6258c3907c60d326dcc487167936de5f68be70cce2f526dac3ef07da0c741a54db38412081c3158db1887a10fc0124daf9712303c2708c12989f0f3c275842c8e8f16e429146a98b7e0f243548c4f0e8d36b606883d11b57) (ReplayFast.packedGroup 6 0x266a4d2c1f70efd1dde0a9888087d3162c1f4425d84ae027c3bb822a800f206400389a7137224cc2de850718fa20640038a41189e270434189a7137209744d285390c8214442898c8f096228a46428c97144e134424389b0992f2f3c28e8c32990b2ffc3338c4294530c641a549a5937224cc2de89a51326029438f49a59032001c520825d189e270434189a7126632142688a29136212cc2438c450ad2018c0f389a504462f3a642cc4b1b6a15a4031879c84bb206412e471f9372269c19c85070f1e1dec6a1871e989f18ec32a867d0cf614e44d389b9126616f42838c4f18fb165c2d78c5b931223f40fb843b06fe338a627c47d134e16f40fa843b0f360ce44c985d30a4a13a42564a419032001c3dfc9b91266271417a8da50f8a1efc3208c5e8f7f26e42de85070b2e16bc4c488fd03ee1ae61bf877e822f045408b86b90d851ece24086688f5b12fc3d5c9890f4b34144cd425f807a097a3d1c2ef18b5086e0fc821a8f3b00fc6e3479b8a0e32f2116c5c104591e460198ca08f1f194c69647898d0a34623c3c39b189d1dce0b98a40845316dc114411d808204723b8c375193903fe01480fe8a43141c29041ad805606b20d5c02b03550c960168324864700b41914327805a0c9a048c0270121024e0138092812b009c04a411980720462081c0290205029e01b80a6837b00ec0de41bb807606ea082c02902090ca60168328835f00ac0d741018052040219ec03d06790cee01e833a867f00f419f45238a0e148a3a5c7b30e951cd63df87728e671e2439a46f98f121be2369c7890da51cb63ce87328e071cb438146ef8e5a1bba3aac7710ea91d063b887408ddb1dc4376477f8f2234423b4c7910f1d1d363d287a28e2b1e9438a47378f4a1d32395c72b0e6d1cf6395873c8e631da43bf47138ed21c4a37fc7690dfd1bee3b486fa8dfb1eb439846b98f561ae2366c7ab0df918563cd86148aff1e1c2bf404f8d9a013a365c6cb009d1b16362804e8d871b0c0274c4d85e6055c1618613058a15f430785770d461f043afc7b30ebe12f25e5c03f1b552a8e0208d6492631a146c5481b8d0a35e23dec63f1ae51e0601f8d2e8ef3103c6cc47538b5236423a8c68519f11a6634186988e8f1a14687470b8baa347a380c6851a151b260218cb28547011415146bb808233d235bc5bf199d1ad63438ca88d67011462643dd808a0f72358c03119311abe0f38c96821300c4084469d80f6025a34bc6851909070e02181c2838b010c0e241c78086071a0e5c04303950d2e022834a869f01141a74349808a0d221a3c045068d0d36022834c8bbf1a1435945d98d0a1ac229fc6850d69149634286ae89131a1435b41c98086072216bc68705ad026e017809a821f00c4087410b8062042a057c03f015d02ce01f80b288a300c463e411f8082047a091c041024504860208120816300fc05840ab807e02aa056c03f015902660178098813b00bc04e410d8062043208dc041023504460188110836700cc0d9432f806a0cba167c687059d0b4634382d085a71a1c16942d58d0e0b52132c6830d3907d63418696837300fc6d640a18b4a35d2003c9c3137224cc0fa85810b2e001c0508539037216b44c488fd03ee27043178933137216f41bf87810d1506e64d386530b7a207c4c980a506721d12050c00704ca028454f881500da27042c285811266269c0dc84b3136228a42438c4503ce09645e782211841028603180a10ad22fb2132c5830b0224cc32a86b104b30bb447e81f704360be44be421b85c2055c6438c52837313446da826507cd0286031853e800f165c4dc89a7126604844e282f50d921ef43df87af000e06e405089c10c5e1a2a050c9b90a3a074c29c89a71266271436487c30f4a1d4432988171026198433f847d04b211445ea8be517d62f8c08a8363069a0f8c05041b98f8a1e443bc870b0b2e16142c086530b7a141c29283310672264c1f5809f045e15f46654007937224cc4e286c90f8a1e443bc87bd0f7e1e7c32985bd0a0e205c4098d2d0a421d1c0db8007138218bc33484890896121c2ef40078b0a26e42838933138a0bd42c086530b7a1b243e287910ef234b44c98cd3013e1d1c0dc81b70a420cdc38588171026198410d8bd5164608ac08a811703fe001c35d871d0555086e40988171372194c49985bd138a1b243e287910ef2141c290833505ea1d1c0db8661103616142c08d2d1326334c3de87bf0f5e165c10d80cb0a1223f4348820f8426083c529421b902a158c03641f59372269c32989331386048410d81f504ba27142ec82f519de1f0c3d287510ea614e433f847d0e0204844dc89a703ea09742ec87530a3a0cc449989c505ea33bc3e287910e16162c2de8931013e0fa429c867f095a13c41894931938a24cc17a822f0eef07dc47e47539266271417a8cef0f8a1e443bc86610ca616f42838817102614843a38335036e1d4c5ea8b2317d604541f280a19542028465847539026205c3308933138a0bd42838cef0f8a1e443bc86530e8e06dc2de8521066a206c40a82230ac601b405a8d5907ca2a9c5518a868e8b269c33f847d133610dc22687530f221d1438fc381079907d64dc89a70ca624cc2de8507102e204c09089c10c5e09744e285d905ea33bc1e187bd0f8a1efc3c8879f0ef207d429086690cd61d1c09c844b090e))) (q (ReplayFast.packedGroup 6 0x32662cf851f192f32ec3454c8d89a21e964e282f51b4a1f0466d87a4943734d416242858d8e001c1f989331372264c0528285138a1d1456084cf134e0d3450d474581a202c208bc381022e31523a1cb490ec51b1e0c9800707e624cc4dc89b10d8e1d0c61f8c4f0e8931de2d78c5e98b726c44e0899b096a12346214c4f8ba61c0261fc9b11382269c259848718851d0e1f9893307b21d0a3d5c0db03351d0e4d887430e891db60bd84e68e8726c44e084d30242269c259848708762aec59e84e3030a1db466d84b88d8f270449989b90866264c03180d1014a07242b48aa7153a2b0c56086670a3a2aec55b86a988b612ca0c9c00707e624cc4dc86a90326271417a8da5050a1f044c98cdb081a1eaa354c00713721aa436381fb1266271417a8da50f8e1afc4d883f30e851b1e00386a913620fcc49989b90d8e270c31d8c3f189e135a61fc65909a619f44e2847d05ea31dc6d24ab58d7e138a363c0070d5226c41f9893313721b1c3a2c9c505ea36943e386bf0e87351c44046c7800e0f5c499865504b21762354c9b1126610cc4c980db01a202943638a988a3f10ec1a4c37f096d0a1617a864f014a0e043544193800e24cc4dc86550692064c4c981b18ba613442924193934e194c1f985bd014a0ce41e58743197e1d1429041178ec62d241e44007800e045c32e8a9f099e06c44e1893309a6264c05281931372206440a85ab0c82147c64683350509147e00381170cba2a7c0c984cf136227044cd848d0a3d2a7e49985250ba6264c0528ac1016202cc066801901022e8408d81b796ee05e45a241b19362064c4e08117000e24cc0db84d30362264c052899b096a123463e8aba850b144c28881e9054601b40678ac3153a147455b41b7936219744998525187a16042c585d3132602941fa8ac1131202c406583bb054612d429141b19362064c4e0862f1372192c08b80070a0e134c4c981b10c8a25544cd84b5091a10e465c8bf90ec21cdc3cc8285088d06c60c98007022e134c4c9899b1362270431786891372192c2468cb9096a31043b0876519fe13043a687b90ed616b433485390361064e0038117069226c40db81931385147e28f893287f3029455e41938cba18ec33e847d1482266c3308933103220542b1806d0392064c6ab80cf07f2134c199845f13260294340881f953206045434193816a197440988170a3e14945f58bff187a174c0ed81931b45147e2698333132633fc052876b0d021394176818f062106de0038117069206dc4d8433389a6207a0dbc99b0c6a198432e89331372206440a863d0cf619f42b1806d039206dc067833307f3149456085d3014a264a199c6850a0e134c22d8ca5132609cc052843919722adc54e87610a3e1e620dbc0b50cba204c40b83330a4a2fac5e88bff187a174c6d181b70327264c06683f91742064c658433388fa18d434285bd0a0e204c40b84d3194a264c13980a5087232e41c087630ec233fc5a487370f321dac1e684470a3e1394199812f17822f0c0ed8cb0948318ec33d46ef870212da340c7670dde22040c8815303190d2632e84cf093e149429186810ba60d24010811a865703bc08d41179372045c195866598fe270a195c9c10c5e0caa1d8c48d02290cae49989c505ea19920d8c9b1138226e440c88150a22144c64781b100da0cac4cd84b5091a32146208c9709ca0ec41a483e3031e037a40fccb913251efe246899a8f4f13344c9879b87021c7e62a899a8a4711cc238843f0235045e0038933138a0bd44dc8da50f8e1afc3e08cdb0cb2148c08b8a411385199667885a111f9148e4cd85230b56270a291c5970c6a33c208bc63b03ea19f43d6847d1362045636384e4800f045c4e185ab000e045c4e187a7189e0cd44e08c8d134e04844dc89330b7a1c7c5e98c010a4606dc3038665022a1e6a3d3c1170f7e270a116c63b0b56317a08bc007022e0cd44e0862f134e04844dc89330b7a141c11685230e3e165c2d68c5a8f0b0b844be471f93720cd4646893310321e143d3871f069a264c54f80a5019e2ada38fc3351382269c26889b10966121c619834b1452008c38f47a79382269c198851d06722f0c4c9866709a212cc64b4785991a26e455a8bd10c2e14742888a29186d148e4e089a71372312c5a385230672112c4c98c4509a212ca291c9b9134e194c61c8521069a34ec26887a7136209762438668822b269c0908b47022a30fc12e844b09be12cc622425f83fa0b2212ec9b1134e26e440c88130672264c12f85d3016a1e12116c62f191a26e44d38653024224cc2de89c505ea36943e287c3045a32dc69d874d0a46147412e834b1452008c38f859719e11c7e28885150c8a15fe0f481b284bb24cc4e282f5183a2cd412e8305156e05fc5c945238ca61484334844b168d0cd60f8856883ff05fc5d041fb8caa174c2924117800e26e44d38653126616f428388191026205c40a8a410caa1c7c4c985d3103e14e40f8806d0c7a10ec05a80cf0cfa11f43cd8331066a0cdc1f5837b070a349c4c487630ec21d942cf8d3b1a8a15fc291844f03fe07ec0db81168e3f26e44d386530b7a0ce4052871f0e8b14e43a24ab5934e24cc4dc85250ba60d344c98339014a2ad463ec0cf016108b617a8257179208b458f830502fe2df2520c933138a0bd44dc8da5144f1f0435e8cdb1a92) (q (ReplayFast.packedGroup 6 0x1c253825900d21964291899b06da19e4316863f0c7632e44aa89c30eca1f0c3dc88810f0b0ba434647358c6a1e9237fc9b104b2001c03480651102066c67e433386461cac02741f58672194c21d81f50ec235144cd84810899096633289b904b20ccc4d386ff144e264a37fc0a313710cce6ac82598666096469643b18f1e19a439a879e8667266c12c89c10c5e26c419989c513620ec44dc4333891a26e4325800700d6019437f8333054a1d843c288178e9a14e4334425993362a7c4dc89b1102e269c12c8cb313892a7e26a8817800e26e432c899b0c6a1f0c34587af19fe31441998d3113891f0e2cb84838ac231aa229c5ad065a1442116c0810155001e4dc822d08a6120c00387c3102715b44e28d310f82336c0fa8b688f87269c65e8c9d029204fc0a68ba1168a310c281817f08962b043dfc3d5186d1eb607787a7827e046a3cdc4190a05114e2418007136208b44e08453138a15b44d38c3f090e0534621456d989e19742b6422d890626e411689a7197a1c460fd8d19138908b624180070e2208b44e247118cb207ec2b6cce3132624cc54f80a500c202c45604483800e0a944dc84830ada270432587a7134e1e6c4e28d310f861f043a68cdb03ea270c31787110cd91e6e4dc89c10f4e269c2688993069a0ce4697871118651dee4e28d310eeb1f0466d879a8adb120c4dc8d59134e15b43d689c48e3f06643ca456d89a206ec4c94483800e26c424189c5045a114e4dc8d310f861d3432782a51382199431787bf0cd908b64dc8d31045a1f0435e8452890715b42418d2c8adb120c4d384d50cca19542e985d9087626e4329800705da0acc17c895512fa18dc16e82750ad9120e4d88007054a26e424189c10c96266c37fc48d0c620ccc336874d0ec1120e00389b1090608b611689c289070a944dc84831382192c4cd862f091a31343d0866c8907134c4c9838108a61ebc67f871e88a70acc66341bb8b76141c3298339033a1e3c29c843b0caa028c4e1863b0cf211f4226899b0e9e336c65c40a39026205c051899a833b0e0421d87750ef6336c6a18755097a0f340c2845281470ce42dd83810876194c283863518aa1d8c3b08b491a7635143cc83cd078e1e3c676844d014a028c1b181d3033a120c36586ff0375359621d847d089a266c3a78cdb18a934be0a684b0840309441298201038d312e21d848118aa30e62268d450ec11c4e38986ca966b0514086468184060b3a2a0c081016514863408d32888b2e8c5cc86671701001e59a8007024a018403389b91026205c5ff8445138215a46258c8503be15040a5814117422d140bc817f03022ddc5608c25010202ac11d821d17d60314131c6cb0e26098a222c9b9000e111459a8c39134e194c69784a903f619fc62189c50a7216e469887c51a7614842258b45027a04ec35d8ba116122ddc0b288809873019c61c4d5f8f82336c6824d2f966a11140038067197a30e60c984a1138215a45c9cc8518952cd622289b9166a13444e28d310f82336c51381f51385289e26889c5144e34c25b4ca2713852cd6222800700c2019c4dc89931a5e27042b48d59134e0d3419c8bf51872199c619814b02822e4c59a817f02f22da26acc9b90f4f133c3d389c49aaf32ec3464d498b421a32697c445000e12a431e867d0caa064c26e4d2d934e10ec4d889c1090e342a659cd310f8e1afc6594445888a269c4d8899b0876347e23f8d0b8eba220212cc5d30caa176464582588ebb06440a9875c84b309644994c4d99b61af46a44c1d82321b943614445936226e4003806700c2064c4e085690f0a271469887c10d7a336c3e18737088a266a1d8cd310f8e1afc1d84445891a18c421c8d051a9211144c489c3064216bc32085108f0b1e146718c4f126602c469089928f0b19742698697132626e449981c90162029454e8aa7158614743338ab708b62aea0c9c659094a3282003c0070326307465489c51372289469887c119b607d44e1879b1326175c3e087211a0626241c285ad0b2a080c3c28c4d12f930764dc8c1d138a342c3d6cd19134d07d632085ab0f5a07d268ccd310f82336c688c7771b05343e2d781f49a1726e460e89c503261e9e69887c119b61e9a60ec193000e26e440c881509a2133c4c9834d0242269c19c8b3505f6316c60e83110316061c0cc8b69956e2da4684c081015933e627b867e99ef10341c283e699eb1754677c6550a49328631e867c98b709a4133806c8327064c62d8007032626e467781fb194133be4dc8cbd1942338e2ea8700997b264c4dc89a7069a3422654c2fb0d8f175429f4193800e1b1c6548cbd024212cc4d389b11382121c59e8a1d09ae10ec67189c30b56064c4c4837f096e33fc3b584e503020bec61041938bae0e14670819299c7121c50e85d7193226241c285ad0b2a080c4be8cd382ba332e0ab8b70997b32a465e80068ebb12e43ae84e4997b322c26b478584061e1447e4cb388fe0452654c6c71372134c650c9c51a621f0466d899b08721ddc25c4c8d898607d2363c6c709b11e962cf868a8d8f264c4d8800713720a144d3834d06721b1c4e084b3090e30ca363cc8b000d0a1632e8696832727044be81571362266c25a848d02ba2dc2003c007126626e40c986c7050a10344c48c8d193a313c3d24c998c5e326264ec9a71382266c25884811885) (ReplayFast.packedGroup 6 0xdb41a64e018b02162c1de4dff8e561b8a6fec0ef154533362cc8ccc9bf70abc1844df9873a0eb42ca46fb83ae00ac01c812b1a491b5607a862a8357038c080404b83c2070a024c04b009201340d586fb0dc21b54000c0ff000202426fbc0e9021537d633b82ba9be703940b581009be30f4c23683469bdf01ec04c4ded810e056a6f5c65d0bb1029e03880a698c701e406580ac8583318c1604ccd999a1a2a205c36109c2031c2054de98ad61a8a6f3c1fd045528a61b38a2898cf1a9c63384e68c7f196431f4de585d6378e2d086908c7f1a1c13b863f0c5537860a381109bbf052c25680650335377613f82d49bb7034c04e4dd9827a04826ebc0cd0161375603d815a9ba7032c04e4dd18b821a8a549c1851525373e2c382d49b9b0b5c13f81229b8f0bf41018ce70c460b5a6e2c2eb1b8718d46a44dc185a20b4c311858d0bb136fe36986de9b7b080c16b4dbb9a4a1d6c24c4db781de047a6dac1f7137136ce3e387b90d4e1a942b586030d1536b62c682d69b5707f46294d2d8c9234b22bbc7670eca34f43e385769a73173c32f8d389b4b055c6ac4da382a612e2307c2f50d4915de17986a70d4a15dc30782c89b230bd46c84d9985ba31826c8c5c10d4d362e31a868e8f130be4409878918bd35e606c819a9aeb190c62f4c6985de07f46344d7385de07f43b38d3d18d135960ab82c69ab310e425c4d5584ee36cc35a4d458702170c1e64d2f99e61652696c68b19821a9268fcdb305a9346621c82589a23127c63547c38bbe14fc31187c29a1f1034685c3850e9f173c3a74cfd8c8a1442143c63d050d33b632a85de998f06445a74cbd8b421a2a659c2f9186214fa64ec657187d31b617b8a2298d7196461f47858c6e1e1262ac655187d312e2cf8d56987f18fc159867c9863163435a4b698c6e31746684ab584ee0b4254fc76f0d4926962e189a4948308241694a278a7214ca511c2030d69271617486370d1d26e605285c30455266e09186bb01e20b424c9c62f0f49262631f8c6c92db0e0405285c307910b0e64382c292bb05040904933926625b416d89e092670ba4171895c91d307940e4481780c6019c0cd47898b02161c3c448138c2e18742ec87c38b1a0b3a3d4c7a905d20b9448e47a992da0bac47447978292066c03182ba8eeb018421a476b84ee0a723a5c13d02351d2631a87a519763412388c5d70b2912fe13b862a88130d8c0ef8d55081109663248774822b020c05940a380fa025a003c0a31446096408a80070ef6271431e89c10e22270c4cd874b131212fc6234711800e028c3bd89c504b218f4388425984b227040518a23022a001c3bd89c50e92270c1c1898913361d2e32484390c6234143b087650f321f1c13986a505da0bcc17a897d0d0224ca3a4c00701461dec4e282590e231d244e0444d88721d2a12ccc7f04b2270a143c6570899096600381150146266c3bd89c504b2127c4d38651050d096632b8258822b26c438881148e9f0d141f347118c7a1c4208ac007014604542e789b10ef627144cd876b138218c43a4848d1386310c63b84ab13120d1432f837f0a6214e43a7476b8146266c00381150b9e1dec4e286570ed6270c2a68a410cf214c40a6836b068a12b23b5c65708721d2c32889a70a9a0d1429a411593621dec4e2899313360e042df8439096e1d9467f87c70ed61a8432386491382045423e82588ef7196c2e685248e2327044cd848d0872342a2b9c2f70d01028e051871109a213344e289a70ae6266a3bbc43b0ca21dd6317863998ba12dc2b78575198a1a2a2b9c43b0ca234443b087650f8e1a9435082ed05e60bd42b9897d1266080c35a868112aa09cc31c87988e9718d46268c5d096e1f043a5474f8c9219a43d0879f0f52336c62886bf09761a940be84e48e9319243178c5d0eee3342388c99b1362001c05185cf08721c444e284d7068a197c29885390e922704324848d0c6219a43d0879f19b6314425b874b8aea1a823a4c0070146173c4d8871109ae197c1a2854d0a611c4621c84d31a3e269a2b6c539066214c2226c54d0a690a1e31a86570876153429a844d0cf20cc43a7847d1aca1d2c35e856f0af20a1c3cb45358a6214d42c085d119ca15b40e146ff99821a32332c1a303650a1e1398635088e1a3407d828718da2552226c6570a9a19e433d847d056e113419885310a6a1604364856d833e144a290c319068d0c9655a87b88147264c0038381064a269c26e865b0b9a028c31e89c10c821482051c007064a13742e6865b134e264c1c080a3138231fc290c9c31336101e317864d1896120462a83310ec2205c2984383897e343a051c007064a137432d80a30706129c2ab86788707173432d854d0cf614c429981e5068e008c64581c2864b028c4c984cf138a16fc19289c10c921dd435043258c7a0c94051433782f22cba194c01901650c96003849f0cbe09662a686788147264c05184d883eb079c0e140a3800e31d405189b083771ee434540a385da0e0417d82f9126625f40528520800f001c37f80a31326104c26f8259137230f40dd89a70e222704332865306a232644c48407065a1d24618872d064a0ca419b8383189506ee37f8259102626e2051c6ff137206ec4e0856d134e028c0fa89c28adb09644dc856d0ef506ee1c089b90f86269c21d81bb138a337469847c38dfe)))) (q (q (ReplayFast.packedGroup 6 0x7cc6fa4eb989f63ae23c7c5bb0f1d390e2d28e429be30da46f840a7816e029a03cc0cb00f13a260a18df68a1f00dc287461981963a22290c3670a41160e2c1861885470d9c1514f3d8cb607d2787c27b1e1d35ae0998d6a9e7734f43dd868e9e7315742294f3788621a8a79ac379096935460f78d508a5f04b418b844b064e14bc24c4f339dea0cba798c0d701393cbe1ba84b09e5b0da41e9834c80f301e463185d701550aae33382aa9e5700e40968d7099fb33f40d94f298c7a144a793c5f304e1091e10282470f613c9606883d91a113c8e2c283ec9e43175c1f54f1f827235c278ec0d50d393c6e067822c9e3316342c983f09e2f1b3c77b4f1581ae0eac6f7423983e208e2043c089010e1652789c0dd03e217dc1384f1181b610d2787c2790049012e0cf804a9e1b17241c28f0b8b5216526adc13d1ab53c2632e881a897f1a1c25f47798b520e143bc8f07846a3c16067879c872b0df41ca43838c760e0a781c61b0c4219f2702c6850baa1652129c0651c09092e129858d04953c064cb84d113693bfe13b89888ddb16b41de418d8dda063277ec0cd1a111bb637687c69df709ac6a54ef981a61a721d8c65309020ec20d5c12703551d6e236811e893734943ad849a86370cbc76c831b07cd3ad62d285128dab0d1c75a834a81ef03dc36a4ef780e202dc0494ef58b5a144a779c02d06b63492778c36907aa0d1a777c3e318c53bb639e804e9dd713b40ae82f909ad3ba61ec80d101593b9e3688093071e0cba772c3791d593b8e14181029d5b052c7564e779cee0652770c019012d37d60a68df489a705ac2694edf829a19dc1bc84b09dbb034c04c4edb81a6025a76cc31906ce0cba76bc37109593b5606183930125134e03980928913197426984889da70d5419d4ed183e601b2767c71d0dd1384e1c98e129d9b156c2d285fa9d970dac1a34ec98de60652763c1ed19253b162e9853e9d870dd427d84b29d8303a474e4ebf8016004c036428183460a0275ec009002201b275bceb702150a5e076810a85270a5c149862a8dc31b840824ebb80c2019425a4eb986ea036c2164eb7994e03b275ac5cf0a6501f603e807f0b293abe22f8eae9d670dd40a0845f095939be0f08e6e9d2f00a474b4eb1805204cc1b08e969d5f05046db4ead805e034c03643d187a20f6c2ca44898ba61222627c4d3189d08d611a823f0b293aae06b839d00fe0262754c0e5051a03fa753c4ed03353a960a0845f023d3a8e365871d054d3a86034810c9ad704046b584969d3f0f7c5e54e9d828e042a63dc06518f53a6e1f18d088ae30d9c1f18520847303742b840af8472071400d80ae946300b41ae8d248ee71dcc5188169146902561c980c301293a66145813101fd3a5e69286df02013a56065807901553a4e69286670e360ab2748c07301213a3e09d80e702153a36068807907560262745ce8b0d8900066b886c50da21b740004e8b8dba0412744c079015d3a1e0a181109d0b03a40874e8380320432740c3d918c539fe0a281108e27071c12642618e26098273ec381097539ee1bb85f71cf303742194e0f8b661924351450f8072143c5434cad995a125a41dc5810b0e09423fac28d0e67043453b44638282118c1b584b08a1f00f455b8e790a1d14be399875a8a1f39ec55d803d156e00ec54e86af1586048c29780e714ee18f4322852f00762a747078aa70cce20ec3fa8443051a2acc2878a9a9cf700f455b852f02820dac31e84b08a5f14bc01e8ab71cf311b45604e778de61b7407f452f80762a7401e8ab71cee14bc5028e23024539de01d8a9d007a2adc5148c8f0d5e145a73ac67f1ce707940e34e7181ce04ec08f4e6f833e06ca736c27d040e0b3a0fac53703ea14c2735c51903da1442722c6551c892f6606d80dd061d2eb652e8bad04222f62734c0cd0459399e2fa85ef0b29399617c87509cc717fc183867e9cc31e5403685670cfd397e26485008e9f0e14207874e9cbb197c6aa4e5b8b8a15442fc4e598b8e3912625c5a71ae918e6328843b0c71147e625851e9caf1bfc35046019a9e17fe30085810bfd1e3e283878e9cab1a2c65d86ee9ca719342438dca8edb0fec1c085b50b321a2c3db87af0f722d2467f86bf07921db425d4e518eca16640dd4e4f8cba177a726c3451a7211c423d85371546079c00f81c2876316d4283853b0761392e09f81209c931edc3b485e488e30d1432f84709acf35c46b34e478a721792722c2f90bb11c3e060826101221b3c3874e438a9617142fc47018b8e1c02720c4cf0ef538fe268877a9c7b13440fd4e3b86721adc3e28b49078d211e0fc88469c7316643484e3784ee31c414d8145021538d617186909c67053c3604e318b321a2a717c63705ba1a32716c5990c6e1a2a6aac6871aa938ae31a868a9c5310ac21a80d107e1389e06d84fb033519be338866f0c5538460768e109c4b047c711c0f301e218aa710c0790196025a70fc01f0e9538762218e1b81c6040a1e0c5810b160eea1dcc3c10b0a0ee270cc3b50742165270bc27d040e0b5270ac0ff054e1b8638e86e09c270d4c18b81011bfe0c8a708c143021506f628e81bc9c1f04fc0f282ba9c1b0cbc64dc5ad1935058600f801b02c1382e322851887df110c18b832287d30fa41f74e0989c2310a36bc3230e561b5a703c0670965381603084b29c07) (q (ReplayFast.packedGroup 6 0x156c7668da9090617e46a0867a83771dbc6688a9f0d4e1d94301856b03753f7e1098a6c9da30ddc7684fdd82ba3d0a66ec37f19b93f6e00f857e9fb319243504fd78f5e314468b4fd58d4e31343e04dc98d7a1a423d9c6310b3237243d94fd38242046c32c8e229fa32f9c572844317c13f3e5c88b9908862b7a7e6c14302113f2e13f82d69f931b7c0814fc788c20fa204dc09b1eae082416a4fc580320184086471184061c427d1c5a91f893e4e3438fa28557077c1554d998b523e4a6cbc12f1d2d2e6e6cb8b9a9afb07f46be8d98908f07f44234fc5884217f27dec0691f790d9e02583669f8706940e54fc185ba21227dfc1e90625349e66d8d268b5716ac7ba4fbd80c210ba380c4cf0e01341e2cd8d0688f7197c23d4fbb8b920faa487c5b30bc91e7e2cd890e8c2b1e843cf86bd18a21852697c5c91a5d0efe2c583be9abf357c3514fa79f4e3eda391c723191d37a62108de89f7314ec3c7447b868a11ea7dac5c91f693ede2df86a29f673b741894f979b6a053427f4edd80c6018415d4de98b52344a6dac4ff1e5e1402687c16f14a126de21085fe8f1309ac17f4643899a343a15fc25b1b690a467cb887d0c86254c07e8291136e1e244bc815505b63b72148c439057e0bb4324829112f20bdc49785c102a637a27d2c1f704b608627cbc2bf1f720be44bc82fb125e07f44da82ed0c6221f450dc2e31f66054450d4d75814a351221bc173086d190e3218d7518e61a6a7a1c15316e53cee2e2865f0a9614c23bcc5c90ef13bb607881228e4717143914ed38b16093a15fc2bf18fe26d271bc1531f4a1a824d8cdc5088f054c7d842bf9f6e18c415f895310fa03f44e287b50e6e10dc4d184890cba264440d844713610afe15f863104ee23e41688e37197910de31884369c6f1ebc67f8f969b4b018413849af84ee0a840748e368f3305240cd42bf857e25e43cc89b718ea26bc325887d0522254c6ba8c731e851e664bc8799136221f40aa8d590eca1f1c7c249879dda3b4a3ccc979057e169c6ba898712a626bc3258798930f31d44db82bf0b4e35d44bc864912a61e66148887c8adb0df42f2856d078d0afe3188f3b12f23ee44da82bf1362166434587af19fe369215fc6310ea231d478489af134610e426a82ef02ae24bc25c826b0ec21d4c3cc8987057e147a7dcc9b51f6f34644db4fb5881e34726bbc5a50bf108066bb824b03ce080237fc2e70dfd1c8e2d287229f0b192468b4de99bd21a8a667cd830862333a7acc5b3199d3b765788e8516c101ee03d8edc95d712045754d1384d6344a6f4c4310971314e3e3860e8f77169c13247238a9617ea2bcc15718a61c9c69e87650f7615e238ac3811f09198e2ec85df0ba613522bcc68d0ade3d62148c43901fa18c413a815505b60a4425e857d0af21c8c16345118b4a144230acde90d1515ee2df86a0888f16647cc429184ea18c43b087670eca1cdc38a8d3d088e0a4416386630af618527d9c2e30d1d318616e8c609b57055c6438daa9f6332ec6ac40af83c602ba7d7c2ef1c5d3eb606680ac9b570bbc6d54fab9826306c3338bf09a9b023c52a4d359a6a3532682c03300620a820fac3450cbe173c0fa4cd799ae34122bbc1570aee12e27d4cb071882110c6174e0f8f5e31447074f8f881e3e3c7b94fa788621bba7d2c4311ab13cee2628c2298c33cec6304fa38b9633827d0cc131816110c5784f9f86e212d23bcc7790ea53e7655d817f16793e6e5ce8b0702e229b27cccc9719713dce2d4840f1ee51ca63948d589f2f053c6ac4f95955a2cac0bf8b8a9f27103c1c283ba9ee3021c7b84f9185fa1a027bac0350066146221bc4371ee93e3e71083ea8f3318d421b87989f1b01a42174e6b8c7a39aa7c5c3631ae13e262eb83ec9f0f195c2984f858b861dfa7c1c043008a14da7b5c5b11ed53e0668482509eff039407f4f7d8b5a14523ccc5070f311ece31887b29ef700640854aff87262bfa7bcc5d707cd1ece32687b28f33194c3cc4a27836a289a7bbc5cd0cb614ca7bac481088d35f66be89b8833b0ce40ce878e87230e442f54163803a058a7b9c3850779058e01081629ee303dc0b14219811e168c10c4f6d93723db466d8706949f293c0bb8adc9edf05146fb4f6d88720e0425e4d078b6a341a7b5c53b0bcd0ece10182d2873f0e7c1d985949b7b0bf46de409980fa02627b4c0d501393d9e2db85e69ecb15347b1c6570a65335600e8cd4850f18f42a6828706cf144c28b8367063216b41974f61828e04327afc0d70d393d76126824b0bae34227adc141023d3d6621c84bc8f0309343c08254876318c41d84e6b8a3239ac0d94cdd999e10ec66e4f5780f6026a7aac5390bcd3d4e2a080b301060b5214ece4b024204ec14e4ce3899e338a7a8c15319a13d3e7a28e169e9b169c40d861718bd3d2e32a85d89e930db41a34f4798ca33046c8418d8b8202940c686a29e8b006c00f815a9e87099434d8e3b8b02185c2ec47038e061eea37fc6ff0d45358e2138d629c5f38bc69a8d989a3f1a1c68f4e1582623852205c137081514be1ab852e855704e415547918b7e38ea0f0c1e10f213cf62e68f3c9e4f07c47934d5b8082356a754c1311d5102be06780ae9c4f050c71343ef86ae0fba70ec12d1c3906f60e981bc9e830dc42584f3f87b21d12761c14b1d853ace2778eb29beb) (ReplayFast.packedGroup 6 0x362429887eb05ce023a3e7c7cf04322024400881d1c1e1cd23f6c62f0c6a20e23e7c2c10a621fac31b82190b3200cc678828710211a9e00587e68583002c3f387fb0432166416082e30f9d0b0617882c08c8733143d245e58b8a3e22160c1fd05810866404881501421792047c00b0fce07dc02e800d038600c401787cf01fa023c10c82211465179668c881c8a6300c4019864518e1002e57f85e50a6240e4404800b101a3fa4688880a8bcb1f7c81c85a10fda1794005864f0ca240e43538531101231943d78cff1972202c40688050c8620422f2c6a70bca205481c85a10fda0b9c4048635144e002a3f6c6a70a6240e4404800b0fe23fa463787ef0fda190c6e287f28d4f40e44048749100114c6298802f006a1a9c4148d99102920a63538531001640e44048aff1fd211343a488290c9e20cc6d388308d4f40e426f868900b2017c35384c1105a10b44178c3a905b1a9c81c88090e9220b2417c53107ea3202353c531071e32022f2cc8915fd14c681c84df0d120164017803500be176c29884330d4e016402f85db09be14c4219903910123f943dc86bf0b321a2401a84c10bca2be42008c2d0886138a2f2c809207218d47cc882c8a63002c81c88091fca1edc3b485990b66137c298882f0a72332c2f2482f8a62002c81c88091fca1ebc6288f591a6220a469c8749106120a681c88090e9220ba298d03909be1a2401780350a621a9e26283b88a63175c005903910123f943d78c511eb21edc3b485990b660fcc2f5890f04ae14e429886a707aa0bb41798251040620a2298c00b207216644048fe50f6e1da448785390f721afc3d78c510b66176c3448d171a621a9c273864702fa14c441f4829801620a469c8ffa81fb1f3c07e87ea99972034200880099032bfc66588330c7a3202665caff014300d40504c898b523632640c033006a16b428c4c1d8b66179a58acdc90f192bfe81c881d0016346440447cb85d21f2a57cc031005e00d451c8aff15f12b5601c8c1c959734cc2be8c809527061458c452589d21492534c15706fe322251acb4b15262c52005c00b19162092005c00b1049210651a8ad502ce2b2a005cf37001629a241fc841107e16647d8400b801600240ac4a699e6e202440e8ccb00b6017c1488ce3096200c4017880b09022dc45818a6902d61f3a665c05b00be137c25a881d0ff6123466550398b56208279bcf371049394e3178e529e6f371c02e85d505fa080c0068f3704aa31d40e34f37801634aa320cff31e6d16ae32085aaa06f178c1b182629d07018c0338e83012d40166f082978c8a0a5a459d005116540d60a1819aa067050c7535031847602aa817c317067540b61aa8d249d930d646924105820a1b7476441bd819e06f2815c0cf1a11355e31a8d56a05322c445a83391145328e0f98ca2a04f1b4c0484f1f86ae3c7a812c2e10d19408e06d90218296066a80fc0d30335407606b83ab0139406e03980c1012106f611d822c800b06f428e80050679406629c867aa02f054c44b501583ce071a809c86113cb404c4f282eb112d404e17082df11ad404606a8ebd9d7a025a0e2c1e7038900ae01581d71acd25262db85b112912eae145828d1755403e1ba84329aab161c2c685fa9a0b19146828d54a01b133c2ef500b8c9210c2804c3751ac612d26a9c3751aa5401e2cc8c6ea00b0a444d94f23973a31042708c3a8fef160479147d98fb20b943fb431b86e60c6a77ac5391de939262cf862f0a7639243d245678aca159c0365003973a05c40b38b071bee2dca800c33918693ffe3178f369ffb30f461b83c515813fee698897a8f230df43c84fd98b7e3f627fcc36b06ea0f9a7fbc2fb09a21b1a7c4c5511f0d1c9e17487269d8f00cc763418d85ea0632608c44b168924d617a893495e7300c530817715e530266048aed088630427a4c1531cf90b062e082c098af33fc62b4e5d83de09c237fc5a10dfd1d0e2d082eb0d190f361c08d290e860f3269bc17114b12906055822d1481348e0bd8aae8d470e147c4415f85f6057a349c693058d0b160fe82c48c07348c0ca42c19a6e180c30482c08c071a8c3018d368e4f1664346453385c216840fc87270f7205543468609058d0c7629b8533063a3d2272bc5991c5d3776322804b0386079414d420784fa081c16b4d65965205fc5554a278b66395a2a5c10f1d0a377229ac64504ee341472e43678a9614d41b38532845316dc2cc868b0f6e32dc12d8229144e333268ecaa7164a05fc5c04c838b8e3472640c1571aca184c25c46eb990231a225ec1570702320c3758cdb0e4212f4309825e84bb193412e4d45814a351465c4ff5898a311a2bdc5c907cd10c665c84310af53fce24682909fe304d40ca8d23054d3fbe16f89009fdb0bac170888c998331b44314bd799821a9a162c2ef05892f165eb8aa904462f126abcd5719713fae3e28d909fd319442264dc58c9e11320cec653033934d606e842e98f337140a88d348f4733fc63c87a29fcf185c34b4fe58b3238aa726c5cf1c9917ce2f985949a8b1d8c5a48d449f633ec47154fe3867235d27f0c5d50bb13cde32585990a76372a6d9cf371b05120e31e85c70caa120a6a0c5d307cd325e1f38a9f86d60d2a335c26303b6077433543498b3e18343018c9706911a966818db30d4a1d9430683488edb18dc3b644838b4a))) (q (ReplayFast.packedGroup 6 0x1a6e69581730d3522967048c3c87eb10041fa88a8913b230c44e83f71149180e30182ac94bb29745778171170d35362768c1890930a3c4244255838e095269fc06500d609c269bcac103162d125d6cbad041e2faa5bccb5916de178c5bc4d3385ea248a4b6c2ef05ea260a105c70d1a8625b2011c01d0046082a697c24303721652695cd3715d106ee1798157037526be23e8ffe8acf06640cb89af0ace129c27d8600935f06640cb89af0ace109c7314d1f83b6359a683c4c30f751a6e56b8175146d099634d82650c3a373a3c0c781010209523bac0690ee934160f681f3053d09e614d8279038533ce0718e988cdb009c0608d248c4f033474d43918b361da41c8877e8813031c33686690c4e102236bced507261b5a678c63d0c5533860ee903699b30c2c0f4829a9997080c17b82508a9b195c2a6821e98e731cc62f4cc594c608545d94c938b4e17f2644c3770869320612d8f66870f0e1c18f4c3185f230c47224c718cb2127c6d44c2d8caa19f238fc0d504e1148e31e849f0cb219e433e85610ac60ae429180450e3e20f2291c659093e148a3cdc63d0ab626dc79c8843095230b238fc71f0f35318633b831298b70b8c1624c2d857219fa58ac28b1c2900260048d5295ff002480445678012159a241c00909051806004860095f300246974aeb8012358a519c0091ab5289e0048f0e8473002411c49af801239824c3c0091a3d258e0048db0920b002462d471f80121c7a438c0091b3921160048d6c908700246a7483f801233ca41ec00919250096004802480db002403648398d0e057241bc5c1103920ce428819d10b120c6322830310620c0c4194835920a2444171885090673b042ad867e90632624311855b0cf520be52f8211175d20b600483751a7d207e40f818b03062c6a1b3c5c506cd1f8e01e87e28913052c2444829807a3c7a412c2771a0912f617784bc90430a444cc481d8ca236ca40ac6351f311fbe2e487ee9023189410c47118d0e1c42406c5a12049202e09e819a8e4f04f4753431d8b160c722b6c6370e4d06762dd819c81ff049c07f40e581ca15b219dc0d1067520261a9902e900b033c81847fb8cba40323b5c6450ed512fe32284be8537191414d42a18c8a0a823f9c03916891fc6043815a8fdf0e147c745798c6a15e214ec64505391fb632f8e4c8fd719144d747e98c6e31823f3c00906f207c46ae40ff81c603fa3f2c0e91a551f8e063902c8fbf2e84612818315811f6e17582e710e10b160a882c48fb32d0455e817f17391f2e5a0818515791ef60bd8a828f2b05e45a046d580a2004404b46a78c2e186c23b4627826e04d433645ab8306060454241ff958207fc5a2457587ca0f7c2ca456d82da3a6214fc645053d14c622f895c827f04fc08d812108de388a28fcc7d07ca3c1228bc21302de406a28ac0090f2912de0dc80b1015a10cc21680830b963c2a247c0091da1122667d84b2864f0c5c1a9832687ab009c05b86c286770f54056432f804e35c436186d10e723bdc19d838f062a0cba1bdc03d091e11fc4c342c180ca018c2b442878c5e18dc4b14219828e4012099c5b50ed22d241fb856c81fb16740fb825b042d0286004862719b23382047caf102e2297a02fc133018e13840b98e7680bb2fa47b48a6c80b700240368d5103e219ea02cc5d11eca39bc14340358b4a156c7944033801201046b7403182d63aa2007cddb1ed20c3a005c2e10a3d002600580090ff500363178ccc8013002401980351c161f7c00686a720720b8400780590b6e096c58a80090f7a188c15986452032179a007d03905c21a9c007878d006201662d288148063002432285b704b61fc2007d0390d7a1fb4346400d801200cc01a85971c15002e29880098012002c0068033006a145c71d8514801b00240058c750062003401a805d00be15a47a585811cd5002e00482f900b61fac2d5800b10421f9c00787fa805f164c1dd4009811e1fac0188843001220dc01787b70ed20284047800b0fd214e410c883500b2341a050c5ab011e211431b800b0fd216dc0508ccc805f023c01888430b5621143f586370e4e1f6a004c08f0062002442187eb014200bc41e87e50b56023c422859900161fa42db8c650f6e1da42f585e7080214e410c88348143023c00587e900b3096c3f2402f811e0024017803500b220d420683850b5a0eea02cc0310012023c0058059005e017413887e51a9a1f6a004c6a700b61fcc004400f8b323eba004c031102a40e43f580090d4e16641768e2f05f21fea004c033006a002430b865500be00c402e865b0ad2145a004c5d30012002c02c80ab091240e4405805d001600340e187eb0c6e10ec007805b80622052007c00f00be166471887b70f5e1da467f84b706f615d466685eb0a720fcc36a83ea8063028440e87eb00b6201402f82c10e0212c43e580311012202c07e8aea8f9716ac3e587d90fc51f2e17387ca8583017402d82bb0582016c02f84b510123fcc60942c18fde0b02402c08f104920065d38a55042a2f6a3f9c25b0fbd1fc601980351eea145c2cb8f548fdf00c4019828905162b82160c03100662ea41478ae6811f16ac0478820843300cc01a8f7c811f002c3f388090432023c3ef825b0b6600cc01a86350b5a0b023e7c53919990b0666685390a29023e16087cf101220043ef87350f6e) (q (ReplayFast.packedGroup 6 0x2936097813515cd0fd66b282c3085e18ec0fd85db0856130451c8a4d07ea257459b4da79aca10bc16186710c7607ec67a8da712ba132428087450225369e2ed842b1c113596161842f0ce233b418282c303f63ae47058b4d89ee2e52217cc7f085d20be4178b76885f13245a684a9094e0b0c0fd86550d0a176c21782c3169a12a467a81fb0caa1a146eb8d64885f140421780d11c4a044a6b2ce250f952dbe5b98b0702d629b2389cd6517111b3636685948713369c5d142c3858605741c442c3858613c417c84d107123abc7a28713103d1f56591818117bd1c4e63a8d092056150403185d504061c4a161c2c30955178e5b68da71b92178c3e942c387123abc3ea84f109a22dbc2ea85410d5a207a13ac27505852dbe1c48e4502b92b6e05c80bf145d1f5e0b88a5484fb09f401247d5871219545e686628fa72dbc5cb46ed8fa61f5a220cf4107710a0676f8675056e145475f801708820a04799438992ba1bb4278838909a2318c5ba438995b61bb427784e907720dc426887d50712019405684b102821bb42788b748fab25743768adb09de13a426884f10712322c0598b748fa71f4c0ce87d4834b06940e146ed8dda0dd42ed8c7b201e0f642718eb318fe13140894ddf82ca05cc5b046ed9bbe12ac64586ed1d2a25745ba46ed98fe2b6c26a84c5070a1bb2714c16b02da297a70ac129026a2c92613c5e3184d0efe2c083be9c1f0acc14d4e0b89c631fc1bc8e0989822e52703c2fb04e11f2e3e58b729b8b08ec63e4db3973a305c0b48b729b4b007454f46e196da2de40bc86e114fa178c5a34a71866e2d4458d8187171d299e52a8a710bc6299a19bc33716ce0604589433782fa0cda6cacd4106212c065808ae4991f1dd42594b019616178c5804c4982f62ac25cacc3b17d2178c6244b759b662dd46474adb969a13a42788ada969b130c6ef8adb92ba1e52526cb95169a2b6c526816b07e9323e548817f16252dd60bd8179150d016e067805a8f2b1e545ce4a7d9b8a2d622a6c54d191d1e563ca8b728f7b2dd45bf411394fa044c3de8d94947328e45ce4c918ab201b25bacae502ca2d625b6cc9116fd2dae0518e189687174c342838b0f3a02ac2c2801d1ff22a7c5a14b178f3a02ac2c2801d192d2a5658b818b15292cde5b58179166d00be2c3802e87130e24376429f96da0a7c52d816716bd0a7e0b48b74834f323c0d3829e97172e2c6a04b3380722cca6cdc25b10952d5e1048024944f289c64f434b8ba63fe41a54a8180722a02033c06b00cd0196032806109612c861bc856900cf019c2584a7d82262c4251aca7d146a2c840bc8b569b0b403c1dd4a399b362b3c0b38a389a83053415d47738ee63612657c2db05d226025c5c06b1c0d2e160f88a7a96eb05d45224b6d970a29340b78b4c9687174c7148d4096732c5c5c581871699227609a8cae91331a140a08e2487eb176c44e83f507f622621a6c36b06992c3604280b2957f26d41fd899685030a04678479f8b3216743cf4a81807a2a02544cda5157d0d2e1a58d4094fb2dd40bc8b42946b178c51a438b87d20dac1c546a986d61aa253cc38507d5229e53c88a6946b2db40bc8b3887db00e453e438b8ba60fb41f4838b0695229e51a88a71512062c5864087810e0092156c28b05590f561ea86d9014d29f601d803714f937265bf8aa102fe2c8a6e2cb7f02f22c8a40fc81f15622e3c0bf8b2e9b8700a47454d7b83be35ea674c6970bbe17642c0851e8f63031c3d844d38dbe1b4c2694a7b807e33a253cc8a714f6060c0c08a78800b0d640024db396a22a640c28b1a96df2ae40bf8b3a819700fc065806c8f6302e455c4105825e0412370cb6f172e05e459d42ad82621b84156424f840a1ec41274a81806e2a026d8c0e30231369e5a3817f158536960bf8b42958f05fc5634d9d807a3b226c6c245009535ee1b28e929adf11b40914333805a0cca6b6c14b1dad33661578cd88daf0d6c18b86d69ac7175c17f4cab9786073c5ea4b0f833e32aa545cdff064d00ae09a802a950b077c7c54a7f89d60ea43ba4a4983c6070a420cecf054d1dce42081750ee52106524884094f72c3c5a5817f1515229e453818902fa061c53d48a7946a05ec0bc8a7e905f20bc4538179150920be5a788a7152d2006400820f841e20ba6afc77b12f518162d081f70702170c302877f0ec61edc37786071979181630886051ca910d61b784349abb0acc1864d5b8ca221ea6a9cd291aa60bcc4434d539a52354417686231fc1354617788629a5309dc4394c39887630e46944a9381aa3972463c4d11d891be624f8d7a891f052406d848e835f356465d8dc2835b03a46ea4009807e0022023c0ff0dbe1b4c37c81af035a011c00180908d9b06840d9400180520002002c6cd0e720012271c14b09591026271840909c9229e0bd8a9290cb019c6d242bf918e216443282bf114d20ce419885494872b345a581711485069e0d381c68227044c6ca817902fe2a326a7c16b02ce2b5a695c4e1160133a6067806c998b135c26a85d31e9530165bb8c2502fa2e825fccb8117f213845fb4bb382ba2d9a57ac0cd019e0c42291c4cd0a452bbe3288d5e927716dc2da85b11275298e2d9800690932bd46028a6302ee2122209c419082601b2424caf5180a2ecc6628848918733a457a469b8d36292c5c1817715ad) (ReplayFast.packedGroup 6 0x1c3a452c8a51741157e2af855d00d903960728b768a2f06e42fa85ef1e0d03965f58a6f161230645ff80e51b7e145a557cc171fbe2fa254ac23b05fd0cee19d801d1de12a3e547817d1a452a3e5b28183151d28d61358f1a92d703742fb8c8891cf2d4454c8189171d233e2f788ce918b30940c08b4490af2314473885692372abc596817f1719239e46282e905d6239a435ca35152a3e5242bc86b05ce215a462c91b118a0b944b540d781ae2d5a5c2cd53193d2d5e79880a31bf129766208b41089630d2467c5f514b921be26b8c4690bf3d7c79142d9912a21bc16c885e90b7224446782e110b52d3617988729687305c59ccb9d02ea29b2599cb9d02e62c1a590c86305ea221a58cc5990b3a217a58bc8d70fb62182499ccaf12951dfe499886d119e0b7444840778c6a259a03ac07700ea1dfa589c1391af52c4610182f71df52b9e61f862313112b1e7f6885295630bcc4c04a8985c2212a434c2e105ce21a2540c62f1a5929e62d98cce883f109420f806c834306840f48cfc94bb035c04c4a4f952e062c58c4a3b8b0a162c2fe4a2b8b92103c515875284e72ddc537816b1611081e7e3827281f303e41038b5705ad12de06884b682c306240c58b10810f05840b180ef010d08062e58200945b28b459c4a35946a06040bf8aac946b2cac0c18a82945b28b40c0817916c528b6588817d165525961aa835b185518c6319863112c928ae78383ea927700fc02283e89193172453c489b8b5217f21cdc39b0bf91e7e3cf8ae691332f2c11a417182e22e8202dc03f00b508fe11f8c7c908f08f411b8536907f2af45ce8183184505c6584817114dd20862cc8d1a90230cdc5d042219b4208841128a9c8faf1f5c408818703122a1a408ca9103162c4a3ebcab1165e06145b3433d862e0d4c19e479f82e2295a3c5c7d715c91c9641f8f788ddb05ac5bc46e198fe1312320cbbd051a2c222f4c0ef1ba9178e6118b4103162af22d8c59d190115160938e1a8a7b049c6d844d38286407a220c62110210cbe05b832e883318c432043f5819233821dfc5b11c910eee5be8b1f02fe2a721c6c2f505e624a21bacc27183d0d3626c8c46863f00f459942c98b12163c1f842c396e62e740bd8abc857f036c2194299904226ca140cd9b10c509ce6c083e8849b030c269423399921e2c60e421f8b02161c12641fb9e3a3e6a0dbc0291b1d068e5398a2d02d62a32092c0a305a5044e0db8ba080f306dc5ce400f8586003c2ed807906e9003e03c800f028e3cbc2ed82c30ef62c840898ec11ce21b82089c079001e051c2ed82c30ef62c84797821e81170acc1894079801e19543428218801f2574089800f024a176c161808b00f20ed41d081a301aa019c138411381163da403c400f801e0b0c092823303f60b0c0458079001e0a0478e8112846704940458079001e0b0c2ed823301aa0b0c1408def105d08ce1198f310a0108ce3bd827319520eea0d1c6c70466381203cc00f0116176c092829903460b0c34282bf18c601e474a8ec5048638646e942bf85861dec2ed8b210bc50a661618c4683f707ec20684aa83f7140425541a38756068a092c2c303f6022c6318ced0592003e09282c3060a14fc2c5858119da3b0c045814b091213dc0078f41076d003e182800e824b176c09282c30ef62c84761821f969a1222092c08b01a6052c0cd84a7024a158c75e4125858633b432a8303043d022e4ae82bf01160b0c3bd8ca90956019409280b10156174c6d28cf6824b049404584ab09ee0b0c18f412585860afc654808b095610641fa877b0a0210341a68a811b6a04947cb84df0bb62c847cd83bf053234745d0838d03be2b6c6b3441982963b0c22043f58a0210343a243bf8052009c51d42bf92ba0afa1c6c5450a7a232215fc2c30ef6022c65482bf071a176c1df81a304e610641fa822d0f290fd604582c3057e1dec654838d05923b121dfc2c30ef6022c65482bf0ba61a141c58065162d0eee1298b42871b174c761838b019a02ac00e838d192d0afe04582bf0bb60b0c1bacca900ce0194138431f903e0b265e6882e857f0b0c3bd8ca90116176c2558065164202c415f82c90346178a164cdb51f1a140215fc2c3011612ac2ed877b16423b0c5a6429995122e7a140cdc50d8e31f2139c375191d037e06f85de811f023c5c441a386ea13d464740df8a7e188c6d6408b81be0acc1618cef0b02037c3228c5f0caa33b444c858b0b1a07ec3bd8cf5069a0bb42ed8c9f053219ec31481a304f607b429c83790a1a0eec18f879f05020c4c12b8865170a381c02880250116053c51582731276176c694884705921c9465b8d3b0ed20afc43b85e90f1e0fdc44d4281858607ec32a80df0c8a19ec14c877b06f207b429c876b09c613dc0cc884502ba2dbc376411f83ae07445d240df858607ec06f8ced1b8a0be42ed8cef07ea047c527815d105d037e2ed82c303f633bc1fa83bb06e2293c189814d095a19dc67682f9023e33d432a86850502108c06f8b6d0a8228d2140c371029a0a021ddc58b0b020efc1dd84f518f6403a08fc6550d0a050408f80f301e233c2527c58b0b02293c63d8d6d1b09293e27b84fb1c0128ae5158a4f170d28ae52e817502e62b1c5154b3782ea05cc51d442f89ea10aa1fac2c319da2f3416181fb0bb610bc31d8d651b4e0fd42538d351cbd))))) (q (q (q (ReplayFast.packedGroup 6 0x2721d0c07d0c8a1a642628db3107605740d686871c4201f413b864516663c5426b84d90986119c1d08fba952705746f686b4907701f43228699098a2d0a100c83b0401025e2e3809691db38746ff83ee8aeb171c2d483df022a15d21efc3df0b920f6478385fc91cf307c2708c208be717b42f9455f87b210aa288c12b026a2c6a12ac26704a90e6e2d4839b0b2909967918298828b09bc2c685871086157c2fc836f0a21028e1b08ae881370064091407d80fa05141da88ed04ca026c30e8c7711cd026e343809b05aa163410480a312be3b6c7d94925965632aa473cddb013a3da47d9418391ce060c0be8a9091db13141da814515b2134c6d948579dba0c423cbc5fd0b523d5a1dac1451df20ed2376c1ad16651a76564817f14ed0ed60a28f1d1f661a720a2c1451d0e2a4a1a1cedd15e905160a2807d076a249440b814500fa34043cb83430dda244418546ed902e051403e8e171a02070c67d818f05da0c1463f8007028a23b437788570b66319c1f983fb0dda238c2b48a4799d6135a2bac5950aea2c321a1c343028a01f41dac2f91b810d0e0a2807d15260d0c5d88143021a1eac13f89bf05a90d0e26b807d028a385c5498a4705a20b4c1da86230c5209fc104826f101640840cd847700a600941a184d8948f31fc1828145148e2b62549c14511d5291e26c8753098d24960a28772811302240ad491181b209c2471c91105d2238a0a2c6e1028916be06d8c94876b205c68a830a828b2eac5a1410f970e2d7c5768ade81670eac215409981663f1405840978b4a17f203ec15d028a01f418388eb028a01f4180830701aa025c04e80991e9a31dc7f38a92813305742628db2812f051406a807d060e057426c80970146027400d801100322cd46d983b5021e1a0c04c8af90bae2a4a087c15d166d01f603e8c09124901f60a28a4701b2205c087807d0b5e31d47108097014609c400d85d504a916be523814501b2202c40b807d02ba136404b80a3013a09c403f85d717ba1a0c2d78594981305145238bb181b240d2523c30d021f0514182810f02ba31fc59b410f828a0c14087407d828a0574523807d17de2ec460486e11ee5302626a8f0909b12fbe182877280fb1ab40a2826f012e02742d48bef0d0601f25f7c2db1432296e1378a2b812e02742d4807c945336641c28a291455291e0a2826f206a043e0878a46828b051452d4a4782ba23ae52388ea828b39fc0a246ad8b8e172426c4145828a2494356806102212ec6683815d17611ab63568a5b828a249663f815d14b51ab681a8312873f37ac26a4145821e05140ae839f17de1a141878db30d5a3b740518e1901390e7e34283130616205c6ed8edb0d5a0bec00d81c3073e16bc03e439f902e3b6c00d81b301a6028c6ed90211c420b6c262839f12492fbe0698798828b057426c814501a61e644058ddb01462f742d78683070a0c2c6b1859497bb388416d8aab16c20614594414598fe0c4c0ae82db170e051474182ba978b13140b04bb1898e0b6c48c4b8383a63672523ca471a1e2d42523c16902ea291a3cfcb831e3a1e7a5d5cfcd0ab11e7e3cf8b809707367c5c04b6b9e2a2b6a5afcddf02da2d425aecf1d15b72b6c0474b3785b62e1a56dcb3714a205dc56f4aad95b62ab45284aed82d22b4a56ccb0716e605b460b4a6182562b52115c5c10455089e1108bdf1782089c5504a5b85b623b2139ce2104e508465d88bdd042229824dfc5871afd1fde2e487f70bf9026606a895f0131071629681c4821f044408780611dc126ee582817714d5192e32589be805f1434017492595da2fbc5d589249233296c48c8b5e8afb192432789ba88c311846c042db8afa0b6a098c131026a2b62574c35706ba30a255fc4a5094601b20b2cb8316ba059457445578aae32424d2c3fb11e525860f681b2924b30245e2892492bf03545b5491982d62bb2476c8ed16c11b360f685ad0d9923b67148af091cb2afc4e141338b9a196c099456f84ba394c3d0856f1a4d238e17588e28fb7131460b478391ca246216dccaf05b6257a377c9610fb60ba447646b990860c2a2dec63d0ac2114a283c5070b7a1ae2329c1a91de9184632989be8c1b1944620460b83ee0e04305860d0c221e0c7db460b87021bbc7d387630c162692472c2e905d6239262bc62f0e851c562d08c6503ee1edc3d78c570e290ef621085a9077925c6789867e8143174405049698ba23e1a4b0c97105ca2482488c96105ca244248cc96905ca2462640c5d104a1310632489a891d72e2452f816716c115665368c1702ee2c1a16dc2db05be23aa1a0c5cf0682155c7c341bf837e15647b14933908a19e2349c6350c5e2752346c74311dd184e3248dd08afb0b8c49941558d1a1ebc67f8155097612e42be86130d2530e6084869a9857188c33e4c278ab600d4541867e979b195c2e881338b3604ca5e5c5391f692e7e2e5826b1d992e1e5788b8902ca2d82525c1471ef51a5617185990d29290e5218d4f1496059451b4b339666305a1eac03707a9162e2c2858b0bf12d963228c9f0c4619ea310c61b0c4219ea52ccb5d15d205ac52c437586ea2f7a376cb010dda299a5abc653067230e2595c1d103b62f02556cadb016e2a62541c1eb036505860b08aad165606145b1416182c22a340c38a82965b0ecc5204a278ed6058c513470f83b6) (q (ReplayFast.packedGroup 6 0x43a06fc2f901bd08b611681fe84931d141248d2e84ab3d6443d422f86020b3a04cc099005e13ac26f84c9071e103421183ab1742310c5378137017e065437986cf01263bdc03780ad158106d62cc890e813300bc26484eb07562e8453781751831016615782b115d500be017888500b200bc264850309a2133c04c8879189a1c1c43b88150b3206d46f488808133140c26784d105f231d4736822f013221dc40a86050b32001c6418539106508be5af88630caa09520dac8630b8635140528331045e196c0da422f84b221ea0dac5cd18ea14dc17681b5045e07f44394259867221fa04cc8a3116a16ec45188b1205202941e64059805e221402c802f013221e4281843904ea09642bb889284eb18d444b82c5099a09d2162c89711aa23042408cd284eb22bc65c87650f722034430409980b200bc26485030132221c3cd8439058a31ac2668337112221b43bf82f302ae09d219bc59918de15dc44542c588723fa42bb888e813322f444680990f3622da04cc157104101660178885099200bc43c84390a061a1c04c80591bd20b14266815519721d943e38863110e307c30742c59c860b1202cc439000e166440a8155099a01620aac8ab04b222ba04cc4c9005e21e42818687013216a46f48e5b10c62c841628c6b099a05542e0887710961684305415590c216840aa42c58b52137451485c912be1d4a04cc02f10f202640034155915e2c5c6ab40998b32140c02c84cd102a21da03bc815115d01664438fe910f500be02c84c90a0601dc04c802f09a2054c31c87671a7a1d8439b87631a76133c26f89ab1e02055417d8de918ea271c4de8fb9138505564d589c7126e260416284bd086e267a017c4d102a6133c34284df05f231d473682551e0224dc05281550b8e320c2ba8fa3013a00bc1a18a9082ab001c4d589c7133e0ec44de40998a0613440a986390ece34f42678c551916026449b89811ac231a204ccc8b02a618e43b18b4905f231d44cb89371aea26ac19c89bc80ef016428184d102a6132404c807702aa37a419b8e7d0ece1d9469e87b9088e316c29988da888f1a4c3464337866e25cc4c68c7911e50556268815302aa39f43b287b9161a001a0aac007132a25cc2cc862f02a90cde49582ef12e501de28184d105f239b412a8076805f1ad455a802f0fd5095617c8dc704aa31b442b4077899e0be4268815300ee0d0c5a88b67066e04740c1407780ee2ad204cc0590a06134462a8c8b099e111c0ae8099166d111e645815305f22e3403b877316ce3a540c140778d76150440f4059888e054c02c861100ee132428184cd0c721d943e38d91138e3e147ec80071bd224f202cc0770df23444308844702a618e43b287c71b2234c44de8059126d18e673e8d5913d118463088447176218de4ce89b111fd1846223807702a620842c1cc71000d111e22389ca82ab0b8c0aa444780ee140c26684470b06179e4d889028b07054c2c189eb1cfa1d943dc87431229111e03b8d110df231c40a984470c6a35643b287b91c6227144b7444793ea16640a989eb12ce39f465d878480ef132403b85e7088e18440a9863713de280c5008d590c9237a43b28c53128d18de0a986511b061d943e3860f000e37a449b46118b66054c53c89ef1406192471b4447888e054c5d889c11bd218dc4d889170c22237231bc94113da184617a88368bcf272c2c185e70eca1ee43a189028b0718bc31a89f880ef132428184dd00ee16a42c187530b92396c4af8a288bcf054c6ac8d8313e101de26480770bce272c5318153156220744d545e78a06137400389cb135616cc1c28153103a0bd449b85ad0e2101de03b80070bce111c4d645e78876111c0a984b9130626843b287b90d2901de00385990c22111c4f88077189a1e342f344478b3216cc0a986c080ef01dc22389f08bcf327461f86470bcd184621d86110f1a336c6d146118b3218dc64e86110bcd18de4a486391fd218dc4a7494980ee20ee3d7815317ad179e2f38d5c80ef38c471680768bcf0bdc1768ae7011620ec12b8539046625242f34b6990422da44364c1f8c92220a5eec5c90b0e164c5ee4c098b0e16342fc425585f231d42ea820304aa330a5eec3df07d5215e81588571a112f5e67f8d8290d321a47e0884c976319243178c5d1ea1247e4f182df123d279e35d881e92130bac1718908897716cc5eb8e3886ff054c6c18e7d09760dfc4f340999d1e02645ba43438d76207c1a18d08971b39c45c64bab9ca239f25c6c81f0fca29c25c3c5b30b3238ca5afcce710c522660678898961b38e45868e30907720ec33f4b4f9c721ebc6288d5b19912cae5ba8dc514e12c361718692952f38c431a862f11712a3e5868a8f169e062454b4b0d951e2e3257ac2f3112924ee30e8c2a8ce719cc09f418385da060a392c93b0e490a76776829c8c9704ac57a46318c92192a098c139026118463288610869318bc31841bf8ba206fa197cd030692345a01bc037065d0dee1aa837a83f707ec6d94af583a20aa2576c41709b921664bd885905c2232a574c069065513ee27d902294b727a44f9819d13dd226e0f6829a90770acc73f47979ede19f21d0c83b0742171c3428a5b074220ec3cb807d0c8a171c574889b0d32132c6d94ae9874220ec3cb901d1b651e5e2e38f1d1ebe1e5a564c01300a6042a04ec0d512be) (ReplayFast.packedGroup 6 0x141425484a7005e0154808402f936e108400b85050b160ef42d480d5108a07a47944017802e10840174017884226dc25484a70c0209b400b8015159200d45b281b2802f129c25489b70b5217e40f7867520220f0430082b3002e00545418f32805f26dc02d83830cfe00bc00a82b3184d016e1838cf8805b116422b843d087e115431284a30cb2129402d849f08920f0c1f385850b260e1462f8e0d098230ec5f48c35185e2d0418f896501922024016873b0e7a1b3c04a81cd009e049c0958b0717fa0ad47b04095894a128c01f80cb157e2abc53680cd2006025208bc5d70ba20a8a042c2db05b1008e01182fb05da021408b821b11b623fc0fe862f1436212a0b1ce231545045e04280230afa0c0417d82f9060a0bb408b8483000e082c29b81630b75082e497820b05c223e2105c1fd0af2266208bc085004615f418082fb060a082c08b8483000d045e32a8257001e315433e867f0c5a14e419b811684170214011857d05f60c146278c7d0906001c2cc820b04be0b84479881511e9097e5558b89045305ec5b0420b85f6313c63e830109be19540428023060a0bb42ed820b094637f473c87130fa60b844d2420b84ae315433e867f0c5a14e473d8117125e26446be8952822f36bc16e8ccd0b6e248a042c11704de008c2be82fb060a095c176820b09be1c041148937135607f40ab843b04be265c7808417058a38fc042838a84bf26e41c0875f0e0d08a62e383ca841731fc182802305f226d40ab820b0d5622140ae8cc684170c142be811709061d1c1d08884822f008c2be82fb060a095c1768007022e31fc49b81fd02ae082c11489971eda267a105c15703fa31fc1058c4f001e31546b0899f0e52097a105c99711ca082c4dc4117800e008c2be82fb060a095c1768117045231fc49b899703fa26e43838cdb0e42055c1c086ea8453313c26885e6822f0a6463f800705da0c1417d83010046045c2ce8900822f001c12b8117189e003c63f89c71356121c5cc815716e20e3435d8abb02fe36e208bcc7f000e24dc4cb88e503fa16dc4dc87050bd5008e2be830105f60be418282ed004631fc4c04023804625e43fe89290ff2095c08b85db11de07dc2d0848312fe18bc34587b70f6a1ee465b874d0d7e26e44b98c4f12ee19342438c990811045e4be811712fe18bc49485b704ae003429d897b0b9a196c11488ee822f25f42cc89290b6e095c32a8117001e313c4ba881512e5045e33e867f0c5a1f3a011c929004625f42db8c7f130214944bf8e3d0a6e058c4b989750a0a02941f981168a4b25f463f8981125216dc12b85250c5e019466684cf0a76357a2f3c00f0b1114967ee88728047171c011898107971a643dd86170a49008e49488ef03ee1c044bb85c704ae002c2f389730b8602944dc87090e1a17cc65f8d4305ce252c13c802312f60ce43c783cb0a720fcc6bb45f3925225cc0528c7d1555179e20b84d10a0116ee19b85048a6f127c007431d9d1e2dd2011c65b0b8e1a147bb8537063a154c1a380230be5162613a84fe84f3078c13c457d85f21ffc2be858918fe208a2c4c2e10fc115f60208305007e1c4a04cc4ed09d2026210bc5a11a921c0c10b43c987922d247f54577801e31520dccb111a2606e47c9453384ea13f2292c52504e9113e3b286bf0eaa360c2728179089d140e25184a50d7112f6484891e84f3012c13c44bb860e207a084c10917350b6643482d8874b2b7453a817b15a10e661d283990b2910de24e84a110850ca63178dca82ab09d427a8065094212743008539108613a423e84370d1213246f487531f4616242e2832902aa18bc31886690f421af465e830f06260bb46fa86150c8a09dc489846109763ff20aac4bd0872272431b857d126a3e9c0aa44bd8c6e22e225dc7531bd23d4a194c15d05fe0c444088a8f06521e9a231c157202d0d2e0a08463096215ec1bc858a80cf13a413a4065886e09d4005834b09d2019403384bb196632a46a08271062512ee032895d0976183408981ff045a053c7608e2118da05c45b444bb92ba044c0ff8ec11c4205c444341e583ca3d721c6c30d037a0c4a1a5c27509d20e32005c275086e002c03384bb00ca13a41a5438d82ba2574089400b886e09d41c684e9001601941a5c95d0459021605880ab003a02141a5400b9bd232a4005438d84ea13a434f84bd071a0bfc61244bd8d1237a4264422d845a044a25dc26b18da0bdc6ca4437897610dc13a849f001e221c2f389a0897709d424f895d086e13a45c381128017260c4d0898b135a240c31a800a888f221c178c87305e2218a0d7c38d12da24e20b1c275093e257427481af088e09d4274849f12ba1dec32b82ff037e21142e8811303fe058c12280a91d9614da21bc4bd000d06be25e8275093e10dc13a84e9093e06bc25484a7120a0bfc4ae844782ba20420d7c4bd04ea127c0d78437801e001a0d7c447097a09d424f84f509d20574281830f0a660bb417f81af070a1a8c2eb8e2107ce2a7c0108e9d0ee506be00385990976054c21b81af1aae244a299c503061e0bb44438b4f1101140e045868905b621a225ec2750952129c27a884318c21802223c68909910b1620b82c4838310fc0e08724886f275c10d8914884704fc33e43ab8cb2258c25f43438b663f5219bc97106250b16268850284eb31fc04c425996d6))) (q (ReplayFast.packedGroup 6 0x11f41788c7f07c20fa41f588d511a2235c2cc8fff119a002403b43eb899e11e21f4c3e10e02221a1f0c3e510f2346463f8879093e234c60f844c85e30bc4720849f110e002443b8879183e10c2004c4cd00110bc643c84a1093a11f41f0870100b60fa417888870c6210e41f5841710ee2d347d343eb8b9617fc6898c930a72165c194888485e30fa41f084a1093a1c0443c83eb0546105c21c88870c620bc47d3887687d70f84250849d00b60fac185830f03e603221f5c3e10e020bfa1f0c3e107d3127c44143e191020f841f2cc7f11090f864d7887e87bf18cc32486fe80130d1400440d18b1a161c068879c805b18bc2b74011802200b2110c0110441028600880a080cf004403343cb80221622064c011019106ae00881aa8793004441243c5802214ca04cc0110131055600881548017004400543c18022140a1d5c011075501660088058877b004421b40658022019213ac01104e905160088144874b0044247438d8022155a1c5c011157d0e0e0088932866f004420f40878022021a07cc01101f10c960088566863f0044416431b80223ab216dc0110fcd0b260088ca2858b004457f42b5802214d2151c0110c010a56008848285230044575425980223b9211cc0110471056e008898681ef004448240f5802221c2036c0111089016e0088842804b00440124053802201b2028c0110a29010607b8a92807f164c1f5401589b211ca009c259166500466c9805300a200440cd805a802303d400a84ed0026004401f804102b61f2a00ac0110026056c00a427d89e213dc623425f9886304461b4245878610ca120c1f70a0d079e5fb83c517e9056652384d8802b00fc0208015168a06145bb40f59b26016e01f805a81970c94348402d81ea09f40ac4009848a00b423d81411a723cd42e78d3919d6079c016847b028219c406580090592058a065c3e70b1e3f4a016cd3906f233ac0f3865f0b9e3e0c0658f3500da154422c802d0822002478881fe8197186c2e780cb07ce342c2c282408197186c69c80cb0e9e17c4120cc8d095d032e312861b19d6173c3ba83850b5a0fc42ca8241019500b630d802d07d1091669c837919d6079c32f85cf1f0633dc250841300da0f9c1f4831b0b0a02a43f6804b0c361462121c5bf014a0f22110c4ed00cd028617b80a10d01086e09a80c51a3d082e2eb8cca83fb239c5c741ef971e31245b341d987be2dd20e9c0cd206906ae34185a715f105f64178e8f074905d63a58dd90cba388a0b1c16308ca257202bc2771c1d0156747811b008b09ec64f40439516040200ac6d5002a2a645178aab02ea1f4200aca2f002a2a9c0218013008a29dc59a829515362aac10a8307060600ac12582210fb9011600a8aa700860c1c1818aab0056092c0bb82210f99005600a8ac914ee01045438045008614f40958a9d03a2210200ac01500aa0a0c02b828302f901160298013008a0a0c39980450506005402a828d00af06cc54d404580822a1c0228ab71582112c55d844900862a7402980570356074c38d864b0cc212cc2748abc83a7011455b8ab906aa010c02087c9150e2b042258abb153a0744095850f0fc6349454c84f1101e0ff42028403100e20644648802835701045438045156e2b042258abb0892014c02b84ef095905f602980130fe904be71088ea80572fa401586e08253006475040ad8a520f84701409387b212da03ac0ef0e9500ae03a802b16fd01ee03581cd068e0c54199407597d613b45f4405f874e01ea015c18f015a29f46e4802b1c421f943c5402b97d2063c0568dc903de02b4591818f14fa37245f587e515ca038c3ea81fd1e4a2f940be8081025e05e401c8129142600ac5f685ff03a6359c6b88d970da2001c20085dd0bc2024c03a87631ab100ae0568b23031e29f46e48beb0fca2b940718bdb00563c945f281ab03b22f9c7e8805f051e14345d341d9829a13a433b8f34835700ac0c780ad1b9229f45918beb1e4a2f94040812f0252038c0d586dd0de6065426f84e117ce053433b86a91f3e2f8c7098be083a707640e98ba71b1a2f02015c0ad031e37240fe802b17aa063c0568a7d1b9207f45918beb1e4a2f940be8081025e00fc01c812909c22f9c7608ae5144e2f6c67986df0df634945d38e6f124907f601381ef9c422952015c0ad16462fac0c78dc914fa0204097812917aa3c945f2817d007200ac5d387d51ace3634492417d86c20d541ad8be717c62f84079c3e308b61482056cbeb015a063c3d3831281e3370c246889c81cf0f64275836f096d02b60f78be7031e008400c80e101ce03bc3de8b5902f605f45508bdf025e02b41f283d907c62f945f184e1007a03c4725812115ca2f9c50a806900c202ac1228243124a3ac47068fd081e32f9c1b080e715ca038450a844908de13346b58e23052218f44d940ad81de2d640bd8aa1031e03cc078801903de2f9c0208a15015a01840688be509c204842378be904ea33c414c41ef8a622faa097c0b5018e02b41ec8be4825304a40978b231d1e2b920d2c0e30df60a347e4419d9a562c0a06ac18f0fa613847ce40cb8b9e33ac2ca8ce5034903260cc819700d902562fb850480b701045ba40358caa008c40d40178ab6005a017c97b13a606744e64017805e159c4db84210b16005c1de805300aa015c808402f936e10842c58017077a) (q (ReplayFast.packedGroup 6 0x1c4a033c06700422ca40708b61045203340c28aaa846b306c3578bc68453305c03390331831038660b806701d23f340708c191dd62a4a10cc4f90f55038660c806704520384606846b00ce050c50c82970221038601080e106621a9c10c422989da305a0dac221182d05a60eb86451d09019e0b48c19004206d411480670a0a3c943894229836a3a143228219982e075e63984c4836b2d845c4802102f22ca20b4cb8900422ca4760812d82f22d82070cc191432117410c40c782da014a046c0c7011a303a069c0bf04aa297a062c51d178d023605f80b9011a297c555840d1ba5023650c80c5017e02e45ed8a5f1556374c30c839d075a08d2010c021183100f67148b60806313dc60b40218a620234010803114be02dc06180c11556303c5ed83d9047e13cc182839f09b100860108a5f006302340698c16804305a45f88c130272075c0da8b61011a04f40188c0d08da04b43ad8e71004203845788df1181e00f40d183931816090c0738e96807b009c5f88c1302723e84121857101ce3b6455586c5071e3c5a018c1d716c2009c0b48bf1182604e40da808d007a0d5c1148d250d961b7c39882391d1e2bc47d080311efe305c5d7828309da14347378ff318362f1c28e8546847305a45f88c1302720d5c013803d0452349436f81d716c237cc7478af08453075c5b08073036a05a45f8808d027a076c0ef8e8f01ce2f6c60d81370472303a0ebc075011906d60468e8f15e22d8456c8e2901a7034c393416982d22aac0468303180e062403a8b6082d302340668727182d04de6058fa10dad02360468e4b011a1aec5c4813709be14c46d78c1714322d840bd8aab02ce0c4a09bc531036a0972073cbf103ae039a046cb89048a06d4224845f08da11bc6068e8f04c608a452f808d04f5039e1268bae811b304c1ab803d171204dc50c84df1b5e305c0468167051a2aac1c783a31dee302c7d086d10e5a05a2046cb891826305c6d78bf115e204dc50c802b011a076c33680e71e4a1b7c7d08df316c10a365f88af10052304c4b580dd18363eac0ef86cb1b761cc47d084350bb61522114c26308be2e24237827b1b5e3a0460b8aab1e2a08a213dcc17194209d414c426388be2e241318daf0f5a2d840bd87a7155600647744263836a117c12ecc1704ea21f2122c0c7017e02e46078a5f1d022aaa0dace8f021e17a456d41338cc20a0c03e412d86c206d46f88c0e811b2aac5c48bf1005605ec3898c1916c202345e3822301de3a9460980271556143c0ed8b89026a03141958d6f00d2018460683570266098c1ea84df1b5e176c122408d81de3a946098b89005601c4046802703b603141958d6f181a20a409986d109be36bc77b8091071e20043918774815f31fc265404f825a112c6058c1b06b2009c01c825d17b60c9c297872f0e561ce419e88090a3614742a183c3178e013c05780b7155509761ac80270182077436286fd064d095606380b9182e303c7468aaa849b2fc40ef850d1835090e01e850f0ae2303210dc36b09e2116c271421784f60a6a0dac35706ba303418c8c0a834709346f9416d855e3efc14d4169862e0d4c1914133807a0d5c10d40ff89ee4082059cc7f016613145b140b381fe21f40598a431d1e04cc5c741678a2e157c79f83d907522262099c17902ce28f207fc0b302663a3c09e819b019a03fa099c87d0fae033481a8133146e05b452c413382de2962059ce2101663a3c26988a6816721f4059810e821b04340b48173159903fe059877310f902ce63f8bc518fe21f440580d3098a2bcc0d18919031229140bb8ace809321dc63f8133009202cc66f82168167235c2da88d30c92335c45d404998fe21dc10b804919be22ea024c049071e31fc26580fe809321dc0da86590092127c1c785db0166288414642178266221a0dac133110e21dc63f837d0092085c121886304aa21dc1be85b5009206d210bc217117d06d63e287c116921da435e83c7036a1cd4198853912d240a210bc37d0d6e1e4412187c511962f34431413398fe0e3c2648049071e176c10b813318fe0974469865511761a1443b80490a6e0a362da859b071e176c61d8fbd1d6e3ea419083950c7a1d0433c87931c8d09763a48133117221dc0248c3b1916218c3a283f88267012443b8c7f02661d244424133917618bc1df87a5116a04cc3db40b38166088461e4217885630ea07fc5db0856012461d40b3885610bc200404987ee21da001c09d07ae02ca000c03903ae0a3400080ff00921b7c0019026835328fc517817f14a103d6036827501e9032e43d88830c5e1a3c43e87b50e9a18bc243825d0a72212c2d081a90bfe0fcc06541a98a7218bc12b8023042e206c0d486171d69100627c827487fb13340048470870b0e1438843f198322c240b6817302ee2ddc5d08ef914dd0fa660c83c1961205dc537437f991631fc4c0837f193225fa1bfc28506fe31fc4ef437f8782338c4ee862f071e1e943d78cff1fee0dfc44743c187820a144ee43c18c5e0a1434b89d90c8e264c3da87b90e9a1afc1e08191111d0f064158827043a1394273849509261004201866b13b609ac01542a38782128c252867700a22f64151410d969605b456b40ed81da04321f0c3250bfe1414137826d00d9085e17081f9042d0bc64df83a51aa9054615e82f302a22eca03bc879093e) (ReplayFast.packedGroup 6 0xedc1dc807f1db500360188307032e31fc1828a2304d603dc12b822109ee1b1c01b80110042011c25e804f190a19242d9800d00be1674558823280bf0544485404f93ca24341718920808f158433f403780220c1411086c70062065c63f8a230c8a09ac07b825710b62c64809803708a616f429c854f183a21643c6864f0d7a08cc54b8af4806f31fc264403198fe004406c8267032e00c441e82db010a15cc68080750c4618a477c8fcd08ee010c3c185590442097a018c26701b20c1c1828011010a39b42b98d010afe01d430e86231df23f341c180310086156411080368087221401ec84b05ce219a01bcbff172619044ab403181b203fc2788bfb17762cfc5828a6b13760a2410a80468043008417182df1239008648382eb13c100760df838d00da19fa009c3db1a5e03441e840118022000c0698b888007004450c8013155602f405b80bb181e297c5ed8c1909e6305c04e85ef0005004e710801114be030c6078a1918320f642798cfb096d004601e8031002636bc00e8bf100222aac0108243165100760338031003a3e8401e8c1308fe004c607836100422ca457880e300520a940738a60803b00c4609803d0026303c60c836109be0084594806715e2038c0938039003a121c01b810102060a0c03e804f17e2010c0db404f807a00c40098daf09be0084594806715e2038c09380370202040c1418c1900fa007422483031989010e0188067054a07446c3893b03c22f1a01bc03118260084594801d089630342248013181e30641b0806715e2049c014803914321b7c692803717e206940e881db03be2ebc5e38bdb1836067c29681c5015a142435982310b2900de0108b290072019c5788029024e00c46098013181e0d8436f8d25003a112c6068449007a36bc183802b03ba073c11a401d80422ca40338af103aa0084594806715e2049c0718031182600f426f8013181e0d8460c810102060a0c03e866102321262009cc1900220084389803d09be00dc027801d181a0da40188c1300422ca40338af101c6049c01c8a1901b616bc216838f002611242428521068e3cb41ee8c0b062a171403d83330646014c39581490dc62fc408181df0506361c3668c1a802700746068369006e00f426f80db085a0e3c027801115560084594806715e2038c09380130202061436f8b610da63bdc11c4013807a137c00e8c0d0b5e036c027803118260084594806715e2038c0938039002602343cc8bf103b6077c5ed85f71835007601b8011007a137c0188c1300422ca40338af101c6049c01c835708963064027808d01c2036c00e8c0b0086017c1c783ef11da1bf4141875900fa198424c405f81b633ec216404380422ca40338af101c6049c021404f8062019c7d08c17074602ba01bc011155600f426f803118260084594806715e2049c1e1806f009e30342258713030a306406d8b61011e3e841b7801d00be305c52f823f006d023e00880210062304c594804f181a112c1e1806715e201bc38980db183200f426f80e3024e00e4046801d1816202439d87390dba1d5c080810302661262046c0291b761984122406f8062304c1ab8c0d009f0f4c60c40118022306200ec36f0345004601e84df0062304c50c801106a20d840498c0e802300f4018808f181a013c6078daf003a0204734815d19aa00442b9401d819a00c460980211652112c0338af1024e00a401c8b61003a0f0c7108a5f011a01bc0358373022e306c055801b01e61b0c39c81c3018a0cfa079c0f301cd01be046803d0062304c0338af100422ca40d180e3024e00a401c816b00e63a5c096831506f50076066803118260084594844b00ce2bc47d68dd718c600740378a5f1c5204dc08b812d03470734073814900a504b60148f2b1dcd045e10e80211652019c57880e3024e00a401c837318360fd45ed830701ce2b52027c0311826008459484df00ce28641ec8c630126297c1b783771f42013a047c03d00620084594808f171236bc792812c811f00f41f184df1432033477786271f5a3a7c52f8dd716c2020c04783690125023e50c8c0f182e023408b8595075e3b62046c03100422ca40338af1024e302c7d08393034500f60188c1300ce00845948229011a30642258c0d04aa023c0338af11dde189c01e4255845202342248021183203845558b2900ce06140c58b61180e3bac0da424d84422b640dacef90ab102361148021165202340da8aab0e26090e0c58242836b019c1268e21183203342ac84ed0f31023611480130062304c0108b2900ce2bc40938029007206d4656849b011a3fca0dac03118260084594806715e2049c0738fa1092e04660da8756802700c460980211652019c57880e3024e01341b0835d06ca303c6058c1b00260e945f881190dd21b9c38e86dd0a1a361c2a284910551090e1818c068453305c1148d4d10f908a6018825c83ab1b6c0dac6e50a7903ce0ee830717b502360da8c188063090c0188b89011a137c0108b2900ce2bc4093802900721c4c0bc8181049a2d8460381bd005607546b3803117120084594817916c208a46078c190e260d541ad8c0d01e6302a0eac1cf03aa2f1c6c68bae806300c4121424d80ce023e710808e848b00a474b8d2500fa1b7c771424398fe1f6a11fc1d7098a191431d807c8473297c78a8c168453306479280e18042)))) (q (q (ReplayFast.packedGroup 6 0xaea09ece6d144609dc4318a411bba089a099c011000600ac181884b0426299476d8ef91c4200643d387d6825f2bdc1478bb4825b2d3444341258766080c7ae40f38496089c4314085825e2dd2024c18303dd01160a48044808f0814127824704a101160248ef900923f340968003010a0bc402383031a9601247e688390bfe04940998c7f064a24c433980f30dde01145798137811e1ab41cd40f392620c9463f88390d5a136464d808f01e504ce09280491f9a04ca092c085008e000c181875105e2352c0248fcd024904b610c8558824b31fc0968010818b2c04533817700210216024815d060639b45418085018a04340928047000600ac107822711b504ce03e82210ab104b646180450ddd011e02480471cd1021606282ba809304b40668c7f0606004404280490fad04b60088c7f060604b2062c0c518fe04ca062c011056e07cc031830300063be4023815d18fe1ea409b87c31d4e03145ca41379f9a1bbc2ac8ea7008a230a099c2b71dba0c0c008812d810a012459687d6824b0494023c3030006057410181270576011c086824a824f018c0f2404780060c0c63f80cd024e04947ae8203008d049e15d8c7f021a011a092cc7f1a02011a08cc1c30d92332a086c003060639b40e181c7040634046408efd019a0d0402940eb8d622cd407582d081072d045ce87d9030206f4611405b828e000c6fb831c801b0434041826d000607ec0a3805b063e0dc41bc858b023200347b44119821a000c04181fb1d820a7a086c08304da00d4001810d074214142fa84211e6217bc14881270232041c0924127800607ea092c29f10721fc208cc003006a04341d080830a0a10847988e85053d04366238083800600d4086826b04de020c747822c8107020c08bc00316b9020e0018035021a020c4178e8f0006043a041c11704d609bc0558c7d0036006404181ab0989045e0018035021a09ac1378275077a045c08c8125105e3a540558a4b0ee504961378e8f1eb63b845f74119800609d401a810d0231045e0018275077a13d401a810d04d6045c08ccf1d1d8205c208bca8f10220d2c63e410d84420e82081c035062104063b580f78516219a07ac4f1188d03ce6018b2703162aa2073c32518e20ae415b80e705223b7c07140e785720a441f040e384ea1412070cc6d10cd036632e8e5881a707e41708157190e2b2c16387650c121ee440640d180ee13fa062c4f300f902c605885c90f39022e15980350626019c4188325052a087417f876b04ee050c16a87ab137d010e01a808a806f167c5344035806a00da01ec0e3162900de001826f04da00f402186e1006d01ee037807a818713ac0b340b7860212ea056c6ef162d027e086816480a3008c028409d8d0a05d204ac2210989023e11084c6811b1644068407f89e616ba036c4f50801019e185800306190176652820680a31a146744037800600f4137826d008600dc437404380da09d404a867e807b09b41378003007a03d413780510aca00f460482b9060200dc1358c7f0006010c1698db71482131443540438566017a01ec2b9006e09b463f8291066e132c437403784da09bc1c586591b5100362d483b68007000c0068c7f00ba2214046803c801b010c0068307060a019c3e18037011a01f2033c15d00860c146e0805d060a010c6e0800318fe01ba02ec043001a0c1418380d9033604f481a800318fe019c16c8b8500b9010e021807e80bb2fcc02e828b15ed0236183808d02861daa02ec0d917e62cbc5e4812b03a20a9c38b86dd19e640d457b4043800631fc021806e808b0bd40474043860e036400690350ed631fc001830500ba1bbc02282f5011e15cc6808043076a0f02047c93705d234ca046c645060a31b435a827719b20514488407f8006221c63f807b00060c14425888505ce16844338ab518da053c43185c10d8101ee018887280df01bc1718fee80df23bc175898080cf078c183830518ea31fc0d38084809301d402440379026195401b8c2c808724ec30e8623006f0b6c33d400d860a0364006803700ce2904110804300ea178a021c2d104fe1d2c0b04037801a010c1928911060a010c6768c7f032e00dc088800d01b20c1c0f481f10cfe03fc023805d00de2122021c043188d01be2ac8b208087010c033c03700bf31fc023404380be0c1406c805d1cda00dc2bf87c309ee065c088800d060e31fc0088b931092010c49a86ee80bf03640f8800d04e207c42ae80c880bb3be4092404985a209fc3a54047810a0042022ca6502ee2bda01bc197060e01240228305156a00dc00681af184901161828307008a0034023404f84423d0a01bc305009e0c1c022800d032e036401b810b003202ac3eb4037809e00dc1108ad8809f00dc11081971bee3c742ac4037860e01140cb8049006d011674780450e9501266fb876b02b900de32284f1001a0364183830504ae2ad402480370cfa19fc30f8f270a3e1f5a01bc03710c6221c60f860f0b821f5c3e2809f196e379c4394049801a0c14023c8c718fa1f5a01bcd5110e500c65448884801b00340084021894e011a006c19701ee00c4006802118fe0c14511826b04ae00dc42d804f00ba225402488a080bb0b84563888906fe404c2d9873500ba287c3db820d0721013e426884f009301247fb901305e6308a01bca231fb9008620e85ad065a) (q (ReplayFast.packedGroup 6 0x16c4329898483af075c0e681cf1bca1edc3b484df0cba07640ee853b083216c449f41dd83aa19744d341d98c463e420ebc6550cba26a20eac655002a137c732807d039f197443d41cd8cba069a00ac2f90d6a00544df8043060e019a0e2c08b198103d607a819918f506165bb8b45030a2b020e1c21300e61c3a07fc2b300cd03d607f80f520410416022810c809b013414582ad0926041208ac2030229070663f8ff4806331fc018407b98fe01ea056cc7f015906fe63f8a5a836f31fc471408f98fe023a0d5cc7f1069069e63f89aa834b31fc49341a398fe27420d0cc7f13c5067e63f88ac82ef31fc49b416798fe27f20b0cc7f138d055663f88de82a731fc4fb415198fe27ca060c0c11ad1025663f8094829b053414c894f12ae3fcc21c875d10cd053663f8957029a256c32e83490e0206c44a5815712b225345d58954829b253c63f89570c9211344ac40c98e8a375c28240a19e4a3bf4282409998fe0264027806f1df23a242ac406f8022005e3768b38801331fc01688f900120284479840d11e2005c47e806f12060cbc48040a198fe24040378903002e401c47e400998fe240400b88fd00121f0435e8152804300840a8400980de240c00480c911ed002600487c10d7a0552004cc7f00de240c050802d11f2240400b88fd0b3231bc479800911f6193c30788da814331fc480806f1206005c47e8599005a23e40a688f718de23cc05088fb0c9e3f5c0aacc7f1202005c47e81539c6218d447a414d98fe240400b88fd029a1f0435e8e2d03062384636807a829b01bc48180c9802e3d6447e40a187fa33ac1a284cd0381005e63f802d11f201bc48180a10b7e23cc20b85b911f615ac00b890104d617fc29c85510aa6155447f80c90c92038c23e83288143005c01688f9014237a447840a1814223dc0378cdd1205028663f806f120600b447c890118e223fc31786490142190c47840a1805a23e46f4801780de240c46d85c1005a23e417a8153029a23cc05088ff002e31c447888f715de23d20a9cc7f005a23e4480832502cd053663f802d11f2105c03789031202055428084cd11ee20740a9884a814301bc481900b11e901be425806f02a6028446d814d0ef623ec0b088f71b061d8c5a48fe311e60be47624161805a0fac47c414d98fe028446d8153005a23e42688099099e23cc0a688f7014a170c54683cd1e8a0cc419c8f3d11f5028663f806f005a23e417e8dc70e16338c63a8cd509a2026447b88fb069e4004479406f98fe00b447c88ef00de236c65480991fb901be63f8161120100b663f8901005a060c3d78cff033d00b663f817711fa212c050802d0cba3964037419f833e23cc7a4884a833f0284627802c82ef02840168c4f02ed028663f8903120206ec477819f0f5e23d422687491fca38ac32386490c9e23c447e859711fe23ec31e80a106cd067e63f890119fe3d44425416791fe2ec4425402d98fe240401688fd0b32212c0a98fb111e9031e317864d090e031c718402d98fe171c47b8901033e23c401688f302ce0e0424388f516ae23ec32d8406833f31fc4808c9902cd00b647b816718fe24045e5802c8307378c6c588f482ef23cc1fd81770f721afc6a3884a82ef31fc480859902ee23844258e350d1623bc3178c3111fd05de63f89010ada212a0bacc7f137905b663f89ca82d732d41154013802609220b4c6851f6a3c3420787530ef22f74137802306da01640334167852a23fa0b2c1570f461ebc71886070c1235cc25c416185c636aa023c5170e8a011c77441518ac603220a6c5411e85052662c873f072d051e4628ba0828b01d46fe83ca80a70ddc06d8052827b07a4755871f119e399c2fa83a7034104de00286c28267000c69f8865096209d2023c5cb008d049661182251579031e22787b8801313341a2800903ea11cc70f83c480870494021801501c6099400a8125018e26fc02180e318961a1c14c8137114904b603580631a0a014c164889a824f2b140bf8a72824b031c13b8015137e0b542ff8a3b0c8a1a1c7608c9f1dbe3294230857b0f5a31b42a081fe820f11043cb40c7818e312c00a8687008600347478107028e038c4598125114a132c0b48b2b0b520762083c0c704ee19140a28106824b3c8c45940c784ee191464f822f0562051202cc2b1055e014a00ac059002a031c32281d710dd016600a80c701b2049413b842700b20f2c3b5829b000603240cb81ed1aaa041e6fb82d481b32bb426b40c7802a09dc17c8e6500ce33645ec82b100b2014c20a84d4802b036400a84290836109462584d9095d005613b80c705aa0054157816d01133a243b54015811209dc06382d506560494148805306d2105400a40c7811219140a282770b1a161c0448107024e031c06d830300a6226c6aa40c784ee0224063816d0521031e2c680890b0e041c093812d00c6031a096c64504061a64166808d066e132c161412786ee17ea063c2770112031a083c089020e0a443d5830e820f02240318dfb0336016403340898562019c0448203011a0b34158876b0276050c5ba408984ee0b5434382b10ed6050c1898e6705621dac0838088824b09dc092898904ee049464f814d054207ac1624125828e049416282771c4e05b2092ce27008504360018199060604cc590812d027a0c0c00181490766080c0928127021a) (ReplayFast.packedGroup 6 0x6f463e80c30a2e02ac5a983c314a62edc00c8179004e2c742058aa31771046e43281831536033c0de80ab16a600640bc811b1639060e0bf8b1d065605160bd8b52822f08dc524801f022e385c0de8a9b028a219408d8174828b08dc52481171c2e06f454d801f03c605140e4417582fe2c720a2c17f163a2ef40918d6f1e75045e11b830104f2017a053c0b9014e030c54d40f781ee2b82053cb7b017e294a048c02305fd005e001801711d6030c18e810e802f02440088003014e088400b40a78122000c1e58ec1022d02460018b5d000606f40d6801116723a3c11f81fe810f0c0400180870f3e3a3c05340878602021c52b80031702030c553817b01222d6a061c23b1d2902461808003014e021c2f48a56810f0c0450b80031702008c04884df014e2ffc2988bf917fa030c553817b16b613641e783d7010e0b341958e6714fe1652043c00306022fe45ff802309be2e045fe8a1701862a9c0bd8b5b09b20f5c05380870bea29fc19540918602000c04880a7964a2e0468e8179037a2d6a048c3010022000c5c080bf02ea065437986cf012208545d481e90de21b6437b802700463a3c053876b1cde15fc3328bc3003e385c0c1814510f9060e0918a171ade11a42378bf50c562e0c2858c00814f0bfc54a8789043a2a9c0538ef702f60f0c1c78b5b17fe03bc1958d6f1f7a079a0baca4d1d1e3852048ce9101222d6c03881bd154d04fe34e8ade81e70bac00440c7818e2a62028c0ff027e19542ec85d31fc231d403388e901e60c3c028881e81e7019c6eb804501e504fe676868500ce18f409f4169882e133428041678dc22dba0a8c79900cd02be057815102b90586066874b01370064055406f84de000c0378a350156026c53841338006301451a87de82332e045cc8b13174504160c38b4481e7000c07940639a6e309202cc06303320c0c007810500b2127407a4063a046018c07a406b8bfe001a031c06b00c6052c6bc816106060464099816718ea313c4748dd7044d059e4b6816682670ad455a88e90265059e0a58d79024b17fc0b341198bfe0464092816786ea001a092c645035e1a1c55a86b504ee32942308e691e323ff449541198c8a1a14727865d0bb211542c082930a2501ae0228063029635e41819021019a218c01586e10249018e0b3814b1af20c0c0358063019a092c02f8e6d023101ae0b3814b02d201ac15b84b482d30e2c6a041678296066c1598eba82c30de40a586770969057e3708ad882af0acc02241538b263b4a0a8c2cd1e1904be0978010815309a4054820a82930be4007411d90ba1ddc42a40fd8bfe14242fe40cb8ed6219a063cabb09c22ae200ac01510f500de03d80108063019c086830e802b0f9443c8fe9002900be0188872802b221c2248873002a00bc645857710c6219c1778e5707c900be00a803710fa003c01782fb0501022e12d8008806f00541f280c7110500561f2801510c6112400382fb001e322c439807b01950056045800710fa00542e38fa310e60bbc43a807b006d022e43984df089203f40ae80070116032c16e814910ce05a4057811d188e1e541f1848914b9052616e829d10cd047605787ca81fb03f443984df089222a404580cb05c206aa07ec0a50786137c10e844902ba1354560811d1bae044a045c3e5052a21cc5cf8863088e022c3f4886681bf133445540a18012025e441801105d60582023c64502c500be00a802a805b020c72c40158046003e007802d0d8e31d4463868504d6080404b84f3008e3ba40af821f003639ca007c02d1fc2005436382210baa3d2c63a87fb118e03f4003800f014200bc0d380df037e054429d815281bf05d406f81a10762068a06fc15716e212040b0402f8b32037c01789d5102a273a017c97b0b3214ec01787b3102a263a06fc15716e500b63fd88c7005a206c07e811d0a82375c538402d800e1fec0078149118e037c01686bb0bc503f63fd80fc8293231c06f87fb0442177c07ec02d002a057206fc0c91bae09d204ec7ad1f961e9a041c2f9002901be4f38048802b01bc00a88c70cb6020c2ea8203013a39b406f40838c460054463865d0d76150440f8003059e005446385410cb616347e1853f01e608846f680e9021101be00a88c70cba188c6de80fd005b01246ec87d6802b195414c802d002a0be43118573010500b6016806f0caa121c441816105d620ec0c140838cba266c31182d118422cf40c0818b173239a455d40158cba003c003895d0caa094c17c8015171640843708311010629c2099c30f1cd2089a084c011036a005a037c06f0cba23da07ec1150a820b5a06fc1c70f01027603182671f0101be3118f9101fa19744d1865d0292261417c865b0caa231c0b3806f01be15047a281cb013a04cc084409d8cb619740a4898500de037c7a281cb02ce21ec17c88c70a8232cc04e8109844e24b204ec00310ca3c74084406f8cba05244c2816705f221ec4d38221118e197430b800f019201bc04e85e280df01bc024416785f21a142e38e651f4610842ba822100061414298886a8293168c07e865b0caa19740a488b302ce26cc4fd894318ae09043db414985f219744638149034e24b44a88715131d052617c88c70cba005443d898f0292269a07ec009039a075432d865d0c2e073c6f282eb0f6e36243b481d713fe07644a28fa501fa))) (q (q (ReplayFast.packedGroup 6 0x2b448d40cb80ea3f2c3a540c98d623f341894031801a00c2056c5ab149d029602f82f9002202b4063886710c60324052819f1e8e2142064caa5051629d2063c1b71a42031c17482e502a9031e46c82eb0349030e0b98126817f37d40354093812604a477440bd984a062456040b9808a019a057c09909b1021e5ce8b410302308a03fc00d00fe021c80a8e748053176c0144007815e001a05ac0fd000d02c60e2800681570bc400340a781ce001a04dc103000d010e02180068123036400340878546001a041c1b9000d002e005800680ff3434003400d801a001a03dc5db00fd01c63fb800680df26fc00340698bb60afa030ca2b000d016e2ed8f1080ab176c4324053864a001a028c5db058101362f2800680931fbc00340418bb615a201ec551000d00ee2e480068073105c003402d805a00a201ac68700fa191402040338242048c030809a805300a401a808305f200cc0a4808305f2177c26a8035800e020c17c83c90292177c03e8c4f10ce0f9443e876d10ed00ce0d88662800304ac000402f8ede364200fc01f062500a617c8050804704b4029401b90f221ec1f28fe9110d003600d800d04d60014001813300de088403b8169019220fa00dc00504d609b4137800300520c340118f3f0092006c05b40298dc200a401a829900063c8a014c26b006a001400184ab0046117c370886b1e3628b2011c0050265007e002806680372ba4019830c802f1dac17f4005807200bc0118301000a201400d8a951d1e1dac2bf4005805e00e41808029000600440438017007200140118301003e3a3c17f810115bd007e0088087000a007c07d828b002e008c18080cb05fd007e01c803b003e3a3c581403b810e00e40178b0f03a23a3c571401f803e05ec05c8087026a000c00b8039005e143c01d8005007a2b4c584809106560154026819480ab018403482cd033a2c1c3c38e6710c9013637a86f70e3228c41558afb0a1a2c2a01ece8f007100ee506817b1072282a002c01f0a1e00bc01c8b0f002e021c008830100063a3c0148131000a28345088a07143a02e40e8804c8053050455180551fb5001601781e9060200e4747826b043a007c5878087000600a456f8ae3160605ec0e88ad316120cac35d846d08de01a42248afd108e0d5c0c985691616147433380050efa151a014c00300723a3c0438131003e09ac11e803b005e07a418082f7043a143c5878017005200f45cc8bcf02f607445b88c4306561aec236846f00d211246198847032615a46228359026d00f6008828b00523a3c098850f162600f402681d116aa2f445e986bb08de14242858f70809b0a2c02d804d0922122c301405b805203c46b3403d805204c45be811903a214345c88fcf06ba370a01dc0b9017a2ab406b8b96803f00bc01c8b0f002e021c00880230602000c54c8a05153a04d40e8801f05ee3a3c53b828b007a2aec01d8aad01561ec201ec14102c6257402a863d0299007e043802f00722c3c54e81d100062a6409a8a05002e00440118301007a3a3c17f8a770ed60a2c2bf803b003e2a8c55d403d955a030c3d8403b8052143c5898ac30a1a2acc1ae84431b8500e601781e900f600e45048117010e00e401e8b1f03a200ec0018b1b014e28fc05f80270a22005c543805b0d8a359c3678ef7071e137c2618b4080b701ec01182ff00062dd401c8b1b014e28fc05f807b010e14440178017059a01c436786f3032a02c402d80f70fa5016e50481e901ba3c4c138805b168e17bc1cc835f166102c659e80b101a901c60018b75059a00e454380a7147e01ec01780171dee0e3c03880f700b62cec59e80b19e260d945a340718006037413787d307fe001a02dc1ff141207a413880f716761dc4733403d80f6012c017403980f600bc02580870072074400183bb010e00e40e8807b03be2f4c508802f03d2033c1388f270bda1e7201cc071007201ec0538003010e144401781e9002e004402d88651a7e09c453d80b501ba00f40bf81a916ea1f4c09f80270162065476080c68163144437a86f7150a3bcc1c4850d1565016e2d28071007201ec0538003010e144400b8011007a02c4556811b1fe205fc0d4813f004e016c7518abb018e0d947898388823701c403d801100460bb412b800905ce05dc0b6817f1b2207dc0b540b184de06f40bc8a0b016101c603d80a70006021c288802f03d228340388117819e09c42d280b080e3000c017808700e207440258b7c80e3000c5288027155a045c5cb8a9900e200e40178017010e004401e8adf02362e8c09d835b023d04ee01386c50d9e3b5408fc50d1721046e0018b9714a22ab40138087060214e41b18cb100b6111208bc039002e021c008830100063c4c5d181df007a2b7c02d8b99088a0d9465840f786c60d6c1c4850d1661030e789813c814f000c0618f1d16e901ee00882f700f500be01780870006029c5bd80110512005c43340a7802e021c00880a70512219c017c01700220c0414d8277005d03be13b829a8157281417f823d01ad029e04380110602000c08b8ba5007602ac135823b014e2a6c0bf8183163a01a409d814115c205145dc8029051603bc35d8b13177a2efc2378d6f108e064c19a40ab822e2e94043811f00460bfc08d826f01562a6c0ba80030086021c00b80111d1e03da0a2c145153502ae2ed803b141e) (ReplayFast.packedGroup 6 0x34009800f00ea39a41f680071df20b2c005819904fa065c0508ac117a22ffc5378b4507d22e4c62180bb044604ac013821301923b1c286802301460982009c013028600346fb800e8027002417b8303005a005c006800f102e3d140d9400d800e003400483030112002c7e6824d00f90036005804f0016002417b800d0096001c1818005005a01f440b8cfb04ee1dac16a84d302861eac037801100260564020401396f205bc533400d80120c0c07780070016013c03e400780120c0c0038021001a19fc31080f50c7e3784009400d800e003c010802d09ae01cc016802109ae19640038687001a052c33880ed0027057c005400d805a008400483030d0e135c32c893b1e0633c2003c02100120bdc73482cb06060014343800b102e33ec00a80571f9a006c003801d00d20034062831b0cfd0036343800906060b2c17b8e69002a015c7e6801b003a196403a80131e0611d404a800c80271a1c337845500261b8460a401d8cb2064c3d5863d00ba19f2003c0090d0e005402b8fcd05ee002c181802d003a001c084401d9f9a39a426c80a48037005402b8fcd0016006c77c83e8803700b426b4015902e3d3c004830305ee00b474480170365004e063800a801b06d400540099cda007400d800d0016055c01880030026011c07f867f1df22584370821100110036187801b00620074016800d1cda005463686b51e36082401483ab019d0056006801d0026005400580551e3a30e200ac02f003a004c016800b1e3a1a6c00a8e8f10d6023c05785ad070900be00e80131e36080c0058f1d0a961a6a00dc031003a00bc00180670f5a02dc0a3801b1e3500be1878033006200bc033403380660074018830f00ea00b400980db019a0494031800b00a200d403e85270cbe14ac35a803f09b500ce0188151061d00c60188013184500c611080131849007600e80330061007600e80319e86002a00ec00b156a02e40078ab5001600c4006807d002602cc343801d013602fc0fe403180162ad400980310006340404f8055022100c60058ab5001e01f4009868700620074022881719f61eac27d807b00b628cc0a18f0312760e8c1c380f88063002c00980b303222ad405c806703fa37d45b6401d801e002c80e8a431d1e024c4534013803a00b4008800b01e6004a014c7ad06560154184402184fa002c0ab80210cfd007600e800318da0bb40338d0105da002c78e80eb15b50076176800b18da02e4187401b98da01f40054015801602b47478170802701640b6400b87ca002c00e869f0026135c0e0400b8036004c00e80150d3e00c417682f710c6170401c800b0086007c43380a700520f7c4414039803a004c00a801b0d3e00c46ad82f710c600340c7803b001e053c734818d10ee00e4038403b8036014c0148199003a1a7c0098015001a1a1c26e8091007602d40308800805f003405583030f321ad476e40298026047400e40138052007400d802f10fa160c01e886318da020c2cb801318de1ebc67f8cd1029e003c2668876807b006c2c1801d0b820bd46c88fd50ede214c0a785a10c0a003c54080de805f007426f86e1005e219c026803d10c6170417a8fd5009100f600e869f0036080c17b8e6d183e137c006807f069a00f4623404d803a113443c4049803a3d1c429402f89be1b8400e8687057a1a7c00d8645016234a46368c1f10c62c84226802f0d4a053c429800f0b4213642338a810092227a00ec01d005321cc0698008803b00b4443401b803a0054014801a803b00dc026806d0052080c17b801d0dc2311c26c80a900ca066c3cc819280cb019c04e8086803b013417b8e6d00da080c01486870cb201dc2918079003a038c0358a7105ae1874211401d85ee080c0cb800300ca066433f893b003a0b5c80a8f5c80f3003c1e58efd00ea018a026c037011601b403988671e9e218c17a804d000a019c075857f025d0136026886280e719643228277097e056c0838efe80db0f942cc8079011a025c431807305ea184c32483430f8a01b43b48f4704b6219c0158f6b000a0ad445a4097811a0f942d98079183e01b435087c10d7a3194070408d80f2022e014888680f301e4443887303760f9203cc87307ca0a140b2886280e7025c42e406d889a214a035cf2509e608843ec87ad003d01960ab810c80b30bd40bb404d811600aa01ec03d009a0f4c035404780b2019a019c221001d00660ae800e80270a1c345400f802601947478003001e0c0c3a580191db60392007c0651d1e003c13980bd16ed003e61281c1001e004c0328b770066011c05e4033806621ca032cb77020a3094008818500260c0c5ff8013000600ac032813900261fcc5bb81db00da009c039816f0426070c060821d06c20d5c6eb87bf187901b67108a6e80cb004c0e0827d1885011e0b08203019500ce1798462802728940e083cb002605f407d882f0382257408780768027004c7478112802738840e0803300da28e400981c100da0342019c0131c4207041e2877300ed004e710801303821404032877307c9004e009805f06760234023807905ee00ca03cc1c100da01e2023cdcd1021004e0e0804701aa13f47108a39002a09dc06b88111b9e004a06bc0471c4228e400a8c6d00650356023864502c601e2023c1130382011c13a408d8b1a164c08a8203011a0f9a067c4d7015b)) (q (ReplayFast.packedGroup 3 0x3a3c1f840038006000401b40038dc22d0c7a1800510be000a002cf431d822cca001c2990006007c00180070566114435880048007001c0a181570002017c00480030216153410b40098286329c34286551c21000e000805f000e050c3d581d30012000c17f815302ba003c26b80af18d6086c790400982ae019a003c0070002205c0ab805f02ba327c49d8b6504b2059a003c011000e1b847cd85e91c42030c5ce40078dc236ca002c08500150006004800505ee0c0c006800701de00ac00980751cd23be47e68bad15822ffc5378b4507d22c245de80bb0001004e006800e800f0024181800505ee012c49280110056) (ReplayFast.packedGroup 0 0x58003013200141f88019001e33547a280e9004a020400081fe800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23744 : (runProg 6 (evenMask 217) (s23744,get4 s23744 0) p23744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h94 h96 h106 h109 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s23744 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4322 u27 27) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),Z5812,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2044,(R (R Z7732 u64 64) u128 128),Z2044,Z2044⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),Z6910,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2245,(R Z3104 u128 128)⟩,⟨⟨Z462,(R (R (R Z5100 u27 27) u86 86) u91 91),Z462,Z462⟩,⟨(R u96 Z1637 96),(R (R Z7162 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2504 u128 128),Z3531⟩,⟨⟨(R u15 Z711 15),(R (R Z5429 u27 27) u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7443 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u117 Z2737 117),Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4362 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1134,Z1134⟩,⟨Z2070,(R (R Z7790 u64 64) u128 128),Z2070,Z2070⟩,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z289 15),(R Z4847 u78 78),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1339 u94 94),(R (R Z6981 u64 64) u128 128),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2275,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5192 u86 86),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1712,(R Z7235 u47 47),Z1712,Z1712⟩,Z2634,Z3591⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,(R (R (R Z7487 u47 47) u64 64) u128 128),Z1959,Z1959⟩,(R u53 Z2762 53),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4702,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R Z6769 u94 94),Z1167,Z1167⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u4 Z346 4),(R Z4875 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1469 u61 61),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2395 u106 106) u109 109),Z3341⟩,⟨⟨(R u68 Z581 68),(R Z5274 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1797,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1797,Z1797⟩,Z2674,Z3677⟩,⟨⟨Z956,(R (R Z5503 u27 27) u91 91),Z956,Z956⟩,⟨Z1976,(R (R Z7577 u64 64) u128 128),Z1976,Z1976⟩,(R u53 Z2821 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4767 u78 78) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),(R Z6852 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2223,Z3052⟩,⟨⟨Z387,(R (R (R Z5073 u27 27) u86 86) u91 91),Z387,Z387⟩,⟨Z1509,(R (R Z7094 u64 64) u128 128),Z1509,Z1509⟩,Z2472,Z3418⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5371,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1836 4),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u114 Z2706 114),Z3737⟩,⟨⟨(R u68 Z999 68),Z5582,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2020,(R (R Z7666 u64 64) u128 128),Z2020,Z2020⟩,Z2871,(R (R (R Z4132 u27 27) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R (R Z6232 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2053,(R (R Z7744 u46 46) u94 94),Z2053,Z2053⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z219 65),(R Z4814 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1299,Z6917,Z1299,Z1299⟩,Z2252,Z3158⟩,⟨⟨(R Z487 u78 78),(R Z5112 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u114 Z2599 114),Z3539⟩,⟨⟨(R u15 Z719 15),(R (R Z5450 u27 27) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u117 Z1907 117),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2743 117),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4386,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1151,(R (R Z6712 u64 64) u128 128),Z1151,Z1151⟩,⟨Z2076,Z7797,Z2076,Z2076⟩,(R u121 Z2944 121)⟩,⟨⟨Z317,(R Z4855 u78 78),Z317,Z317⟩,⟨(R Z1418 u27 27),(R (R Z6997 u46 46) u94 94),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2287,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u4 Z551 4),(R (R Z5208 u27 27) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1738 u50 50),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z1738 u50 50),(R Z1738 u50 50)⟩,Z2645,Z3596⟩,⟨⟨Z864,(R (R Z5478 u27 27) u91 91),Z864,Z864⟩,⟨Z1964,(R (R Z7521 u64 64) u128 128),Z1964,Z1964⟩,(R u117 Z2782 117),Z3863⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4752 u78 78) u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1175,(R Z6783 u94 94),Z1175,Z1175⟩,⟨Z2189,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z353 4),(R Z4895 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1473 u61 61),(R (R Z7052 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3355⟩,⟨⟨(R u68 Z589 68),Z5306,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1814,(R Z7297 u94 94),Z1814,Z1814⟩,(R Z2692 u50 50),Z3691⟩,⟨⟨(R Z968 u91 91),(R (R Z5507 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2001 u47 47),(R (R Z7604 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2835 117),(R (R Z3914 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4785 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),(R (R Z6877 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2228,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5084 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1519,(R Z7128 u94 94),Z1519,Z1519⟩,Z2481,Z3428⟩,⟨⟨Z655,Z5388,Z655,Z655⟩,⟨(R u68 Z1851 68),(R (R Z7382 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2717,Z3756⟩,⟨⟨(R u68 Z1008 68),(R Z5715 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2025,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2025,Z2025⟩,Z2882,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4350 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z6448 u64 64) u128 128),Z1088,Z1088⟩,⟨Z2060,(R (R Z7759 u46 46) u94 94),Z2060,Z2060⟩,(R u57 Z2926 57)⟩,⟨⟨Z249,(R Z4822 u78 78),Z249,Z249⟩,⟨Z1311,(R (R Z6931 u64 64) u128 128),Z1311,Z1311⟩,Z2256,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5146 u86 86),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z7184 u46 46),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u114 (R Z2607 u113 113) 114),Z3547⟩,⟨⟨(R u15 Z762 15),(R (R Z5457 u27 27) u91 91),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1928,(R (R Z7467 u64 64) u128 128),Z1928,Z1928⟩,(R u117 Z2750 117),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4494,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1156,Z6732,Z1156,Z1156⟩,⟨Z2080,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2080,Z2080⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z332 u79 79),(R (R Z4859 u78 78) u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1432 96),(R (R Z7008 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2292 u106 106),(R Z3259 u128 128)⟩,⟨⟨(R u4 Z560 4),(R (R Z5217 u27 27) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1765,(R (R Z7271 u64 64) u128 128),Z1765,Z1765⟩,(R Z2660 u113 113),Z3633⟩,⟨⟨(R u114 Z905 114),(R (R Z5490 u27 27) u91 91),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1968,(R Z7535 u46 46),Z1968,Z1968⟩,(R u53 Z2807 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4757 u78 78) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1179,(R (R Z6792 u64 64) u128 128),Z1179,Z1179⟩,(R Z2214 u47 47),(R u57 Z3011 57)⟩,⟨⟨(R u68 Z367 68),(R Z4900 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1496 u94 94),(R Z7065 u47 47),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2435,Z3375⟩,⟨⟨(R u15 Z602 15),(R (R Z5318 u27 27) u91 91),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1818,(R (R Z7306 u64 64) u128 128),Z1818,Z1818⟩,Z2697,Z3719⟩,⟨⟨(R u4 Z978 4),Z5540,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2007,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2007,Z2007⟩,(R u117 Z2845 117),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4798 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1231 u86 86),(R (R Z6883 u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2236,Z3092⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5090 u27 27) u86 86) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1568,(R (R (R Z7136 u64 64) u94 94) u128 128),Z1568,Z1568⟩,Z2487,Z3469⟩,⟨⟨Z663,Z5417,Z663,Z663⟩,⟨(R u68 Z1859 68),(R (R Z7391 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2725 53),Z3763⟩,⟨⟨(R u68 Z1015 68),(R Z5760 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2029,(R (R (R Z7696 u64 64) u94 94) u128 128),Z2029,Z2029⟩,Z2897,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4356 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1100,Z1100⟩,⟨Z2065,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z2065,Z2065⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z277 u86 86),(R Z4838 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1335 u94 94),(R (R Z6945 u64 64) u128 128),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2266,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z517 u27 27),(R Z5163 u86 86),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1689 65),(R Z7199 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u114 (R Z2611 u113 113) 114),Z3583⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1951,(R (R Z7482 u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2755 53),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4578 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R Z6744 u46 46),Z1161,Z1161⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z7832 u64 64) u128 128),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4865 u78 78) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1439 96),(R (R Z7026 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z3317⟩,⟨⟨(R u4 Z566 4),(R (R Z5221 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1782,(R Z7280 u47 47),Z1782,Z1782⟩,Z2666,Z3642⟩,⟨⟨Z930,(R (R Z5499 u27 27) u91 91),Z930,Z930⟩,⟨Z1972,(R (R Z7560 u64 64) u128 128),Z1972,Z1972⟩,(R u53 Z2817 53),Z3878⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4763 u78 78) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1185,(R Z6839 u94 94),Z1185,Z1185⟩,Z2219,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z377 68),(R Z5057 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1505,Z7077,Z1505,Z1505⟩,(R (R Z2451 u79 79) u109 109),Z3382⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5325 u27 27) u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1828 4),(R (R Z7342 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2701,Z3726⟩,⟨⟨(R u4 Z986 4),Z5552,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2012,(R (R Z7649 u47 47) u94 94),Z2012,Z2012⟩,Z2857,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),Z6901,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2240,(R Z3099 u128 128)⟩,⟨⟨Z436,(R (R (R Z5095 u27 27) u86 86) u91 91),Z436,Z436⟩,⟨(R u96 Z1583 96),(R Z7148 u46 46),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2495,Z3493⟩,⟨⟨(R u15 Z706 15),(R (R Z5424 u27 27) u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1864 68),(R (R Z7397 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2731 53),Z3789⟩,⟨⟨(R u53 Z1032 53),(R Z5787 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2035,(R (R Z7726 u64 64) u128 128),Z2035,Z2035⟩,(R Z2906 u128 128),(R (R Z4313 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4324 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),Z5814,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2045,(R (R Z7737 u46 46) u94 94),Z2045,Z2045⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1288,(R Z6913 u46 46),Z1288,Z1288⟩,Z2246,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z464,(R (R (R Z5101 u27 27) u86 86) u91 91),Z464,Z464⟩,⟨(R u96 Z1638 96),(R (R Z7166 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2505 u128 128),Z3534⟩,⟨⟨(R u15 Z713 15),(R (R Z5430 u27 27) u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z7444 u94 94),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R u117 Z2739 117),Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4364 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,(R (R (R Z6705 u47 47) u64 64) u128 128),Z1135,Z1135⟩,⟨Z2071,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z2938 121)⟩,⟨⟨(R u15 Z290 15),(R (R Z4849 u78 78) u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1340 u94 94),Z6985,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2276,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5193 u27 27) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1734,(R (R Z7237 u64 64) u128 128),Z1734,Z1734⟩,Z2635,Z3593⟩,⟨⟨(R u65 Z845 65),(R (R Z5474 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,(R (R Z7488 u64 64) u128 128),Z1961,Z1961⟩,(R u53 Z2763 53),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4718,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1169,Z6770,Z1169,Z1169⟩,⟨Z2151,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z347 4),(R Z4885 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1470 u61 61),(R (R Z7036 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3351⟩,⟨⟨(R u68 Z583 68),Z5278,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1802,(R Z7290 u47 47),Z1802,Z1802⟩,Z2675,Z3683⟩,⟨⟨(R Z964 u91 91),(R (R Z5504 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1977,(R (R Z7587 u64 64) u128 128),Z1977,Z1977⟩,(R u53 Z2822 53),Z3883⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),(R Z6853 u47 47),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2224,Z3062⟩,⟨⟨(R u1 Z389 1),(R Z5077 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1510,(R (R Z7106 u64 64) u128 128),Z1510,Z1510⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3420⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5379 u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1837 4),(R Z7366 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u114 Z2707 114),Z3738⟩,⟨⟨(R u68 Z1002 68),Z5584,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2021,(R (R Z7672 u64 64) u128 128),Z2021,Z2021⟩,Z2878,(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4334 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),(R (R Z6292 u64 64) u128 128),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2055,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2055,Z2055⟩,(R u57 Z2920 57)⟩,⟨⟨Z225,(R Z4815 u78 78),Z225,Z225⟩,⟨Z1300,Z6923,Z1300,Z1300⟩,Z2253,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5113 u86 86),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z7172 u64 64) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u114 Z2601 114),Z3540⟩,⟨⟨(R u15 Z722 15),(R (R Z5453 u27 27) u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 Z1909 117),(R Z7457 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2744 117),Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4387,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1153,Z6713,Z1153,Z1153⟩,⟨Z2077,(R Z7799 u46 46),Z2077,Z2077⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R Z328 u79 79),(R Z4856 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R Z2289 u106 106),Z3256⟩,⟨⟨(R u4 Z554 4),(R (R Z5211 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u114 Z1744 114),(R Z7261 u46 46),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2647,Z3613⟩,⟨⟨Z885,(R (R Z5479 u27 27) u91 91),Z885,Z885⟩,⟨Z1965,(R (R Z7527 u46 46) u94 94),Z1965,Z1965⟩,(R u117 (R u114 Z2784 114) 117),Z3866⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1176,Z6784,Z1176,Z1176⟩,⟨Z2198,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z361 68),(R Z4896 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1485,(R Z7058 u94 94),Z1485,Z1485⟩,(R (R Z2400 u78 78) u106 106),Z3357⟩,⟨⟨(R u68 Z590 68),(R (R Z5313 u27 27) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1815,Z7298,Z1815,Z1815⟩,(R u114 Z2693 114),Z3708⟩,⟨⟨(R Z969 u91 91),(R (R Z5508 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2002 u47 47),(R (R Z7617 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u117 Z2836 117),(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4792 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),(R (R Z6878 u46 46) u47 47),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2232,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5086 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1520,(R Z7132 u94 94),Z1520,Z1520⟩,Z2482,Z3462⟩,⟨⟨Z657,Z5401,Z657,Z657⟩,⟨(R u68 Z1853 68),(R Z7384 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2721 53),Z3758⟩,⟨⟨(R u68 Z1010 68),(R Z5716 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2026,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2026,Z2026⟩,(R Z2883 u64 64),(R (R Z4254 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4353 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R (R Z6489 u64 64) u128 128),Z1090,Z1090⟩,⟨Z2061,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2061,Z2061⟩,(R u57 Z2928 57)⟩,⟨⟨Z250,(R Z4823 u78 78),Z250,Z250⟩,⟨Z1316,Z6937,Z1316,Z1316⟩,Z2259,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z493,(R Z5147 u86 86),Z493,Z493⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z7187 u64 64) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u114 (R Z2608 u113 113) 114),Z3550⟩,⟨⟨(R u15 Z765 15),(R (R Z5460 u27 27) u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1937,(R (R Z7473 u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2751 117),Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4498,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1157,Z6735,Z1157,Z1157⟩,⟨Z2081,(R (R Z7826 u64 64) u128 128),Z2081,Z2081⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z333 u79 79),(R (R Z4861 u78 78) u106 106),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1433 96),(R (R Z7015 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2293,(R Z3260 u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z5218 u27 27) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1771,(R Z7274 u46 46),Z1771,Z1771⟩,(R Z2661 u113 113),Z3635⟩,⟨⟨(R Z911 u86 86),(R (R Z5491 u27 27) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1969,(R Z7536 u47 47),Z1969,Z1969⟩,(R u53 Z2808 53),Z3875⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1180,(R (R Z6805 u64 64) u128 128),Z1180,Z1180⟩,(R Z2215 u47 47),(R u57 Z3013 57)⟩,⟨⟨(R u68 Z371 68),(R Z4901 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1497 u94 94),(R (R Z7067 u64 64) u128 128),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2444,Z3376⟩,⟨⟨(R u45 (R u15 Z603 15) 45),(R (R Z5320 u27 27) u91 91),(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨(R u4 Z1822 4),(R (R Z7319 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2698,Z3721⟩,⟨⟨(R u4 Z980 4),(R Z5542 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2008,(R (R Z7632 u64 64) u128 128),Z2008,Z2008⟩,(R u117 Z2846 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,(R Z6897 u46 46),Z1235,Z1235⟩,Z2237,Z3093⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5091 u27 27) u86 86) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u15 Z1569 15),(R Z7141 u46 46),(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2489,Z3470⟩,⟨⟨Z664,(R (R Z5420 u27 27) u91 91),Z664,Z664⟩,⟨(R u68 Z1860 68),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2726 53),Z3784⟩,⟨⟨(R u68 Z1016 68),(R Z5781 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R (R Z7704 u64 64) u128 128),Z2030,Z2030⟩,Z2898,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4357 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R (R Z6672 u64 64) u128 128),Z1101,Z1101⟩,⟨Z2066,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2066,Z2066⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4840 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1336 u94 94),(R (R Z6958 u64 64) u128 128),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2267,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5176 u86 86),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z7201 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z3585⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z5469 u27 27) u91 91) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1952,(R (R Z7483 u46 46) u47 47),Z1952,Z1952⟩,(R u53 Z2756 53),Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4579 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1163,(R (R Z6747 u64 64) u128 128),Z1163,Z1163⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4866 u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1444 u91 91),(R (R Z7030 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3325⟩,⟨⟨(R u68 Z574 68),Z5263,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1787,(R (R Z7282 u64 64) u128 128),Z1787,Z1787⟩,Z2671,Z3644⟩,⟨⟨(R Z938 u27 27),(R (R Z5500 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1973,(R (R Z7561 u46 46) u47 47),Z1973,Z1973⟩,(R u53 Z2818 53),Z3879⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4764 u78 78) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1186,(R (R Z6844 u46 46) u94 94),Z1186,Z1186⟩,Z2220,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5058 u27 27) u86 86) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1506,(R Z7078 u46 46),Z1506,Z1506⟩,(R Z2452 u79 79),Z3412⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5326 u27 27) u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1831 4),(R (R Z7352 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u114 Z2703 114),Z3729⟩,⟨⟨(R u4 Z987 4),Z5555,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2013,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2013,Z2013⟩,Z2859,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z6902,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2241,(R Z3100 u128 128)⟩,⟨⟨Z440,(R (R (R Z5097 u27 27) u86 86) u91 91),Z440,Z440⟩,⟨(R u96 Z1588 96),(R (R Z7151 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2498,Z3495⟩,⟨⟨(R u15 Z707 15),(R (R Z5426 u27 27) u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1871,(R (R Z7410 u64 64) u128 128),Z1871,Z1871⟩,(R u53 Z2732 53),Z3791⟩,⟨⟨(R u53 Z1036 53),Z5797,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2038,(R (R Z7727 u46 46) u47 47),Z2038,Z2038⟩,(R Z2907 u128 128),(R (R Z4314 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4326 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1065 117),(R (R Z6100 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2050,(R (R Z7738 u47 47) u94 94),Z2050,Z2050⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1291,(R Z6914 u47 47),Z1291,Z1291⟩,Z2247,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z466,(R Z5104 u86 86),Z466,Z466⟩,⟨(R u96 Z1640 96),(R (R Z7167 u46 46) u47 47),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2506 u128 128),Z3536⟩,⟨⟨(R u15 Z716 15),(R (R Z5445 u27 27) u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1900 117),(R (R Z7449 u46 46) u94 94),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2740 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4366 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1137,Z1137⟩,⟨Z2072,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2072,Z2072⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z301 15),(R Z4852 u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1394,(R Z6989 u47 47),Z1394,Z1394⟩,Z2278,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z546,(R Z5198 u106 106),Z546,Z546⟩,⟨(R Z1735 u50 50),(R (R Z7247 u64 64) u128 128),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2639,Z3594⟩,⟨⟨(R u65 Z849 65),(R (R Z5476 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,(R (R Z7500 u64 64) u128 128),Z1962,Z1962⟩,(R u117 (R u114 Z2780 114) 117),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4730,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R Z6775 u46 46),Z1172,Z1172⟩,⟨(R Z2157 u46 46),(R (R Z7848 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u4 Z351 4),(R Z4887 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1471 u61 61),(R Z7049 u46 46),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3352⟩,⟨⟨(R u68 Z586 68),Z5280,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1808,(R (R (R Z7291 u47 47) u64 64) u128 128),Z1808,Z1808⟩,Z2683,Z3684⟩,⟨⟨Z966,(R (R Z5505 u27 27) u91 91),Z966,Z966⟩,⟨Z1984,(R (R Z7593 u46 46) u94 94),Z1984,Z1984⟩,(R u117 Z2833 117),Z3884⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4779 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),(R (R Z6855 u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2225,Z3068⟩,⟨⟨(R u1 Z392 1),(R Z5079 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1517,(R (R Z7117 u64 64) u128 128),Z1517,Z1517⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3422⟩,⟨⟨Z653,(R Z5380 u106 106),Z653,Z653⟩,⟨(R u4 Z1838 4),(R Z7367 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2709,Z3739⟩,⟨⟨(R u68 Z1004 68),Z5586,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2023,(R (R Z7677 u64 64) u128 128),Z2023,Z2023⟩,(R Z2880 u64 64),(R Z4186 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4342 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1084,(R (R Z6348 u64 64) u128 128),Z1084,Z1084⟩,⟨Z2058,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2058,Z2058⟩,(R u57 Z2921 57)⟩,⟨⟨Z228,(R (R Z4816 u78 78) u106 106),Z228,Z228⟩,⟨Z1302,(R Z6928 u46 46),Z1302,Z1302⟩,Z2254,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z490 u106 106),(R Z5114 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z7173,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R u114 Z2602 114),Z3542⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z5454 u27 27) u91 91) u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u117 Z1913 117),(R Z7458 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2745 117),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4470,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1154,(R Z6727 u46 46),Z1154,Z1154⟩,⟨Z2078,(R Z7804 u46 46),Z2078,Z2078⟩,Z2946⟩,⟨⟨(R Z329 u79 79),(R Z4857 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1420 u32 32),(R Z7005 u46 46),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2290 u106 106),Z3257⟩,⟨⟨(R u4 Z555 4),(R (R Z5213 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u114 Z1750 114),(R Z7262 u47 47),(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2649,Z3620⟩,⟨⟨(R Z889 u50 50),(R (R Z5480 u27 27) u91 91),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1966,(R (R Z7528 u47 47) u94 94),Z1966,Z1966⟩,(R u117 (R u114 Z2785 114) 117),Z3868⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4754 u78 78) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1177,(R Z6789 u46 46),Z1177,Z1177⟩,(R Z2210 u47 47),(R u57 Z3002 57)⟩,⟨⟨(R u68 Z365 68),(R Z4897 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1487,Z7059,Z1487,Z1487⟩,Z2432,Z3359⟩,⟨⟨(R u68 Z592 68),(R (R Z5316 u27 27) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1816,(R Z7303 u46 46),Z1816,Z1816⟩,(R u114 Z2694 114),Z3710⟩,⟨⟨Z970,(R Z5532 u106 106),Z970,Z970⟩,⟨(R Z2003 u47 47),(R (R Z7622 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2843 117),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4795 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2233,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5087 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R (R Z7133 u46 46) u94 94),Z1553,Z1553⟩,Z2484,Z3465⟩,⟨⟨Z658,Z5413,Z658,Z658⟩,⟨(R u68 Z1854 68),(R Z7385 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2722 53),Z3759⟩,⟨⟨(R u68 Z1012 68),(R Z5758 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2027,(R (R Z7687 u64 64) u128 128),Z2027,Z2027⟩,Z2892,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4354 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R Z6492 u64 64) u128 128),Z1093,Z1093⟩,⟨Z2062,(R (R (R Z7763 u46 46) u47 47) u94 94),Z2062,Z2062⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z254,(R Z4824 u78 78),Z254,Z254⟩,⟨Z1328,(R Z6942 u46 46),Z1328,Z1328⟩,Z2261,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u15 Z500 15),(R (R Z5156 u86 86) u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1659,Z7193,Z1659,Z1659⟩,(R u114 (R Z2609 u113 113) 114),Z3566⟩,⟨⟨(R Z784 u32 32),(R (R Z5461 u27 27) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1945 u46 46),(R Z7475 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 (R Z2752 u113 113) 117),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4510,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,(R Z6738 u94 94),Z1158,Z1158⟩,⟨Z2082,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z2952 57)⟩,⟨⟨Z334,(R (R Z4863 u78 78) u106 106),Z334,Z334⟩,⟨Z1435,(R Z7019 u47 47),Z1435,Z1435⟩,(R Z2294 u106 106),(R Z3261 u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z5219 u27 27) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1773,(R (R Z7277 u64 64) u128 128),Z1773,Z1773⟩,(R Z2663 u113 113),Z3637⟩,⟨⟨Z917,(R (R Z5492 u27 27) u91 91),Z917,Z917⟩,⟨Z1970,(R (R Z7538 u64 64) u128 128),Z1970,Z1970⟩,(R u53 Z2809 53),Z3876⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4759 u78 78) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1181,(R (R Z6828 u64 64) u128 128),Z1181,Z1181⟩,Z2216,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z372 68),(R Z4902 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1498 u94 94),(R Z7072 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R Z2449 u79 79) u109 109),Z3378⟩,⟨⟨(R u45 Z609 45),(R (R Z5323 u27 27) u91 91),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u4 Z1825 4),(R (R Z7331 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2699,Z3722⟩,⟨⟨(R u4 Z982 4),(R Z5548 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2010,(R (R Z7642 u64 64) u128 128),Z2010,Z2010⟩,(R u117 Z2847 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1242 57),(R Z6898 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2238,Z3094⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u15 Z1573 15),(R Z7142 u47 47),(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2491,Z3471⟩,⟨⟨Z666,(R (R (R Z5421 u27 27) u91 91) u106 106),Z666,Z666⟩,⟨(R u68 Z1862 68),(R Z7395 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2728 53),Z3786⟩,⟨⟨Z1018,(R Z5785 u106 106),Z1018,Z1018⟩,⟨Z2032,(R (R Z7717 u64 64) u128 128),Z2032,Z2032⟩,Z2901,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4358 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z6688 u64 64) u128 128),Z1129,Z1129⟩,⟨Z2067,(R (R Z7781 u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4842 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1337 u94 94),(R (R Z6970 u64 64) u128 128),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2273,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z541 u79 79),(R Z5188 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z7214 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3586⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1954,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1954,Z1954⟩,(R u53 Z2757 53),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4670,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1164,Z6755,Z1164,Z1164⟩,⟨(R u121 Z2123 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z4867 u78 78) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1447,Z1447⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3331⟩,⟨⟨(R u68 Z577 68),Z5266,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1789,(R (R Z7286 u64 64) u128 128),Z1789,Z1789⟩,Z2672,Z3651⟩,⟨⟨Z940,(R (R Z5501 u27 27) u91 91),Z940,Z940⟩,⟨Z1974,(R (R (R Z7565 u47 47) u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2819 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4765 u78 78) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1189,(R (R Z6845 u47 47) u94 94),Z1189,Z1189⟩,Z2221,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z379 68),(R Z5070 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1507,(R Z7079 u47 47),Z1507,Z1507⟩,(R (R Z2453 u79 79) u109 109),Z3413⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z5336,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1833 4),(R Z7353 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u114 Z2704 114),Z3733⟩,⟨⟨(R u4 Z989 4),Z5556,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2014,(R Z7656 u46 46),Z2014,Z2014⟩,Z2865,(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z6904,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2242,(R Z3101 u128 128)⟩,⟨⟨Z459,(R (R (R Z5098 u27 27) u86 86) u91 91),Z459,Z459⟩,⟨Z1594,(R (R Z7157 u64 64) u128 128),Z1594,Z1594⟩,Z2502,Z3498⟩,⟨⟨(R u15 Z708 15),(R (R Z5427 u27 27) u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u53 Z1874 53),(R (R Z7422 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2735 53),Z3793⟩,⟨⟨(R u53 Z1038 53),Z5800,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2039,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2039,Z2039⟩,(R Z2909 u128 128),(R (R Z4315 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4328 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R (R Z6168 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2051,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2051,Z2051⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1294,(R (R Z6916 u64 64) u128 128),Z1294,Z1294⟩,Z2248,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z469,(R Z5111 u86 86),Z469,Z469⟩,⟨(R u96 Z1649 96),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3538⟩,⟨⟨(R u15 Z717 15),(R (R Z5447 u27 27) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 Z1903 117),(R (R Z7450 u47 47) u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2741 117),Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4385,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1146,(R (R Z6709 u64 64) u128 128),Z1146,Z1146⟩,⟨Z2073,(R (R Z7796 u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z2941 121)⟩,⟨⟨Z304,(R Z4854 u78 78),Z304,Z304⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z6991 u64 64) u128 128),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2285,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u4 Z548 4),Z5206,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1736 u50 50),(R (R Z7253 u46 46) u94 94),(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2644,Z3595⟩,⟨⟨(R u65 Z851 65),(R (R Z5477 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R (R Z7511 u64 64) u128 128),Z1963,Z1963⟩,(R u117 Z2781 117),Z3862⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4751 u78 78) u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1174,(R (R Z6778 u64 64) u128 128),Z1174,Z1174⟩,⟨(R Z2159 u46 46),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z2999⟩,⟨⟨(R u4 Z352 4),(R Z4894 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1472 u61 61),(R Z7050 u47 47),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R Z2398 u78 78) u109 109),Z3353⟩,⟨⟨(R u68 Z587 68),Z5283,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1813,(R (R Z7292 u64 64) u128 128),Z1813,Z1813⟩,(R Z2690 u50 50),Z3686⟩,⟨⟨(R Z967 u91 91),(R (R Z5506 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1998 u47 47),(R (R (R Z7596 u64 64) u94 94) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u117 Z2834 117),Z3885⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),(R (R Z6873 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2226,Z3072⟩,⟨⟨(R u65 Z415 65),(R Z5081 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1518,(R (R Z7127 u64 64) u128 128),Z1518,Z1518⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3424⟩,⟨⟨Z654,(R Z5381 u106 106),Z654,Z654⟩,⟨(R u68 Z1848 68),(R (R Z7369 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2710,Z3741⟩,⟨⟨(R u68 Z1006 68),Z5654,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2024,(R (R Z7681 u64 64) u128 128),Z2024,Z2024⟩,(R Z2881 u64 64),(R (R Z4194 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4344 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,(R (R Z6400 u64 64) u128 128),Z1087,Z1087⟩,⟨Z2059,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2059,Z2059⟩,(R u57 Z2922 57)⟩,⟨⟨Z248,(R Z4817 u78 78),Z248,Z248⟩,⟨Z1305,(R Z6929 u47 47),Z1305,Z1305⟩,Z2255,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5136 u86 86),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7179,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u114 Z2606 114),Z3546⟩,⟨⟨Z758,(R (R Z5455 u27 27) u91 91),Z758,Z758⟩,⟨Z1924,(R (R Z7460 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2749 117),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4478,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1155,(R (R Z6730 u64 64) u128 128),Z1155,Z1155⟩,⟨Z2079,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2079,Z2079⟩,(R u57 Z2947 57)⟩,⟨⟨Z330,(R Z4858 u78 78),Z330,Z330⟩,⟨(R u96 Z1431 96),(R Z7006 u47 47),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R Z2291 u106 106),(R Z3258 u128 128)⟩,⟨⟨(R u4 Z557 4),(R (R Z5215 u27 27) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1760 u106 106),(R (R Z7264 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2659,Z3632⟩,⟨⟨(R Z890 u50 50),(R (R Z5489 u27 27) u91 91),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1967,(R (R (R Z7530 u64 64) u94 94) u128 128),Z1967,Z1967⟩,(R u117 Z2787 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4756 u78 78) u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1178,(R Z6790 u47 47),Z1178,Z1178⟩,(R Z2212 u47 47),(R u57 Z3010 57)⟩,⟨⟨(R u68 Z366 68),(R Z4899 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u94 94),(R Z7064 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2433,Z3373⟩,⟨⟨Z599,(R (R (R Z5317 u27 27) u91 91) u106 106),Z599,Z599⟩,⟨Z1817,(R Z7304 u47 47),Z1817,Z1817⟩,(R u114 Z2695 114),Z3718⟩,⟨⟨(R u4 Z976 4),Z5539,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2005,(R (R Z7626 u64 64) u128 128),Z2005,Z2005⟩,(R u117 Z2844 117),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z175,(R Z4797 u78 78),Z175,Z175⟩,⟨(R u96 Z1228 96),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2234,Z3086⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5088 u27 27) u86 86) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1567 15),(R (R Z7134 u47 47) u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2485,Z3467⟩,⟨⟨Z660,Z5414,Z660,Z660⟩,⟨(R u68 Z1857 68),(R (R Z7387 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2724 53),Z3762⟩,⟨⟨(R u68 Z1013 68),(R Z5759 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2028,(R (R Z7693 u46 46) u94 94),Z2028,Z2028⟩,Z2895,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4355 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R (R Z6532 u64 64) u128 128),Z1098,Z1098⟩,⟨Z2064,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z2064,Z2064⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4825 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1329,(R Z6943 u47 47),Z1329,Z1329⟩,Z2264,(R Z3205 u128 128)⟩,⟨⟨(R u15 Z506 15),(R Z5162 u86 86),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u1 Z1663 1),(R Z7198 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u114 (R Z2610 u113 113) 114),Z3582⟩,⟨⟨(R u96 Z803 96),(R (R Z5462 u27 27) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1948 u46 46),(R (R Z7478 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2753,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4550,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1160,Z6739,Z1160,Z1160⟩,⟨(R u57 Z2086 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4864 u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1438 96),(R (R Z7021 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z3263⟩,⟨⟨(R u4 Z564 4),(R (R Z5220 u27 27) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1779,(R Z7279 u46 46),Z1779,Z1779⟩,(R Z2665 u113 113),Z3641⟩,⟨⟨Z924,(R (R Z5493 u27 27) u91 91),Z924,Z924⟩,⟨Z1971,(R (R Z7556 u64 64) u128 128),Z1971,Z1971⟩,(R u53 Z2810 53),Z3877⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4761 u78 78) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,(R (R Z6838 u64 64) u128 128),Z1182,Z1182⟩,Z2217,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z373 68),(R Z4903 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1499,Z7073,Z1499,Z1499⟩,(R (R Z2450 u79 79) u109 109),Z3380⟩,⟨⟨(R u45 (R u15 Z615 15) 45),(R (R Z5324 u27 27) u91 91),(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R u4 Z1827 4),(R Z7340 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2700,Z3725⟩,⟨⟨(R u4 Z984 4),(R Z5550 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2011,(R (R Z7648 u46 46) u94 94),Z2011,Z2011⟩,(R u117 Z2848 117),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1268 121),(R (R Z6900 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2239,Z3098⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5093 u27 27) u86 86) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1581 96),(R (R Z7144 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2493,Z3472⟩,⟨⟨Z669,(R (R Z5422 u27 27) u91 91),Z669,Z669⟩,⟨(R u68 Z1863 68),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2729 53),Z3787⟩,⟨⟨(R u53 Z1027 53),(R Z5786 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2033,(R (R Z7722 u64 64) u128 128),Z2033,Z2033⟩,Z2904,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4359 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1130,Z1130⟩,⟨Z2068,(R (R Z7786 u64 64) u128 128),Z2068,Z2068⟩,(R u121 Z2935 121)⟩,⟨⟨Z281,(R Z4846 u78 78),Z281,Z281⟩,⟨Z1338,Z6975,Z1338,Z1338⟩,Z2274,Z3211⟩,⟨⟨(R Z543 u91 91),(R Z5190 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1706 u113 113),(R (R Z7226 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2633,Z3589⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z7486 u47 47),Z1957,Z1957⟩,(R u53 Z2761 53),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4694,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,(R (R Z6763 u64 64) u128 128),Z1165,Z1165⟩,⟨(R u121 Z2125 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z345 4),(R Z4874 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1448,(R Z7034 u47 47),Z1448,Z1448⟩,Z2388,Z3337⟩,⟨⟨(R u68 Z580 68),(R Z5268 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1790,(R (R Z7287 u46 46) u47 47),Z1790,Z1790⟩,Z2673,Z3671⟩,⟨⟨Z950,(R (R Z5502 u27 27) u91 91),Z950,Z950⟩,⟨Z1975,(R (R Z7566 u64 64) u128 128),Z1975,Z1975⟩,(R u53 Z2820 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4766 u78 78) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1192,(R (R (R Z6847 u64 64) u94 94) u128 128),Z1192,Z1192⟩,Z2222,(R u121 Z3039 121)⟩,⟨⟨Z384,(R Z5071 u86 86),Z384,Z384⟩,⟨Z1508,(R (R Z7081 u64 64) u128 128),Z1508,Z1508⟩,Z2454,Z3417⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5338,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1834 4),(R (R Z7358 u46 46) u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u114 Z2705 114),Z3735⟩,⟨⟨(R u4 Z990 4),Z5557,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2018,(R (R Z7659 u64 64) u128 128),Z2018,Z2018⟩,Z2869,(R (R (R Z4130 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z6908,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2243,(R Z3103 u128 128)⟩,⟨⟨Z461,(R (R (R Z5099 u27 27) u86 86) u91 91),Z461,Z461⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z7159 u46 46),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R Z2503 u128 128),Z3505⟩,⟨⟨(R u15 Z710 15),(R (R Z5428 u27 27) u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z7433 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R (R u53 Z2736 53) u61 61),Z3799⟩,⟨⟨(R u53 Z1039 53),Z5807,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2042,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2042,Z2042⟩,(R Z2910 u128 128),(R (R Z4316 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23744 ok23744)
