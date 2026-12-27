import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31112 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 8043591158634331406380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107681) (lf 124805307940896) (lf 4094107681) (lf 4094107681)) (node (lf 135805324288167) (lf 140747823874074) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384601) (lf 3391851) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 9372080995515052818484) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 936852083230507068) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 1153035865627951152) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 12080021509) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 8486484171881704013902) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 6789149493632830849036) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800663) (lf 1153035867104346182) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064574753816586) (lf 1144040758115811430) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638710399003) (lf 1022425976594284558) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905947) (lf 7305793436785970806798) (lf 52232909905947) (lf 52232909905947)) (lf 3383707))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 119858310889516) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 140752723410980) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659625) (lf 846764697050382368) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 9371972910223507357750) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 1044959920871243838) (lf 13893197963) (lf 13893197963)) (node (lf 17248936113) (lf 8560145035292481929272) (lf 17248936113) (lf 17248936113))) (node (node (lf 1243022086067363844) (lf 1144014369970962486) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 134702591025301) (lf 139653278580836) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712273) (lf 1153024868095590412) (lf 1712273) (lf 1712273)) (lf 206715166064696)) (node (node (lf 120409073901723) (lf 963869286907691060) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224218816401005428890) (lf 1022425976996937748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 5903633724897170210836) (lf 69825364451415) (lf 69825364451415)) (lf 3260687))) (node (node (node (lf 1613957) (lf 3342673) (lf 1613957) (lf 1613957)) (node (lf 1035927981061849222) (lf 7527109350565335220276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 1022420481317765168) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 6789194542823244169252) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593089371192508422) (lf 100066162434102) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228259879) (lf 139650460008506) (lf 4228259879) (lf 4228259879)) (node (lf 114912724082885) (lf 124808529166416) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 140749837140024) (lf 1007735) (lf 1007735))) (node (node (lf 118209782145171) (lf 1026932874152804428) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 9372081021903331885156) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 675618015739559950) (lf 52232775720983) (lf 52232775720983)) (lf 1153060609606975724)) (node (node (lf 103364428988556) (lf 981886983952089146) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107373) (lf 1022425977131155478) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 7674701299961603538964) (lf 827491) (lf 827491)) (lf 3244315))) (node (node (node (lf 335897) (lf 3277151) (lf 335897) (lf 335897)) (node (lf 11879653541) (lf 8486430114392524308532) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 1130507972423172152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 1153030367398641702) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 11543814188) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 52232104501263) (lf 7969633027961332547596) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056403) (lf 1153049060572987452) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 15436144742) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 1022425976460066828) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 792711605917188110) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1148555360443678910)) (node (node (lf 1318945) (lf 15302115428) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 1022435873004388378) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 828744801116946454) (lf 134705812644005) (lf 134705812644005)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3473723) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 7600896322462261133356) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441185969646010416) (lf 1022413883442593828) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394310) (lf 6789149504627947126816) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 9371783759039157452854) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 103360737542204) (lf 15638077641) (lf 15638077641)) (node (lf 909415) (lf 1153049059767681072) (lf 909415) (lf 909415))) (node (node (lf 10134659219) (lf 963869285364187188) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 9372081009808703979598) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 792710506405560332) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 140751447752784) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671579275) (lf 810742501530304556) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 124804099981326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 8560181040999756775438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 139649520484396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 1022420480646676518) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241449) (lf 7674701306558673305632) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 8043699252721969889338) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 124807723843652) (lf 1679437) (lf 1679437)) (node (lf 17248919761) (lf 1153029269094957112) (lf 17248919761) (lf 17248919761))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9298140915524447191126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586579) (lf 7674737324360576057356) (lf 6107586579) (lf 6107586579)) (lf 1007675)) (node (node (lf 12684894363) (lf 1144013272002838580) (lf 12684894363) (lf 12684894363)) (node (lf 4094124077) (lf 124804502634516) (lf 4094124077) (lf 4094124077)) (node (lf 1576329145188302926) (lf 6936696429023057936404) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3227925))) (node (node (node (lf 581639) (lf 3227993) (lf 581639) (lf 581639)) (node (lf 3825541159) (lf 8043618184630142189620) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 1022431476434206768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 1153022670682914852) (lf 1941707) (lf 1941707))) (node (node (lf 7600770206283894702214) (lf 113260301967438) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228177935) (lf 9371909862027747311674) (lf 4228177935) (lf 4228177935)) (node (lf 114912724033677) (lf 124809066037336) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 7674701321951836094524) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 981897977524863054) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 1022398488668962828) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 6789122473134578204686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1139548161054703804)) (node (node (lf 105014166282395) (lf 981896879556739148) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091061) (lf 124804636852246) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 7969930269934786052116) (lf 1876195) (lf 1876195)) (lf 3244321))) (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 15637815465) (lf 119858847760436) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 1022435875017654328) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 140748629196838) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715087) (lf 981879285827190828) (lf 10805715087) (lf 10805715087)) (node (lf 3691405347) (lf 8486466156383682871372) (lf 3691405347) (lf 3691405347)) (node (lf 131405666967751) (lf 6051198665889813790732) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 891817186132803646) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 17046741118) (lf 12416393367) (lf 12416393367)) (node (lf 466997) (lf 124803965763596) (lf 466997) (lf 466997)) (node (lf 1777753) (lf 7305739393590442262542) (lf 1777753) (lf 1777753)) (lf 2105597)) (node (node (lf 1319071) (lf 981902377114878038) (lf 1319071) (lf 1319071)) (node (lf 140200551866527) (lf 1022407286104293408) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 855766398747000854) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 9297996777246626889772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 1022421580024102948) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 792721501656055840) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 125356540198966) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107537483) (lf 1044938474623098940) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 846777891189915704) (lf 1958119) (lf 1958119))) (node (node (lf 12013723795) (lf 1135006071070359604) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 138552827412566) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712335) (lf 7305739392490930634764) (lf 1712335) (lf 1712335)) (node (lf 16577781975) (lf 17180639324) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 981879287370694700) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 1022401787740766228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 137453652033690) (lf 8560226076996030562318) (lf 137453652033690) (lf 137453652033690)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 9371972904725949218860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512800755716) (lf 1022431475763118118) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1007725) (lf 8560172043696106668064) (lf 1007725) (lf 1007725))) (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 8412643141396086767674) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140421) (lf 1022431477910601798) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638077617) (lf 1153030368606601272) (lf 15638077617) (lf 15638077617))) (node (node (lf 84023517546404981246148614) (lf 1135009369605242938) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9371981935014948159574) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 8560226075896518934540) (lf 14698569923) (lf 14698569923)) (lf 2056379)) (node (node (lf 10805747853) (lf 12215107638) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 1022405086409916438) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248755873) (lf 1153018271562596372) (lf 17248755873) (lf 17248755873)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 7600977391653600460852) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 1044959919931719728) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 792724800056721446) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 119857371365381) (lf 1187857) (lf 1187857)) (node (lf 11142328850567259275278) (lf 8486529196882861523002) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1062963875027697804) (lf 17181728860) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056437) (lf 891816086486958140) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 14362402902) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 1022407284762116108) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1153009475066789902) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902398014)) (node (node (lf 105014032031895) (lf 13825720398) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341815) (lf 1022408385213284378) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 6789122477532624715798) (lf 1876069) (lf 1876069)) (lf 3359011))) (node (node (node (lf 1646727) (lf 3408231) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 1044959920468590648) (lf 7047028805) (lf 7047028805)) (node (lf 2072813) (lf 1153022671488221232) (lf 2072813) (lf 2072813))) (node (node (lf 11879456909) (lf 1135001673023848492) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 119860592590926) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656582) (lf 6789077436038792790028) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443547829) (lf 104459913625662) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877013) (lf 1144031962022789206) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974297) (lf 1022399588314824718) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384969) (lf 1153022669206519822) (lf 14564384969) (lf 14564384969)) (lf 3227907)) (node (node (lf 2617548835) (lf 1135026963469008986) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298398) (lf 846764697520144416) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 65428391796839) (lf 82469681070102) (lf 65428391796839) (lf 65428391796839)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3359043) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 9371864818334892130348) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1022435873675477028) (lf 13624713411) (lf 13624713411)) (node (lf 7047258185) (lf 7305739403486046912544) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 9371909859828724056118) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698520779) (lf 140754334220348) (lf 14698520779) (lf 14698520779)) (node (lf 16040911055) (lf 7674701319752812838968) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 837769595174993974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 138553095848026) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 828739303558807564) (lf 14027432137) (lf 14027432137)) (lf 7047159865)) (node (node (lf 102815008776339) (lf 837768497341087796) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 1022413882368851988) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718605901) (lf 140747018567694) (lf 68725718605901) (lf 68725718605901)) (lf 3326221))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (node (lf 819747502366670982) (lf 100067638165556) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 1044959919260631078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 87967239208992) (lf 909387) (lf 909387))) (node (node (lf 13758505101) (lf 94566925828103) (lf 13758505101) (lf 13758505101)) (node (lf 8707709976289488486540) (lf 119859250413626) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 1044959921408114758) (lf 51132458639373) (lf 51132458639373)) (node (lf 1071986469257216176) (lf 1153035866164822072) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 118208171548823) (lf 1144016568994218042) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 9371981937213971415130) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721043) (lf 7010429358823966933006) (lf 52232775721043) (lf 52232775721043)) (lf 1711436586065690684)) (node (node (lf 846764701211852940) (lf 1144014371514466358) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570810925) (lf 1022418280549646358) (lf 68723570810925) (lf 68723570810925)) (node (lf 17181638816) (lf 1153022669609173012) (lf 17181638816) (lf 17181638816)) (lf 3293463))) (node (node (node (lf 204805) (lf 3195229) (lf 204805) (lf 204805)) (node (lf 11342766245) (lf 9371864822732938641460) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 1022420481854636088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 1153024869840420902) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 138549069406332) (lf 5435957263) (lf 5435957263)) (node (lf 401425) (lf 113263388508236) (lf 401425) (lf 401425)) (node (lf 52232238784583) (lf 5903597691702104670220) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023651) (lf 1153040264479834172) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 15301640199) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 846753702403866636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7305658328797149446158) (lf 118211661586583) (lf 118211661586583)) (lf 1153061709118619886)) (node (node (lf 720663361889681550) (lf 1135020366399242318) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8523341879) (lf 1022421579353014298) (lf 8523341879) (lf 8523341879)) (node (lf 13134568226422340206628) (lf 6936804516513626652694) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3227941))) (node (node (node (lf 1646725) (lf 3260777) (lf 1646725) (lf 1646725)) (node (lf 11611234467) (lf 9371927873127721943092) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 882808887701962812) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 1153025970023153712) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1144008872412823596) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 139651802185806) (lf 12282388643) (lf 12282388643)) (node (lf 1071971074416623758) (lf 7010483400919983849484) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974951) (lf 8560181070686570725444) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 1035953267547095140) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 846754801915494414) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52233044189267) (lf 7674701296663068655630) (lf 52233044189267) (lf 52233044189267)) (lf 3416479)) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 4228325425) (lf 1022425977802244128) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 7010591495007622332442) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 9297969755648862617644) (lf 1351717) (lf 1351717)) (node (lf 4094042145) (lf 1044959918857977888) (lf 4094042145) (lf 4094042145)) (node (lf 128108608413863) (lf 6789140497428692369440) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646745) (lf 3457387) (lf 1646745) (lf 1646745)) (node (lf 837764100167843978) (lf 7600896327959819272246) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564270277) (lf 1022431477239513148) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 1153040263674527792) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 12080685108) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 9298140911126400680014) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 7674593209172499939340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 140750776664134) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064576834265106) (lf 1144040758250029158) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 33539064487963) (lf 1022431474152505358) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909840411) (lf 8560172033800502018062) (lf 52232909840411) (lf 52232909840411)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 125355869110316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 1022413883576811558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 846764697184600096) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 9371981917422762115126) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 1022425980218163268) (lf 14698504387) (lf 14698504387)) (node (lf 16040730801) (lf 1153025970560024632) (lf 16040730801) (lf 16040730801))) (node (node (lf 10268876947) (lf 918836587491065914) (lf 10268876947) (lf 10268876947)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 855760901188861964) (lf 1728595) (lf 1728595)) (lf 1024123)) (node (node (lf 8043618172539877081226) (lf 981883685417205812) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227823600260169882) (lf 1022431474555158548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 6789077440436839301140) (lf 69825364451407) (lf 69825364451407)) (lf 3326223))) (node (node (node (lf 122887) (lf 3424599) (lf 122887) (lf 122887)) (node (lf 1384489) (lf 7600896326860307644468) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 1022421580829409328) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 1153018272636338212) (lf 1958125) (lf 1958125))) (node (node (lf 113810124972175) (lf 102265185673274) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288653839) (lf 8043744288718243676218) (lf 3288653839) (lf 3288653839)) (node (lf 114912724082829) (lf 1044959922079203408) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1044936275599802424) (lf 974947) (lf 974947))) (node (node (lf 118209782210711) (lf 1144026464598868044) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 9372081023002843512934) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1153003977508569102) (lf 48934106488855) (lf 48934106488855)) (lf 9445872513900345131196)) (node (node (lf 103364831641740) (lf 1135009371282964538) (lf 103364831641740) (lf 103364831641740)) (node (lf 16980091067) (lf 1022431474689376278) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 855765299235373076) (lf 843875) (lf 843875)) (lf 3277083))) (node (node (node (lf 598041) (lf 3318163) (lf 598041) (lf 598041)) (node (lf 12416524453) (lf 9298086853637220974644) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1022424879901212728) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 936839988267057190) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436088337) (lf 963864887317676076) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 126457528238156) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 639588119208902668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056371) (lf 882809986743828542) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 16912523388) (lf 5973155865) (lf 5973155865)) (node (lf 3825655861) (lf 1022431474018287628) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1153018271159943182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067261)) (node (node (lf 158331889188880) (lf 15436333158) (lf 158331889188880) (lf 158331889188880)) (node (lf 8523341879) (lf 124804905271322) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 1153022669743390742) (lf 128108474179749) (lf 128108474179749)) (lf 3309863)))) (node (node (node (node (lf 286731) (lf 3506491) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969646010400) (lf 1022418281489170468) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9076870068535266394278) (lf 1153012774809681952) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 124807186972732) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 7010609525898806263864) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 981883683873701940) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782372) (lf 119861129461846) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448525) (lf 1153018271025725452) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 140751447769168) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550660251) (lf 837764099294576684) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 140752723230734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 1153030365788028942) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9298122878036193493036) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 1022421580158320678) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1049465172316979368) (lf 855771896305139744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812916909) (lf 9371864826031473524794) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140427) (lf 124807723860036) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906513073) (lf 7674737348549831868472) (lf 15906513073) (lf 15906513073))) (node (node (lf 1237015) (lf 981886982274367546) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 9371927891819419615318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698602707) (lf 7969885229540465754124) (lf 14698602707) (lf 14698602707)) (lf 2072827)) (node (node (lf 10403094669) (lf 837769596852715574) (lf 10403094669) (lf 10403094669)) (node (lf 8389107771) (lf 1044959918052671508) (lf 8389107771) (lf 8389107771)) (node (lf 1576329145188270158) (lf 6789140490831622602772) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3277145) (lf 1171591) (lf 1171591)) (node (lf 7046766631) (lf 8412553066105004310580) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 1022435874480783408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 7010609514903689986084) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 1294469) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600039) (lf 8412697184591615311930) (lf 7449600039) (lf 7449600039)) (node (lf 1062963875027697860) (lf 1044959922616074328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 679987) (lf 855787289467928636) (lf 679987) (lf 679987))) (node (node (lf 7896026205551489900678) (lf 1035941173053407310) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 1022399588180606988) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 7010483402019495477262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089087)) (node (node (lf 88521357582479) (lf 1026932875830526028) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091053) (lf 1044959918186889238) (lf 16980091053) (lf 16980091053)) (node (lf 1892579) (lf 8560226080294565445652) (lf 1892579) (lf 1892579)) (lf 3277089))) (node (node (node (lf 1187975) (lf 3424613) (lf 1187975) (lf 1187975)) (node (lf 15637881001) (lf 125356405981236) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 124806918537272) (lf 7047028807) (lf 7047028807)) (node (lf 8389500973) (lf 7231952435987167510576) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456911) (lf 1026915281966759980) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 9298185946023162839116) (lf 3959840803) (lf 3959840803)) (node (lf 114912858267791) (lf 6789068428839538032652) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 936853182272372798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 17046683655) (lf 14563877015) (lf 14563877015)) (node (lf 466985) (lf 1044959917515800588) (lf 466985) (lf 466985)) (node (lf 5973401673) (lf 7674674275065304383502) (lf 5973401673) (lf 5973401673)) (lf 3162371)) (node (node (lf 1319065) (lf 1035945572643422294) (lf 1319065) (lf 1319065)) (node (lf 140200551833759) (lf 1022408385615937568) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003056068993060733092) (lf 855766398881218582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 9371783753541599313964) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294659) (lf 1022424878559035428) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1153018272367902752) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 126456051843126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 1044959920737026108) (lf 6107553867) (lf 6107553867)) (node (lf 2089199) (lf 846777891324133432) (lf 2089199) (lf 2089199))) (node (node (lf 14161207443) (lf 1135006071204577332) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 139652339056726) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448465) (lf 7674674273965792755724) (lf 14027448465) (lf 14027448465)) (node (lf 16577781943) (lf 140753058463836) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 1135001674701570092) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 1022405086275698708) (lf 105016045559979) (lf 105016045559979)) (node (lf 137453651968154) (lf 1153035863346249742) (lf 137453651968154) (lf 137453651968154)) (lf 3244301))) (node (node (node (lf 106501) (lf 3342663) (lf 106501) (lf 106501)) (node (lf 100616656707747) (lf 9371981911925203976236) (lf 100616656707747) (lf 100616656707747)) (node (lf 125907840311491) (lf 1022435873809694758) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 891800693458386976) (lf 893003) (lf 893003))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 6936768500368374268044) (lf 9298086856935755857978) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1022435875957178438) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248690353) (lf 7969930289725995352120) (lf 17248690353) (lf 17248690353))) (node (node (lf 10256777044238889312262) (lf 1135009369000722439) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772796951) (lf 9372081014206750490710) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569875) (lf 1153035863212032012) (lf 14698569875) (lf 14698569875)) (lf 2072701)) (node (node (lf 12684894357) (lf 963870386419318838) (lf 12684894357) (lf 12684894357)) (node (lf 4094074925) (lf 1022407285433204758) (lf 4094074925) (lf 4094074925)) (node (lf 17248690337) (lf 7010591491709087449108) (lf 17248690337) (lf 17248690337)) (lf 3211543))) (node (node (node (lf 139271) (lf 3391835) (lf 139271) (lf 139271)) (node (lf 3825606697) (lf 112162266251316) (lf 3825606697) (lf 3825606697)) (node (lf 118211393151171) (lf 140752723509296) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 1153018272770555942) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 119857371365383) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 9298185936127558189114) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 127558583386206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 1153030368875036732) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322647) (lf 1022408384273760268) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 6789140487533087719438) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544365527102)) (node (node (lf 105014032031887) (lf 963883580558852174) (lf 105014032031887) (lf 105014032031887)) (node (lf 516155) (lf 1022413882771505178) (lf 516155) (lf 516155)) (node (lf 59930430971941) (lf 6789140491931134230550) (lf 59930430971941) (lf 59930430971941)) (lf 3457315))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 483371) (lf 8043744285419708792884) (lf 483371) (lf 483371)) (node (lf 5973352521) (lf 140752723574840) (lf 5973352521) (lf 5973352521)) (node (lf 1941709) (lf 846773493277622320) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 1135001673158066220) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 125358150811726) (lf 12148170915) (lf 12148170915)) (node (lf 936862535504150670) (lf 675616916227932172) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 138554908639412) (lf 1044939574134669374) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12416458905) (lf 1135026961925505114) (lf 12416458905) (lf 12416458905)) (node (lf 833265998702641304) (lf 1022405085873045518) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384921) (lf 7010609502809062080526) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 2885984291) (lf 1144034162723766362) (lf 2885984291) (lf 2885984291)) (node (lf 139650796044446) (lf 1022420480244023328) (lf 139650796044446) (lf 139650796044446)) (node (lf 65427989127239) (lf 140747555438614) (lf 65427989127239) (lf 65427989127239)) (lf 3522863)))) (node (node (node (node (lf 1138823) (lf 3457347) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 113261241024556) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 124805576359972) (lf 14161584323) (lf 14161584323)) (node (lf 7047258153) (lf 828750298540867616) (lf 7047258153) (lf 7047258153))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 8412697182392592056374) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1022424880303865918) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 7969849224932702535736) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 12214902838) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 139652607492186) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712333) (lf 8560117989505461846028) (lf 1712333) (lf 1712333)) (lf 206716105719896)) (node (node (lf 120407194820755) (lf 918833290633904180) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029098) (lf 1022418280415428628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 191321265094732) (lf 1044913185855619086) (lf 191321265094732) (lf 191321265094732)) (lf 3162383))) (node (node (node (lf 1155205) (lf 3211601) (lf 1155205) (lf 1155205)) (node (lf 1035920284480454790) (lf 7896026217641687826484) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 140752723427366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 140748226527264) (lf 909355) (lf 909355))) (node (node (lf 13758734477) (lf 1105925) (lf 13758734477) (lf 13758734477)) (node (lf 8707709974640019669132) (lf 125356808634426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 140752723689542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153052362329948336) (lf 972878680890736696) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 118209782161559) (lf 13691297868) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 9372081016405773746266) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 7674512145478718750734) (lf 48934106587159) (lf 48934106587159)) (lf 1711436586065559612)) (node (node (lf 87971266199692) (lf 918836589168787514) (lf 87971266199692) (lf 87971266199692)) (node (lf 103916399665325) (lf 846759199962005526) (lf 103916399665325) (lf 103916399665325)) (node (lf 17181573280) (lf 7010609506107596963860) (lf 17181573280) (lf 17181573280)) (lf 3326231))) (node (node (node (lf 204817) (lf 3342685) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 113261777895476) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 1130506872911527992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 855775194840023078) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 810742499852582956) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 8043708269816829296716) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 6493893502061884063756) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 103360401997884) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 15301927012) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 1022420478901846028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 747675609643401230) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099734106302)) (node (node (lf 855771900802187414) (lf 1144027565653999694) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1040447) (lf 1022424877887946778) (lf 1040447) (lf 1040447)) (node (lf 13134568224772871192612) (lf 7010591492808599076886) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3260709))) (node (node (node (lf 1253521) (lf 3309929) (lf 1253521) (lf 1253521)) (node (lf 12550774955) (lf 8486529193584326639668) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 1022424880169648188) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 882802290162434096) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 819754097153851444) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8412679181188222074958) (lf 12282388627) (lf 12282388627)) (node (lf 1071970524325265550) (lf 7674566187574735667212) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974935) (lf 1153035866970128452) (lf 974935) (lf 974935))) (node (node (lf 50031738707987) (lf 1144039658604183652) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717040758936) (lf 1022420479036063758) (lf 101717040758936) (lf 101717040758936)) (node (lf 52233044189259) (lf 855762000700489742) (lf 52233044189259) (lf 52233044189259)) (lf 3482023)) (node (node (lf 12013838499) (lf 7527082324569524437036) (lf 12013838499) (lf 12013838499)) (node (lf 4228325409) (lf 1022431475360464928) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 828747000140202010) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 9371756731943835041836) (lf 55528894275619) (lf 55528894275619)) (node (lf 3825606689) (lf 140752723378208) (lf 3825606689) (lf 3825606689)) (node (lf 131407143297191) (lf 6936714450018637217824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3539307) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 972880880249536572) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 140749300269104) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422773267) (lf 12080021511) (lf 3422773267) (lf 3422773267)) (node (lf 33538930286613) (lf 9298185947122674466894) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513254010252492816) (lf 6789194529629104635916) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798679) (lf 140750776680518) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265098) (lf 1144052852743716988) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064422427) (lf 1022435872199081998) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961290) (lf 1153029266276384782) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 126455380754476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1022418281623388198) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 1153024869437767712) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 7600977394952135344186) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 1022431477776384068) (lf 14698504331) (lf 14698504331)) (node (lf 17248919785) (lf 7674728341350577111096) (lf 17248919785) (lf 17248919785))) (node (node (lf 12147925139) (lf 927843786745823290) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 139653412798566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 855760901323079692) (lf 6107619411) (lf 6107619411)) (lf 1040507)) (node (node (lf 10805797013) (lf 1035926880945750068) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 1022435872601735188) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 6051252713483388846100) (lf 69825364418639) (lf 69825364418639)) (lf 3178773))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 1022424879364341808) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 7010591500505180471332) (lf 1941731) (lf 1941731))) (node (node (lf 113810124955787) (lf 102265185689658) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449485351) (lf 8412679170193105797178) (lf 7449485351) (lf 7449485351)) (node (lf 112713566560397) (lf 140752723771472) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 140749837156408) (lf 974931) (lf 974931))) (node (node (lf 6715326495144419672198) (lf 13825515598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 138001326563388) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317907527) (lf 1153006176531857422) (lf 65427317907527) (lf 65427317907527)) (lf 1153060609606975676)) (node (node (lf 88521357615255) (lf 1144016570537721914) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685058221) (lf 1022435872735952918) (lf 12685058221) (lf 12685058221)) (node (lf 811075) (lf 855765299369590804) (lf 811075) (lf 811075)) (lf 3178785))) (node (node (node (lf 598057) (lf 3342687) (lf 598057) (lf 598057)) (node (lf 15637749925) (lf 9371873829932193398836) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 1022425979412856888) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 972868785286086694) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 981879282806915077) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 138552156323916) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300615) (lf 8559928838321111941132) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859795) (lf 7674737351848366751806) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 16912539772) (lf 10268893333) (lf 10268893333)) (node (lf 466999) (lf 1022435872064864268) (lf 466999) (lf 466999)) (node (lf 1108004270018969750) (lf 6936804512115580141582) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17249067261)) (node (node (lf 10805829785) (lf 16912728188) (lf 10805829785) (lf 10805829785)) (node (lf 105015911309471) (lf 124804905287706) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041039229124) (lf 846759199492243478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326247)))) (node (node (node (node (lf 548875) (lf 3522875) (lf 548875) (lf 548875)) (node (lf 88253503491431971867082756) (lf 7896044227642150830124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969645944864) (lf 846766896543399972) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 8781695141208057757862) (lf 6789194540624220913696) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3424627) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 8043708257722201391158) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 138001326506044) (lf 1663051) (lf 1663051)) (node (lf 1040495) (lf 7231970454783723536440) (lf 1040495) (lf 1040495))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 12013707411) (lf 12013707411)) (node (lf 11363464596172608782356) (lf 125358687682646) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 114912858316945) (lf 7010591487311040937996) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783959) (lf 140751984623704) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698143899) (lf 11544018988) (lf 14698143899) (lf 14698143899)) (node (lf 94905178124558541550600218) (lf 140754333843470) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 7969930266636251168782) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 9298140892434703007788) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 1022424878693253158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 1153025968949411872) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 113262180548666) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1044959921273897028) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248886993) (lf 7969885253729721565240) (lf 17248886993) (lf 17248886993))) (node (node (lf 10256632912558071889926) (lf 1026922978548154426) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857884217955877012) (lf 8486529212276024311894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 7969930265536739541004) (lf 14430134467) (lf 14430134467)) (lf 2089211)) (node (node (lf 12684845205) (lf 918834390145531958) (lf 12684845205) (lf 12684845205)) (node (lf 33539064504365) (lf 140752723279892) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248755921) (lf 7010501419716539875348) (lf 17248755921) (lf 17248755921)) (lf 3293461))) (node (node (node (lf 1237127) (lf 3293529) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 9297996781644673400884) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 124806381666352) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 1153024869706203172) (lf 1958115) (lf 1958115))) (node (node (lf 927828394321764486) (lf 1294471) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142328850567661961254) (lf 9298140900131284402234) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 936861435992506508) (lf 15234482268) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13651140118577370775602) (lf 1153025970828460092) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7896026205551422750854) (lf 1135020364855738446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 1022401787203895308) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 7674566188674247294990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14093884496544902529118)) (node (node (lf 105014166282391) (lf 1135019266887614540) (lf 105014166282391) (lf 105014166282391)) (node (lf 1135011022429913260) (lf 1022405086678351898) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 140747421220884) (lf 1859779) (lf 1859779)) (lf 3293473))) (node (node (node (lf 1253511) (lf 3457381) (lf 1253511) (lf 1253511)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 101161714303032) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 828759094633889840) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940559) (lf 1035922481221517356) (lf 14026940559) (lf 14026940559)) (node (lf 3959840787) (lf 9372081008709192351820) (lf 3959840787) (lf 3959840787)) (node (lf 131405666967695) (lf 7969660049559096819724) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549861) (lf 936853182406590526) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 17046757502) (lf 10805780629) (lf 10805780629)) (node (lf 466969) (lf 140752723214348) (lf 466969) (lf 466969)) (node (lf 5973401625) (lf 828740403070435342) (lf 5973401625) (lf 5973401625)) (lf 3187075)) (node (node (lf 1319057) (lf 1135024764445753430) (lf 1319057) (lf 1319057)) (node (lf 105015844192414) (lf 1022413883174158368) (lf 105015844192414) (lf 105015844192414)) (node (lf 9003074083391570215076) (lf 891795195900248086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 125905424130211) (lf 112161729380396) (lf 125905424130211) (lf 125905424130211)) (node (lf 97322144410151951708749891) (lf 1022425978070679588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7047274597) (lf 6936804522011184791584) (lf 7047274597) (lf 7047274597))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 138550679928886) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893214411) (lf 140750105632828) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 1153024871048380472) (lf 1958095) (lf 1958095))) (node (node (lf 12013756563) (lf 1144013270325116980) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 125358956118106) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448465) (lf 7969822179145682452492) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 140753058463838) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 1144008873956327468) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559963) (lf 1022407285298987028) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 972855591146553358) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260685))) (node (node (node (lf 172037) (lf 3457357) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 9372080991117006307372) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 124805710577702) (lf 125907840344261) (lf 125907840344261)) (node (lf 892971) (lf 8560181050895361425440) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 3506559) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488486564) (lf 9371873833230728282170) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625501773) (lf 124807858061382) (lf 59929625501773) (lf 59929625501773)) (node (lf 1153052362330144976) (lf 936849883737489464) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10256777044238822162438) (lf 1135009369739460666) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 8486529214475047567450) (lf 31339772698647) (lf 31339772698647)) (node (lf 981902380672499858) (lf 8560262104693537964044) (lf 981902380672499858) (lf 981902380672499858)) (lf 68726792364093)) (node (node (lf 12684894349) (lf 981884784928833590) (lf 12684894349) (lf 12684894349)) (node (lf 8389107765) (lf 1022408384944848918) (lf 8389107765) (lf 8389107765)) (node (lf 17181638864) (lf 7674674278363839266836) (lf 17181638864) (lf 17181638864)) (lf 3227927))) (node (node (node (lf 204807) (lf 3473755) (lf 204807) (lf 204807)) (node (lf 7046832169) (lf 8043699249423435006004) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 140754334122032) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 1153022670817132582) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 119857371734106) (lf 2214731791) (lf 2214731791)) (node (lf 401453) (lf 9371972912422530613306) (lf 401453) (lf 401453)) (node (lf 1062963875027648652) (lf 17181728862) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 936852082760745020) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 14630838362) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 1022413881831981068) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1153011674090078222) (lf 119311441649815) (lf 119311441649815)) (lf 115457101795695841518534718)) (node (node (lf 105014031999119) (lf 981897979068366926) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341883) (lf 1022418280818081818) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 6936714444521079078934) (lf 57731139018789) (lf 57731139018789)) (lf 3178789))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 352267) (lf 9371909858729212428340) (lf 352267) (lf 352267)) (node (lf 7047094345) (lf 855787289937690684) (lf 7047094345) (lf 7047094345)) (node (lf 1941677) (lf 1153024870511509552) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 1144008871808172037) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 126457662455886) (lf 12148170899) (lf 12148170899)) (node (lf 8781587041621250719886) (lf 6493974566855176880140) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023543) (lf 140750239793214) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1144034161046044762) (lf 14563942553) (lf 14563942553)) (node (lf 101717040857256) (lf 1022407284896333838) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311374549144) (lf 1153024868229808142) (lf 119311374549144) (lf 119311374549144)) (lf 3293443)) (node (node (lf 3422855203) (lf 1035953269224816740) (lf 3422855203) (lf 3422855203)) (node (lf 139650796011678) (lf 1022421579755667488) (lf 139650796011678) (lf 139650796011678)) (node (lf 57731273252903) (lf 140747555454998) (lf 57731273252903) (lf 57731273252903)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 9298086849239174463532) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 124805576376356) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 828750298675085344) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511147) (lf 9371927874227233570870) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 1022431477373730878) (lf 13893198019) (lf 13893198019)) (node (lf 17248936169) (lf 855785090444673080) (lf 17248936169) (lf 17248936169))) (node (node (lf 1243006692703223812) (lf 1135007170581987382) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101716973625493) (lf 126459138850916) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 1153022669072302092) (lf 14027432081) (lf 14027432081)) (lf 206716105719864)) (node (node (lf 102815008776331) (lf 927840489888661556) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029082) (lf 846758100450377748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 191323345494106) (lf 140747018584078) (lf 191323345494106) (lf 191323345494106)) (lf 3211535))) (node (node (node (lf 1220741) (lf 3244369) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 8043600170231632674868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 1022418282294476848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 140748226543648) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 94568604295212) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 126456320278586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 1022435876628267088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153052362061512880) (lf 1153040264211398712) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 100615985488019) (lf 13691314252) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 9298194966416557129828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232775721031) (lf 1153002877996924942) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050138345532)) (node (node (lf 103364831690900) (lf 927843788423544890) (lf 103364831690900) (lf 103364831690900)) (node (lf 12685107381) (lf 1022420479572934678) (lf 12685107381) (lf 12685107381)) (node (lf 140751985574048) (lf 1153024868632461332) (lf 140751985574048) (lf 140751985574048)) (lf 3162395))) (node (node (node (lf 335889) (lf 3162463) (lf 335889) (lf 335889)) (node (lf 12416524455) (lf 8043708256622689763380) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 855785090914435128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 1153025969352065062) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 117661435084876) (lf 11879686289) (lf 11879686289)) (node (lf 61029271347279) (lf 6789041407241773760524) (lf 61029271347279) (lf 61029271347279)) (node (lf 2023603) (lf 140750105575484) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 15435874309) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 1022421578413490188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068102) (lf 747675609777618958) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153061709118619838)) (node (node (lf 855771900802187406) (lf 14362591318) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228341815) (lf 1022425977399590938) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132933) (lf 7305739397988488773654) (lf 130307766132933) (lf 130307766132933)) (lf 3309861))) (node (node (node (lf 1384593) (lf 3342697) (lf 1384593) (lf 1384593)) (node (lf 11611234443) (lf 9371972909123995729972) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 891816086956720188) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 1153029268558086192) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 837768495663366196) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8486466157483194499150) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 720652912367501324) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 140750642446404) (lf 974903) (lf 974903))) (node (node (lf 50031738707979) (lf 1144039658738401380) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716906541208) (lf 1022421578547707918) (lf 101716906541208) (lf 101716906541208)) (node (lf 52233044189211) (lf 855762000834707470) (lf 52233044189211) (lf 52233044189211)) (lf 3514795)) (node (node (lf 11476983971) (lf 7600869300864496861228) (lf 11476983971) (lf 11476983971)) (node (lf 4228259873) (lf 1022435873407041568) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 1153022670011826202) (lf 131407277777095) (lf 131407277777095)) (lf 3424567))))) (node (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806195463340117327904) (lf 1022408385884373028) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 135805189808295) (lf 1153011675298037792) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 8043618185729653817398) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 1022435875286089788) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 140749300285488) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570256915) (lf 12080701492) (lf 5570256915) (lf 5570256915)) (node (lf 31339638464533) (lf 9371972923417646891086) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010118275088) (lf 7010555458514021908492) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986798647) (lf 8560262142076933308496) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579283) (lf 1144052852877934716) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115739) (lf 124804099964942) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 7969885230639977381902) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 138550008840236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505150531) (lf 846767996055027750) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638241481) (lf 7305766425083811184672) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217707533) (lf 3473789) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 112162668904506) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 1022435875822960708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906709713) (lf 882806688208945208) (lf 15906709713) (lf 15906709713))) (node (node (lf 12147957909) (lf 12483338298) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 139654889193596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586627) (lf 1153029266142167052) (lf 6107586627) (lf 6107586627)) (lf 1007707)) (node (node (lf 10805797005) (lf 1135006072748081204) (lf 10805797005) (lf 10805797005)) (node (lf 4094124085) (lf 124804502618132) (lf 4094124085) (lf 4094124085)) (node (lf 1576312102422495310) (lf 6789122476433113088020) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3195157))) (node (node (node (lf 319495) (lf 3211609) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 7896044232040197341236) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1022425978875985968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 7231952429390097743908) (lf 2056429) (lf 2056429))) (node (node (lf 711647915559436422) (lf 112160790339660) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259855) (lf 9298122885732774887482) (lf 4228259855) (lf 4228259855)) (node (lf 130306155323589) (lf 124809066020952) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 1153049060304551992) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 13825531982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 1022395190134030348) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 6493974567954688507918) (lf 52232641372183) (lf 52232641372183)) (lf 1153060609606910140)) (node (node (lf 88521357615247) (lf 13691502668) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971885) (lf 124804636835862) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 8560145015501272629268) (lf 811043) (lf 811043)) (lf 3211553))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 117659824472116) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 1022431476971077688) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 140748629180454) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 981879282806915079) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 139651667968076) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300559) (lf 1152999579327774732) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 891817185998585918) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 17046683653) (lf 10805780631) (lf 10805780631)) (node (lf 3825655833) (lf 124803965747212) (lf 3825655833) (lf 3825655833)) (node (lf 1108003719927611542) (lf 7010591488410552565774) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105599)) (node (node (lf 10805829777) (lf 17046945918) (lf 10805829777) (lf 10805829777)) (node (lf 140200551866551) (lf 1044959918455324698) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074085041039229092) (lf 1153024868766679062) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375405)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8043618180232095678508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441184869865881632) (lf 1022420480512458788) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076843046387410583718) (lf 792721501521838112) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3539315) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 119858981978166) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 103360737558588) (lf 5302231115) (lf 5302231115)) (node (lf 909391) (lf 7305757431078695960632) (lf 909391) (lf 909391))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 11363464594523139899412) (lf 126458199326806) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14027448521) (lf 7231952416195958210572) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 140751984640088) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550627475) (lf 963864888861179948) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 1022399588717477908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 137453652033738) (lf 936826794127523854) (lf 137453652033738) (lf 137453652033738)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 9371927868729675431980) (lf 6912663591) (lf 6912663591)) (node (lf 11953940559313576148996) (lf 1022425978204897318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893027) (lf 7305793446681575456800) (lf 893027) (lf 893027))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915460010125) (lf 8043708259921224646714) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688525) (lf 140752723673156) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248886961) (lf 891813887597920312) (lf 17248886961) (lf 17248886961))) (node (node (lf 10256777027746147745798) (lf 1135009369000722437) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 9371972927815693402198) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 936825694615896076) (lf 14430134419) (lf 14430134419)) (lf 2056411)) (node (node (lf 12684845197) (lf 927841589400289334) (lf 12684845197) (lf 12684845197)) (node (lf 68723570860085) (lf 1022401787874983958) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564335777) (lf 8560027921910960783380) (lf 14564335777) (lf 14564335777)) (lf 3326229))) (node (node (node (lf 1368199) (lf 3342681) (lf 1368199) (lf 1368199)) (node (lf 3825541157) (lf 9371783757939645825076) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 124806381682736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056431) (lf 8560145024297365651492) (lf 2056431) (lf 2056431))) (node (node (lf 927828394254614662) (lf 117658348478550) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567661961230) (lf 9371927876426256826426) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8707800064226900869260) (lf 127558583386204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 1153029269363392572) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1022405085738827788) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 720654012013346830) (lf 119311441748167) (lf 119311441748167)) (lf 14093884496544902529086)) (node (node (lf 87421577519247) (lf 1144026466142371916) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 1022407285701640218) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 140747421237268) (lf 1859747) (lf 1859747)) (lf 3326241))) (node (node (node (lf 1384583) (lf 3359079) (lf 1384583) (lf 1384583)) (node (lf 368683) (lf 138550545711156) (lf 368683) (lf 368683)) (node (lf 5973286981) (lf 124806918553656) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 828759094768107568) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 1135001672419213317) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 117661569302606) (lf 12282405043) (lf 12282405043)) (node (lf 113813078204559) (lf 8559955859918876213260) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 972881979291402302) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 1135024762902249558) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 1022398488803180558) (lf 101717107974313) (lf 101717107974313)) (node (lf 1549287205854838808) (lf 8560117990604973473806) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3195139)) (node (node (lf 1335331) (lf 1144031963700510806) (lf 1335331) (lf 1335331)) (node (lf 139650796044470) (lf 1022418281220735008) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892455) (lf 936831192174034966) (lf 1892455) (lf 1892455)) (lf 3408175)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 8412634126500250615852) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1022431475628900388) (lf 13356277955) (lf 13356277955)) (node (lf 7047274569) (lf 7010591498306157215776) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 139650191573046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 140752723607612) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 7231979461982978293816) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 1144013270459334708) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 126458467762266) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 828739303424589836) (lf 14027432137) (lf 14027432137)) (lf 7986815065)) (node (node (lf 14698373275) (lf 819754098831573044) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 1022408384810631188) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020317460381850) (lf 1153040261392826382) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293453))) (node (node (node (lf 303109) (lf 3457359) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 7600878312461798129716) (lf 127005875298467) (lf 127005875298467)) (node (lf 918844288368394372) (lf 124805710594086) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 936836689732173856) (lf 909411) (lf 909411))) (node (node (lf 11611021453) (lf 3539327) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 117660227125306) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 124807858077766) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153052362330144944) (lf 936849883871707192) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 100615985504407) (lf 1144016568860000314) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 9371972930014716657754) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 140746884349964) (lf 1761367) (lf 1761367)) (lf 1711436586065690716)) (node (node (lf 12684796045) (lf 1135007172259708982) (lf 12684796045) (lf 12684796045)) (node (lf 8389107757) (lf 1022413882503069718) (lf 8389107757) (lf 8389107757)) (node (lf 14497218720) (lf 8560117993903508357140) (lf 14497218720) (lf 14497218720)) (lf 3277079))) (node (node (node (lf 598023) (lf 3490139) (lf 598023) (lf 598023)) (node (lf 7046897705) (lf 8412634130898297126964) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 846777891659677752) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 8560136018197622521894) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 126454441500774) (lf 3288473615) (lf 3288473615)) (node (lf 401449) (lf 9372080998813587701818) (lf 401449) (lf 401449)) (node (lf 1695823) (lf 140753059471464) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 1153035866433257532) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 15301910628) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 1022418279878557708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 6789149494732342476814) (lf 135804250415255) (lf 135804250415255)) (lf 140204310388927)) (node (node (lf 7010483411371519295630) (lf 1035941174596911182) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516151) (lf 846761398985261082) (lf 516151) (lf 516151)) (node (lf 13134568226422340206660) (lf 1153018271696814102) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3195173))) (node (node (node (lf 1384581) (lf 3539303) (lf 1384581) (lf 1384581)) (node (lf 3959775243) (lf 9298140896832749518900) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 1022421581634715708) (lf 7047159881) (lf 7047159881)) (node (lf 16980484325) (lf 855780692398161968) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 1144008872278605868) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 138552290541646) (lf 12550856883) (lf 12550856883)) (node (lf 1071971074416656526) (lf 6789122472035066576908) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1040503) (lf 140750239809598) (lf 1040503) (lf 1040503))) (node (node (lf 14564139161) (lf 1144034161180262490) (lf 14564139161) (lf 14564139161)) (node (lf 101717040857240) (lf 1022413881966198798) (lf 101717040857240) (lf 101717040857240)) (node (lf 1794139) (lf 7305766415188206534670) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 87650737709102135901454371) (lf 1144039660281905252) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228358177) (lf 1022424878290599968) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798918) (lf 1153018271965249562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 117659287601196) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 1044959919126413348) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 1153022670414479392) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 8486529194683838267446) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 138001460723774) (lf 14698537163) (lf 14698537163)) (node (lf 17248936145) (lf 855785090578890808) (lf 17248936145) (lf 17248936145))) (node (node (lf 10182836929063844724740) (lf 1144014369836744758) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 138553766936676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712329) (lf 7674692288364302270476) (lf 1712329) (lf 1712329)) (lf 206716105588792)) (node (node (lf 120407194820747) (lf 12080889908) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150619963546) (lf 1022424877485293588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 1153049057485979662) (lf 52232909938767) (lf 52232909938767)) (lf 3244303))) (node (node (node (lf 1351813) (lf 3260753) (lf 1351813) (lf 1351813)) (node (lf 1035927981128999046) (lf 9297978767246163886132) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026932878649892996) (lf 846773493613166640) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 1153012775078117412) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 98966650789940) (lf 1171471) (lf 1171471)) (node (lf 3288686631) (lf 138550948364346) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939107644646129676) (lf 124808529150032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153051262549885104) (lf 101161378742328) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 118208171532435) (lf 981896878013235276) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 9371981942711529554020) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65427317923927) (lf 7305586271203111387150) (lf 65427317923927) (lf 65427317923927)) (lf 1711436585126035516)) (node (node (lf 103364831690892) (lf 12483543098) (lf 103364831690892) (lf 103364831690892)) (node (lf 139100906021045) (lf 1022424877619511318) (lf 139100906021045) (lf 139100906021045)) (node (lf 140751985574048) (lf 7305766418486741418004) (lf 140751985574048) (lf 140751985574048)) (lf 3195163))) (node (node (node (lf 598033) (lf 3244383) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 8412643138097551884340) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 1022421581366280248) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9224444023323630321834) (lf 891803991993270310) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 837764097751072812) (lf 5435957261) (lf 5435957261)) (node (lf 97318323159184) (lf 119860458373196) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232238784527) (lf 7674485122781442850828) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056419) (lf 140750105591868) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 15436128358) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 1022424876948422668) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 1153012773601722382) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153061709118554302)) (node (node (lf 855771900802154638) (lf 14631026778) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216705591) (lf 1022431474957811738) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644037) (lf 7969822184643240591382) (lf 134705812644037) (lf 134705812644037)) (lf 3162407))) (node (node (node (lf 1646737) (lf 3359083) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 9371981916323250487348) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1022425979681292348) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 1153030368069730352) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 918833288956182580) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 9298122896727891165262) (lf 12550824083) (lf 12550824083)) (node (lf 44535523155985) (lf 1153011673955860492) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523800679) (lf 7969930297422576746566) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270046982567772170) (lf 1135033558995271782) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1531963) (lf 1022424877082640398) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 1153025967741452302) (lf 51133398278171) (lf 51133398278171)) (lf 3547567)) (node (node (lf 12013854883) (lf 98967589650476) (lf 12013854883) (lf 12013854883)) (node (lf 4094107697) (lf 124805307924512) (lf 4094107697) (lf 4094107697)) (node (lf 131407277777063) (lf 1153024869035114522) (lf 131407277777063) (lf 131407277777063)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p31112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20da837c5a10e993f8e7f18802a0db22a440a84089f931c8c7e48738a0d7153c37547e984161fa2834c2e50615419e8049060a0cb00f401f82f1077a0cb2831c2710752400a3f4c5c10cce0b5413783b30bb20a4c43588990fd1412e16a904aa0c30b8c1b08338a0bf194c35d505d9f1e202282dc245187140de81b8066a0b3019c81b80b0a0af1a5428886b4a0ab01cc03b82dea0a71a4c3ad50518d22182a827cec71c921754754504d9eae2042825c26f059941261e082ba90db2224436476d80861db2823c6850bed1e1e448878700cd1f3e42081e3101e1f3a822c505203f407c033502380ce408c10650438cc61704195832904060e942ec8739208321ac44c88a4a07f05a4043503d8aaa077a81dc8450f63226c3d8502982e640a23c4c78900cd40e60f18b2996521ed23d3c89d0f4d40de8168784a06b03f40974f7d82d605123c8cf7d0f2140ce29080868ffb22643fe488d91322234366484991222122818c7c50f37226c3cd501390922ca644887c896072c0c8098b28960716842d28b02a05f20ec816c89d0f2140ae0ba902981ea021a479c3a9074e23cc1108912a04f03dc0434a4b876a0eac52550258b42168c57d50238fae1e123c4c789023a221c3d54f8980ce3e24425501fa03e1e1a810c849203f224441e501d85ba021a80dc26705bd1f6644887d8a03303b404350179e46102280ac177010d404e2d18afea02314ac20f8458a01f062c799c3c11e65403617f82fd1f6d210e44c8842a01703e4043480d902e2032804c7ff10eb222443a4f978e520f7c7cb500785aa0b3a455c8ab10061d3e392874f0d8e0e22802cf57113d400e39483d11f2d17ee2e185faa0031bfc342874c9fff03ac0644ffd8caa1b942ca4ffb888a17da7fcc26706f93fde1db8ff585aa10327f9c49509953eee24280869e3b1cc478d83a11e3a0bf417f8fba9fe31f143dec89b0f793fbe7c480669e371cc432e827f05023c6a2a5c5250a953fb6301862a8f031e043f34feb8ce61ad2441c8830c813fa634987589f731d1436a858e91431c343ac45978e621ba417e82ff1f72165a3bcc77911413f9e33a8fe58a3613427d4c7270cd23ea27f1c781113e1ce27e9c18b1fa53f7e3408fde9fc309ec1e08fdf81760ae2428c8ad10a11d4e39287529fbb1a2c3a94fdb8d261d7a7ecc8a11146204a7ebc7030ea13f5639188ab115e1e043bc889f10a616243198736829b043c0a64f9b8e620bdc7cd4fd38e620bdc1f2839c9f4309a416f45658e623e822afc5650db6157a7e8c68d1f9f1c9438183e30e9d3f36250849d005d3f2e39287371f931fcc7e3c7250dfe1a143a74fc58b961a6422b87110c213eae24a8faa8e7f19a439f4fc391021d3243fc78110fe19027e0c641113e22b443f48578b96173c11d477d8efa215a7dfc6690b32168c3928737113e1e0442888ab1e913ef645188529f7712947dcc4a3005d3ede24d8497005d3d567aa88529f6b21cc4584fb38b9a173c0174fb18e4a0f6c3a94faf8e0216943a64835911220d27d6c67d0e8d1db63b6879b01813eae3408f709f5322ac3c0889f0b321cda7d3c7250e9d3e962e486ed0cee179a7d1c5c90cf63dc27d0c1a11e591fce7c888aa8eff1dfc3f9477b8e4a1dea7cfc3ff067121ce44c88729f3b09cc166437786ee19022fdc4450bf51dee13783db0ef51fc632088551112220a3bdc75511661dec3f882d505993e6e1f2839a9f3302ec15d4f9785ce0e223a6c7250e993e560bb837c9dd3136c7744f9390a23e46456889e9f1f22243f84f8d8fe222244594f8b821204a211cc04f04713e2644387889f0f0bec375811306b13e1620b845a8bff013c2ff823a865f00fc12c81f9044d0c9619286d7065d3e0e027825b04713e061a4837a9eff1e9c7bec89d0f8d061629585908307061400481829ef70bc41cd4f79828a1c540a34f7785de0d627bac03d02de021a7b5c60308fe3daa302c5cb0c0a197a7b9c1f9044a088c37883289c6b07e41124e3180a2107424a84589c5f38bc71a84651c6138be23584711c5d3dc6398827b0cbd0006006800108553dae0278f6a9edf013c12e80869edb126432f4f6b847a00b422e4f6980a211fc0434f67834a06a41964f65836206d419647d7913a1f5a7b1c259009e07e411e4f61809e096c11f4829913620a27afc517010d3d760f485b89eb71cac33b86ed0e853d6624480869e87227c3c0880311160e2431e86cc8c5f18bc31a86cd0712223444c8806833f1cbc7a1419b8336067c0174f57915a200a1c8c72505ce1c0c1c88f3d0e9d3d563bc88ae9ea71c941f0868d04e61d4c79e838c9e7317043338f389ea3050c2b04f4f85e20cb22f2c5c90bc93d3638a86ea9e971cbc24c85949e931c9434584930e9a1b142c248158efe20527a3c433005d3d16397852b1e87127c2c74f418cd60ee439c4f3f8e4a1d4c31687389e7b22bc402c8a310093cee17283889e73082c2ed4f37871a18d439c4f358e4a214442987810ef2227c45787370c5a1d32799c27b073d3cc6309871c9e5f0bdc1fa4f2d8a56165a795c7250d1a09bc3a788818c8222bc1bbc8a311010dd61bb808106e93ca633487389e4f0da438f4f2585aa1a341ed84090e9e3c8e4088f21915a22aa78fc66b076e1cf278ec5950dd20e8278dc5950a6214cc0174f19883a118278bc70f0ec1) (ReplayFast.packedGroup 6 0x1c6c435c86b1125435e33c84350bc943561af8326a1a7026406350d18ef22252867c10f219b05a40a250cb8c2a1c72864c27b0741431e1de83a0a18b099c1b950c3a1721622860c099019d42fe8458e86a17b088419350bb903210aa85ccf930e7942de01380c6a16b1dbc3ce50b382621ec43bb50b181320322857c6490e8142b6284849509e1429e3348736a12b19a42cc90431f261cda82cc0ed0199411e34d88a0a08714942cc903589221612814c6510eb13fee24985849faf043c0a24fb98a56163a7ccc6630e793e4634d87589ee7210c2a44f5181d603327a4c26f10c913ce32884f29e77105c22e4f378ed61dda792c03320b13c7e391904291e7012c8534631807e3dca317c6310c5d22b63918f3691471c94792489d8e0a3fea44dc72f1f7122661d588f28ef71a343bd48978b463d221c8c3df072122462e19094911f1c547a8488b8e5a3e42444c7291e75221e0229034910b170c823488384ce40a22c3c7250b0d21f63918f1e90f71a047cc48798e4a3f5a437c46f00010e36394838c8baf17042eb45f78b8617da107c037041d084601b8210841b00dc106442d807210b2215c039085510be01c842e815b00cc05640af806602ba054c033015102ae01980aa816300cc0584131808a04c2097c045025d04d6022813482670114099412d808a04b208fc035023d030602180c08463011c1184121806a0482218c0390861047601a811c88930124224444b8092112a223c049088d113e024844e889b012422647518e4a1d422fcc5c30bf121a645188688fa322b43e8478d915a1e323c5c8ad0f1521ae456886e8ee7221c3b94823910e208a3edc8870fb51e564438794907f221c43c47a1910e1e82417c887107d20b6443882e8ee322443b84821912220823dac8910f691ea644887a8902f22444164801902e20023fcc8170ff11fb640b87ec90cb22244414415911210520fbc88903ed218e44c88968fef22643fb485d913221aa407c80f10c9216e407885a904f203c4134859901e21f2427c80f109d210640788409067203c419481f90c621ea3f1c8630fc51f7643187dc8edf22743b7481b913a216240cc89d103d1efe44e87be8ed7226c3b547df913621723e9c89b0fbd1b3644786cc8fa3222c3664641910a190220ac81b08291e3640c841483ef1f4c0fb478b8fa207da033c78d00cd1e163c580668f071e1403347778f06019a009c77700251dce3b980128eeb1dd400947718ee2004a3b7c76f002542ae10185da90a722bc45188530b193f763928fdc87131ca41c4438b8e520e2a1c7c729071d1cde39187368e7b1c8c39e4f298e463ca23aac7250ea9162639385888b1b1c9c2c645858e4e16122c5c7270b1517662e085d88bb717042ed509380a2424a272c05109c9424602590909efb01347be4fff80963ffa828c5cb20a137062858dc0a10f19cc8434fe18d023f8283ec67320f9404602890109e671cc4799500f8e62403a7edc72d1fb53fa63968fe891431cb44504f79809a3de22ffc25b0bfd3eb612c82389f1700f47c54f8580a23e120a6c04d02991cae3958fac9f5f1a2c7d74f2d8e5e3cb20c2c72f03093dee3988f7a9c6b096471a4f6b84be3daa11dc04f047508f6027823c8483013c120445d80a21172230c05108c1116e028845a88b3014422c445f80a2117a78cc0511e311d76396875c8eb71cb43ad475f8e5a1d7a3acc72d0eb11d8639687609e2f1cb478b423f809e08fa112c03f0449164e39785928b231cbc2c843a38e620e8a2c7c72f0b1d165639785948e8b1cac3a242018b9e0802211c5cd0845032e02580ca819f012c06746118b9618420a3c04d028d05260268148829701340a540cd80960332063c04b018d032602580c8817b00ec05e4129807a04a20a2c04d0289179e2e485e68bd717242f5460f8b96183a306c5cb0c19182e2e5860a8c13172c3044223807e088a113c03f044d08a601f82288873010421c4437808210da21ec041087910ee020843a887f010421f439b8e620e6a1cec73107390e7e398839e87431cc41d04f418e463d022f4c5c90bd117b62e485ec8e931cac3a447478e561d1a3a1c72b0e851d06395874096771c8c59d4dbf807e36fa7fec72f1ff9215e027885699ff0a341448cfe8ed71dac00950a989ae1412853c0c70136429604e865ea14711742e6841f0dd5428637581190145427e32b828104fe1bac84ec52d0a5e00ba051c6570caa028c7d9509b9c4a3a542028e74a13300ac01184a6a12f070c0de80930179425634285f889cb1394849c41d08b5424604e80c8a11f199c105829296771c9c3928b3aa11b01442af508b9d8a101471e4e5d9afe0b0c72e4ee9894203140514e2982ee0dca6e0c695092a13da6dfc06f003e089a69ccd391b82136c6df4e279afa3ba47764d4b9c4e352c26d8e28a1130134027835ca10f1a5428586ba9fc71c8c7f150838b861a243839082a10b09cc455c3e11155420e11785f891571a34401c72311551e063c08802a103198c39cc7230e711fae44487eaa0ff39346de83071d2941f601d80410a36135283dc6950a2213e283ccf23081541de13990028e771c8c39d4f3b84e63cea14ec29d0cbd41d611582d3059941ce34a85110d7541c634886b6a0a70b541058e429f230f9c82945878a4a16842c348ab8e723e4445548379112)) (q (ReplayFast.packedGroup 6 0x35fc1fd8d70a50b01246c58b8b1f062e340238d5f0c0e1bac20f9231233e07840a4808308b24a0e28885bca33f15642ad86ea9f07011c6af9283069e07fc7c1919f1ae13e0e2028f831ac54a0e12d825d1ac610146b845eb808e357c0248d8b171a3cec6c292831ec63dac6aa85eb1b3e17544ac5283809a0d541a790a308f616f2940c25d04793e2e0b28f8aa4ff07e4111527d84b609a4307527b85fa09fc1cd50e18c22438430452798ca6192c31486b8a4ef19e421985eca4eb1a0415d527381d2434a78dc6ab0d46197a2cbc1a10b2e3c6a938c4990b253c6e0d08f1b0745165e3748596a4df05e4292858ca26b0f6443c8365226a22c2936c26b02e60df291dd23b112549ae331861521a9457e3d087c2877f19c41df915ea173100438f5043a086166485c46bfa1d61d3235ec6bf0c861af2934c6730a361ad244ec5c31139499e0b38146a4cb3e4c2c552638e6e4986868871aa4bf05a40a545978b2a12942cb525d8a56157292dc4570e221572837c70120dd49663bc8738a4af10942eb5255901a22dc7d352538ec61d0a928c26105bd21ae43585f6a49f3e9c31d8388a0d30da4834524d85ee0e6a925c68b1011492634988a0a32346447d35247a20210dc20b855ca48b121421f504da09a1022921c2ef0dd5490613883889fe714247f950d5916622c443688630bb21c7410190d490d321a444a523f85ea0494194523d857a0ae410b827d005d448e13d9122a4773c843a65239875e1ce2855c4252155450e33d9142a46f051c1f58148a3f747ec21b5235860e0832919c1492463044c08886eaa45f111c3d1c8330f4548b6012922b81d248a60e580c6a44f05ac2aa8146a44b03f408f44d589aa1924266522381c61f3c280522185fa09fc1d0521f88ca104c08e9207085548760b4825d06960de290dc7b10259486601980df0eed485e2ee84c708714856325865d09a121be43780aaa4270c7409452118de217b2907c8330f7513e6209842a89e713cc27c520d8d2e1d82544c3db07a60f5c544520ba40e0472904c6430ca21342903c8270f5d4816408840a8edb023c3b6520388d61e1a900c67f23ff1bbc3a451fd8042021a8dec0e7237947ee2848458822b045437551f981da13ac06551f781fa04728fac1fb044d47ce2f08226a3e3047c00480a8a3df0d341a186ea8f2f1f743cb5179a2f204728f6c5e3087547ae07f811ca3d31e8443051e78136032a8f2c7b30f4e04728f1c57d0f69478600480aaa3bf03f408e87a50f62221a8eec21123b708c43e987d48f5b1f743d651d9866a07c411847c181161f028ebd02d0f3945f608f917d025d1f0606091d70f391ed60818181025e1ed43e051d7a05a02aa8eac1810f7a1e3a8e9c09101ce03223a7cf211eae1d3a8e8c81310222014790874ea39f1b9c36c835a90131ca48e68865101222cc3a751cd8d861b248e5cfa71e7a0e228e4c261044d471e194832d238b098c11251c385c60d84185479f8f3e1ed40974fbb80823eea8e0c47301c641128dfc5e3087d293652683a9140528461d983a7142146f604880bca377125487d51b990c61c7279ac5a11e6946de2928b18a36b18b47d351b3a082175a8d8c6c7071146be081812ca35b05bc18d837ca357023c06051a98d1a09cc40151a782de0cb2619ccb3186617d466551a581760b7a8d1c7dd0f0946862928b1aa33f05a41bd519d8cd61ce28cdc6ff1f8e3ed44425199823200ba8cbc273059d4656041837a9e7711e479d51938dfe3f1c865919190c622c28c7c1f1041946361528224a31703ac16f49f9876e0eac1da89f8a31309ec1cf5187891e3d228c2c1670295460e07480cca3031a6411b8610a2ff047c8bec7a70f6545ee3fb830ca2f31e543d5517785ca0e9c1c5517581be141c81780aca2e7043c0a3517186c20b8c19d516f84f60f041cd516d8ca60e8a8b5c3ab115945a637b9150a2cf1a6438884570c114596171888ca2c70ebc44451618d1a1d4a8afc6ef0e85457606d80b0a2b70884196515987ea455e1de9138a2ab0d9438f51539f9a197a85ec6f12179454639b87f30ea1453e84f83a0a2571d743af86dd2255453638886eaa297142424a91038d32440a8a4c6f10bc944ee335913aa28f024401750b98cd242e28a2c1650289450e11085e6a28308bc166513f8e22182a89ec707045e420c804d009067144ee1dc873ca2730bc41ce4fd59faa1d427a4c68f1e9144de347887ea26b218c38f51338fa2227a898c16b029544be3fc86cca25b097411f512b8ca60e6a894c2d50811449e0b9837aa24b0eec15c5123844221ea890c2f1065143261e090c8a23f059c0a2511d8442446e33d85ec9e3b065c78e5119893243ea88bc1971e95445633f911387961d22888c3a904e20e32887c863100d407e17886ea8a07407c28148b58efa22d43a84f358dee3cd2886c6630e6d442e04d80cea21309ec7bd5107842e0ad2882c4990b1d440e22b84f0a203106c21b50ff8e161a5c3ac50fd8c26182287dc6810176134287cc66b076e1ce279acf350b0a18cc31c87370fe61d3287bc817107943d6316874ca1e73c842c286390e9943c675885431bc543be30985690e3543b640f861ca1d71fcc39c50e983f6088a873c41708b143962458608a1c707b42df50e184be08e286fc10f1ef143767de8584a1b719dc3768740a1b3) (ReplayFast.packedGroup 6 0x4d5a9c4c4d926ad4e1e2be85a6a70b03549aa5383803a005c0b88487010d4e0623e8086a64b023c99252a9a55202aa9bfc47b09d611629bec83300cd4dee24084c9086d4de67f787cb03c54dde2548436857b1f140f142b38566192c15e53758a6e15d29b9d20f08954dc6389862aa6df05d498d536d8bc618aa303c6070add4dae301823ca6d305dc99e5367890a10ea9b2c47f08b907fe11181ff044d4d8e2418574a6c305dc9afc48b0ae94d7600e80170902409a208c02b0822051c29b8446a6b7105c23c8436a3d3036426f857d018247a42d45359811a02aa9a4c15926914c5e3869316a67720f441d8817205a4cec9abc467088d4d560a99039025d4b261358086a3cb05448f292c8a6a707148b9535181164d3e06980c0a69b05dc1bd534b88fa11629a4c0fd25ed4d1e20993458a8e111a9a1c10903aa051a9a0c2651ed14cfe34d875ea67b09ac1be533b801a02aa901c04924054ce600b801d010d0c7e00a801b010d0c4618f83110dd54cde23384d90a0147c681691f0a66b12e40555333883210e2998c311044d4cbe135862a864304a418983210dd54cb634c860aa65705648f54095812a025c32f53298bc610e2993c4df018147b624291eca4ff096493f532589b60302991c07d010a02f401384368f1300d43c45321882617d4224531f83a6434a94bc675252d4c760b59172a63700ec0778086a633139c276865ea62f1a6c3b052d789e6125427892d724114c561d383d311114c4e1ea82710e9d480638183d906c2405c7d343c7878e4802988c66f20ad1e5e2a1812e898703cc2618097017902be0578797231d0a6607f8307023d02b614580ac85230a4431a8298a61f11fc3019092a027078c809856ea61b1784197530b808e11ac2fa87850fc608c2984c02d005210ec0418128a60f054c081903902594c1607f928982ba4a2408e5303821e3df2980c24503e2084297fc26b04c6179a97ec15123bd4bee03d807f0ae94be633984d2a5ef078c7bf811c9eb303e47ac52f5807211bc7f752f38a862f2a978c3fd07ee310262cd2f11882101462c52f18802100c61e52ef81323eca974c65725d14bb6026804f239d26ae4d589c507a226e24d5c3d507b226aa975c0d517054ba615d92cf05714b9e5c9815d17f9444e33f86d322254b9625980df01614b8e2e485cb12b618544b052e1860a056c08f52df82a24b2607e812ca58f4b1c656846d1985416e964905b183d4b76184918ea5b705840ac8ba4a5b3039c96bc091018d4b5601f803b05754b4e06d92d1811a02a2967c5c90b9e4722966c0e501ae2e0a965c30914d5469e1ba91a706f54b26128824b180d4b1e23a84711949408e0f89022a58b036c0718b62a3e31e9c8f852c3863a4a2a960c09101954afe95f8c51048e30e295fc2550496308a95ec7b7025d4aee5d08543171d4ae603e807b06f94ade041808506f94ad626c853d15dd4ace2be8bc6a5632b8c30a8ae0a55f055c2a0903b825e40ec2b752ad81b60234955c0a925531e440f152a78b92172c135862b01060df2945c5c90b9e4a2a3facf570fe94a96275845aa54717545fb52a182a604ba587c5c90b962c3c30a8b0ca53f1b643728560a53b122c315529b818613da94cc5c90b9e0994113529785ba1aea94ac5c90b9a10ea833c70707ae420c1179066a5270cd45d84fed807a3fb2948cc1f17560c1c638528f98e21014628528d97fe31ac2028c4ca517098c11352858baa0c2a629cc0518e610146294cc9996e33242a18bc8a287096c11d4fed8216024c7d94f898ec63fa27c1c6ed0e9106560ca8191005d3dae34d8f169aff1bc48a14057808a015c6a14b8d9f1215ba0ffc67b0bc904460b585550291015e0238d5f0092362c0888057069635c40ff85eb1b2e2e3423f8f82971b1bc40238d5f00923fb46c541ff8092362c0ff85eb1b2d07fe7c58d3d008e357c02b834b1ae204440238d5f120a0c1c6aa832f0bc23e0a02bc1110092362c0ff85551b2e3dac02b8d851f0e1bc42ef8b8d1b3d015e9428d3d0092362c0ff85551b2e14dc0238d5f00ae24146bf85d1065e3554183921d1ae1015e29b800500aa015c180811f25131ebc427856ea50b3dac0248d8b03fe15546cb8111008e357c7c583210de235c47f6c7191b3e097c7f64f87882e10ea7b5c0491b1607fc2aa8d970a6e011c6af845108fe11e47b18d9f1b0a35542ea8d7f800e015402b89598ade10bc303c823109507fe0238d5f0092362c7b58d9f0c0e365c0ff8083010a1c641bd8d7083ff181c6cb80491b16011c6af8f6b1b3e25640a4816903fd2566088802b171a1bc421d8d8512b21c642ea8d71063e35525c6c0471abe48740ff46078092362c0b58460822301246c581110bd705ac2aa846188fa15d2088c5eb1aa2059c6cb80471abe01246c58b8d1716118408886030c0e367c9188145039a35fc7c3912703ff1c646b84111808e357c0248d8b171a2e2c0ff802b0052044411e919f010a11720ffc167008e357c0248d8b171a2e2c0a48145233e07340ff8d7f047a3e1e12d825d1ac60fe46b844619b2e011c6af80491b1601345c68b8b06a20d541a7834b1f0e1bac8cf8d71083e14d494290a308c211ec24f92878d2a13da942c0471abe01246c586031f071c646cf45eb808e357c0248d8b171a2e2c0f08f83233e17ac94283510696))) (q (q (ReplayFast.packedGroup 6 0x521e2418436a90b01c421d5483878a07ac0939462a84f09e4a1354818c92197415d5477883651daa3fc03f00760acaa3ec1a30216070aa3dc6970c1551d690894750bcd51e628b843aa8ef44746bf9475890a10daa39c50922b71254268499393860ea44c94eb58de2456a68bceb50966345a7b6c6731ed9459637e9164a8e31c44828546f810201ec16f546d81e202f2a35c1ab057551a63368864a8cf085c15d5465821e4e6220cc419094d518e05d81c2a2130eec884546180fa01ec1bd545f8b22164c374945d8cba0e827a3c6f11e8d516e1b48a76a8b31944265545784ce0dea84bc1c301e2425a7a3c6790bca3d1c2f35455843600baa29c419086d51461fa839ca1cb05c4094445580a211540174ebb8aea1184872486b90d61c72756c16b028d377e75d8ddf0a8e3ab229ac04d0096077a210c4210a6926de1eb89b6a89f135426880411f6d513625b933aa8974b040dd54498316511a7a3c21b1e8d511e17b83e50745437683785250b42437445754458cea1aeaa21c27305ce08bc3ffc339059a3e3c3ff50758d221ae483a9050a20f09e48835441818613caa1fc109028d50f605d81e9037d50ee33185d8a8731bdc40988110ef23c848da8738a86f04ac0ec54358cea146c05d887b09a2085c7db5433a85a0654a18c5910b2614cc252802ea85f08dc100542d8a62128c2c7542b893202ec34084d2a8071bf4a015429807e01dc01e807506f60c928d3d1a7064d509e10b8200a84b102c2b4942383c216daa10c3f507de507e0c590ab85e243227afc51b0176485426a90ab10f5147628e8f5ea83b04940de541b8cea506613d82b48feb0e9c10592410fea41a2847c3b305aa09bc8475417875609cc84090052005420e30a9082a82b0eac39c889f1eae0f5438190030c7643aa9fdc89f0c764feaa09c47f08b146ee28491baa82314ac882527585ee0e828e4c68124ea472415c50c389221664861540f8cca199c50a489b8e8e192444d47ed8fda22a2875d0eb1f4d40ce28f9032a4830b941d69240a81b0d8c37e871ca7cf0bdc9f3514f8e62453a440c725110147f602091fc8c0f11bc303501382c2404a99dc0df267502be12280aea617092c985432182de0c8289ac6f722694bde0ac92f6a3f711ec8fd51c182c2470284fc731213d428e02890a29f2f1c0c7cb504d874e413293bc3c524ed4c4e1d49312a70b040c9c2535582064d528f4c08f23d1502e37b86bea813054c0f151cd8c6e4732318c2590c614f2e0ad93caa79312049e45027809a409a14cc15b05314c9606c9324815b0374056532781b24c9a990c47126411e5e0ab8796a5bb091496e52ad82a64ab2a03c15902391f0606987c089f311a427c540582ae489291ac24f2469448e1de9122a1971be4865478d8b8a1e320fbc5c703ed1e2e2e3878a882b171420a53ef82d64fba9b6c26526d94f6623f93d8a7a709949e945dd8912177290bc489242d13a623f84e8a3ff0f248ff51f384ca47ca998c26326614d0e0b293429c5309ac7145329890a4ca29b5c25f26d5463e122918ea5d31914974521382de484a44ec687113946063899180a31b09848c648918dfe2242443c151110d221637f888491171c3c44551e781d6479a02bc04300ad3e1e23c8f86a583039c9604f6b87d63daa92ac48325294836385920ca23b1bc488e50e788f2439a272c47b09c93eb60fc8fac9f0b11e47c24e35807e38d27cbc3df24aa3e5a440c5c311023f1a9e1c2f5278540367db900d031e0e82a01c3650e3941361e9904d262950063b18746a7ff0f2c3a353fd901a22a439d41e583ce079404353fb9eae0e2286bc62721ad49de378822110f649dc13e8279005e0bd4092832ca7f34d6c30445898b4616229fbc62d0c6a472a9fac7130c2140561339014a7e710e401380bca7e3098411153ef8aae05229f6d22104714e3621b938d08754fae23980e50eed4fa62438574a7cf432416f53e58cfa1d229b6c48526d94f8e0e790d2a7c3073c85853df8e22183a8a4c223229208929eec1f1041d429607580cb23ce42929edc04f005e08dc0a253d98c06116a9ebc6950d724f5632484f6a37f12148df53d38bc6089a8fec51b0a4247f421b53d181fe057408e53cf8cea1ae2003c03910421e1c003842aa79b03ac86953cb860e04823e6c7dd0f994f2602080f30992021c01084388bbb131c2ee843ea78f03b4065532d81e64cb27acc2691eb1027e050809f0cbd17f6254935a89d317f4274845aa78b13249ad53c385e600ba9e0c02d04494efe34a84950ce6197a9dec6690922166425d502782ce409a9ddc46d0962181e303842aa03f1cc480f53b9876a0da484090d121954ede17982f51f994ed68648f712767064c0c78fb2a76303ac47953af8b9a172c37286d90aba4eb623d845a93df27bc4ed859f13e51b063cd87b10182002409646418d861b0432053ab87ca455a7c1c6771f054ea645b8752a74f086410044cd899a134433c8f86a74b21b42ed53a381d242c29d0c6d706b10e461398390a73f1a4430451e581fa47929cec46d082613649a2539b82a247da99dd33709b24cea9ccc169068e05129cbc4f31e764d6c718869909ed4e5621b935b083213c29c9c66f0bcd2c362ea8b0ca65b132405e411788b24cb422e4115822e04529c8c4b7271f022c06980aaa71b19e42f3538b8826) (ReplayFast.packedGroup 6 0x184c6bf8b1f219651c459155bd8a6e56eeadb8a6f1162218c3fe83df0dfa0b9c1b1940d06761c7c23b81570ade21143d8839102f604baadbd5b7163156e61ef86fd05ce0e9c8aa853b0d9956deacf874b06fe0cc41f789e52aaf07a4aab55138d22544a92bc6b90996184c92b51b5912a224c3bc8f212369454e34a9152a077055c81d433f808e011419f54d58cd25352adac5c10cca56baad9d083164556c632884d2ab5f1ca4346827310c91d163778744ab5b15a42dc55ab90c654a224fc1eb093e1a542888f4509e211842da54598aea19cc28d848b09065164934552b8eaa168ca9554f38d2253ca250d1bd28da128427b55a98a2216eaad3c6650bb156961b2833aab473a6474e84b71a19505637e9414ab4319c43b49072ab3f0e9437e82e72395567622b85668eab1a2c2d18754a15f16442c986d5215d566e34585a50ea9505617383df28295666aca81770b71565e32486510d6d56562dc93e90b750a9e14d82a70cbd564e18e81c2ab23042c87246238c461c4434884510c11563e28d85ba8bcf3e2c0ec43918d1a0e4209fc187027e076a174c5c705d21f422f2c6790de2179421985e704363d1c84e93c3024a061c09f8118ab1b02d424d84d0ab0f19e47db9587005d562e3888560ab1305940a45557831a555aac3c4330995561613d82dea8ab19bc3789454ab074fdc875558184e655e28a6c5cb229955beab78740aaff1fcc886557d8e620e8437393beaaeb0074aba557b8cea1adaabcc389200a1cf2abbc1290102089aa3dc613045651eaabac06d025155ce1338f74a2671704899910c8847114c21154f38cde187ca79517ba2f62292ab8c3e32a614536295914caadf1b542c7556d845e201c3fe8338a9e753cc306556b831a52a2ab4c1690291559e139955caacb0bfc1ce55638786517aa34c48f28d1558612f823eaabf0b94a9dc6f723970f843468273239552eea5d953aaabb1a3c247887ea9a3124ca684f739ee622c2aadc68d2815556633785e4a36b46d439b5557837e52a496081dca49f3c847ab924eaaab18544485553a2ce43bc92d5551876209c433588aaa7fb0ebc9fe554f81d20322aa5c19721910bee17c82fa9e5b06340c248a1aa9622840c68f2caa9b03540f144a38cba128c25292d5005d3cb63288f2caa970fb4a8c55498ce21d8c3a0554787e63bd2aa2c68b2a49550e1b486f72a5920263368808a8bb1d8c86d5455a8ea51528a0c26f05aa45022b2c1a128ba1592aa0c65d0b2954fe37b9538aa7b00fc01e832c90131a2c2478808aa233f64a88553b8e1a1d82a1fc165287d50863a59420a1c3115c388869921c154e61ed9530a7f31a4430f93f90bc954de17682eb2a6b1dac3ea820ca9eb53d48645451832e5142a99c6950a161ae2366c7250d9950569fb9414916b0f0c7e945878b4222d42c355318d1a3e9aa97c71320a154b61d988a2aa573d547fd5529900e54a2366d1cd0d9a223440695299162493a8e6c63d2399549e04c80caa7fb4ff444455258cd60edc87553ab83164eaaa91c485252954860c38118aa3f15842af852d08b5547696081d8aa37096c16f55198e1a1d72a8bc3c30e8d1d6e1f5870f0eb5545638783eb0eb9544e30f86b8a8e719cca3954f9876e0d94a7c5511876e53e2a87c50b092a133aa86c481087d3c5e1f58f16a96303f40a894b0a09b0b54826550b85de049c1b88328aa13120c21f5475808200fc2f65455a8aa51d2a83c3e922ad54160f081b8aa070fa480751558dfa4552a80c3b7292553fe035802ea233146c88c4549888a1522a7ec49909a1524e33590f905aa09bca4988a6a9f708ac828549d87ca07a40c5949ca24742ac0c79122a9f30f5c89450898db20bdc1f29447033a42240cc8fb2a9ef1c5484f54858f5220f2891c3bd20fa146c13d80bb21f6448ca1a84d5092e5212a7ac18b07e942f66bf86af2179455e0c59156a9e74d6c2f254f188161024070825526f153be14083650dfa1c7c2b485b729db06fca75c521017951e62688f43a8f2134a317c3ab0e460f4417387090c5e3d0c39c54e99eae1b22a73c6550dd553961f28596a9c714242db544b83ba076c7c5944aa9c30f14a1e54dfa7861baa364c63d0d920e2229fc53f111939b6a538e6ca05f40bc05550c785e2431aa6ec6d50b29536e71583951c41536623a85008edb0364280876d10715086a109108a9af401487c54d5891e2192a69c6350e7153463478864a99f013c0288610a99b197415b47cd8f9a0842a65c3c128bd532624884bca98f05c423054a7a94e39da817d02f0a0153161e08f1ca9870e94a2f54c183f208eaa5fc3bd1e390f9e1f39108a97b065c93854bb8ca23ee2a5cc3e722dd52de0cb8184a8bf065ca2f54b5818240c681881e2a553023406d92a8a9670fe42028e2aa96345fc0964f7f9efe078aa57c83d104210b2a56cf8709e1523e2e1948ea9571f8c3ba54a9893e164aa53c3fb1c1d52961e982730719528e2b485b6a0eb1c4c83a54a186d24132a4fc18d0b214bfe29586eaa17b0f14378911d1afe088475a90bd25fe121415980b71ee952760a181da85f70bec017460f8e26183aa4dc58b0c7e0e32a4cc6fb0e3941a61d39068a92f10ec26a54959a2612c468754938fd60a5aa48c18d24e1523e382888ca91b17ac279548b84560d7c1ab542785e6509aa44c10b0251)) (q (ReplayFast.packedGroup 6 0x115436a949f03421bdca7791510e9a2a2a8a8d15127561152a77d151034211549d58a8ea2a30f9c4658ab922a22a9a465c6f71195454637b874c83431bdc3a583e70662041c0d086630e6e53bc5538ab9151216648a854ef88aa1bdc1ec87511162062c1de90c703d2218c85594ee8e6f1cdc22a548b86ca541a0d0c10708aa1bdc1f386ef0d9e2afc1ec836522c222c445787fd10c63ef4a0190cb0c262c8c828822b06721b2ca4581a121561dec513548b820e2afc5728331163212442c68179077a431c0f490ab27da06fc140807d01791d367d4874ca20f199c7a4500188a613c2439d00110e622c287ec1972a82431a439c86310e60f9c36b86cf2aaa522c86544558dee0f9cafe845511970eac840889f1e42588222ac8cb137d027e33a90ab0da21b4c348809f07760f9c367941b220e080c22a90fd0bb1232e37789e50dee0f9c465910d113e3c843a6c68d0e99254e1de86f70e960f9c36b8a21215609ec33a818f0326535c4a9871d28760d7c101946b0649254e33a895512a60f9c36986cf0c26185458b869120a23dc43048237083a00ba465c3bd07ce198c37b88cb119a52fc4ef8599138e58344c683b70d7f1a3435f562187aa1d4243cc3d910f1587e1ea863aac3b1a347d85615892a1a5428d86732c2946c6ace8457220646040a08fcc8c771d4c3a8863b2361586e13994d0ac331b3cb0b45bf8a3616fab0bc7671fd158562788f870995584631586bcabff1094a8754358176146ca1e9215030e50d2ab6c6d50d9e159a8bfc0fd02a245faa88c5a31fb951ee36a9104963b1b540cf4a9182f2163239bc6d5293d165e7908fd087cf57fc37886cf07ce2a4437e836507ae165c590873715760b9ca6983ab2ada1fec44a8b1d067251eca0147378de257fc1f38a9106ca541c39b8a22aa0f544487c47378de2165c590910907d227822cbc6f107ce2a441eb95ff0dfa1b5c3a581070d1a2aeca9294d714450f9e378961115760f9c590950713c10f9e1ed86f10d1a1bdc2cb8b152c222aec1f3895b12ae57fc8758fa7074a22bc3bc87370b322b84b0690f91445165e37896111576256c4ab89e10b2e2c841ed86f12bfe1b5c37b868d2a4a552c511561187ce1bc4aff96111642584e1f091a9875646a2b08c6f12c25583e3b395149fc70eac7f194a487cf1bc4aff83e7113e584455d960f1642584e3498f1713c1583e1e9866b144619a457086f72a7222bc402960f22d5584637895ff0cd6288c88483e513c10f9e3358a231e42584455d83e72a7e2c82b08cf570cd6288c3348ae107565294b07c17929c227822fcc8a510c6229c43a86f90dae1b3c2fc948b0e39554e36a9552ac1b42ac13d818f2869582e2298566ac1302ec34095caac0f50e42054a178ce619d450b560581d2031ab01c68b0b461d32af8c4932be158061f4875cabff1bc43778b1e893f127cad455fd8dde2792afdc4f12bf311f422e55f786d21022afac51b09a94b2624492c8abe70da438e55f18d16437284ac59f212957be3809538abdb1da486d55eb8ed257a63388740abcf1c7caf2c8932bc73c84a9c55e184b6577e0fe8238abbb13cc27b849d26c9408e1229022abb7036c9bc55d987fa3a8aaeac6730a361ae2ae3c5f51d6153d6338874682ff1dcc3e1817ea9af53d48b752ad8a161a547f54ffb8a4a167c7fd50ed8c26418ea1d904122193e9610186131f4940de81b92d29bf3167c82148f58ce6571a19fd4d706620dfc1f7810705ce1bf41e883650756418ca6995cf0ff6204c44a833f06760ce420584092806054c07082470c2611dcaeb8df906ea575447a8785282e55b48764df99d1636cc0db81ad1a1a4ab46fc55d59afe5752aebc0fd0f115756a0b8b20a9af0d941e881070dfa2c9ca6b90772ada201c7ab8b250ce2218c40886912806102430982d32ba71da435b54d7820e2c9c1d483a714520f1c53854d38756534a831d4d720c557462488864ab9f455444a94d3900a1de4a699002a3834704205459787d2165a7b6c72f1ed94a1e2889286aa2719bca89559b8e02566a8a6c72f2299543e339950ea113195c844542f85f250ba3acc7650eb14cc60fd9330911b185444690caaadf19cc35b486990d2432aab6c2e72ada41da3acc7590e8255bc36790288eb3190c32487590db6163a583cb070b3e2cbaae6c18d215d4ffe33f93feab97146c26884d52412125c9b39268ab93146ca3786bcab8f146c35d54598a36563c2da81eb28b157160f4958ea8eb13844e9474587921d1233bc67728e9570e30f85e8ab83023c3da55bf8ece4922adec15122f956e60c681d8ab6f1d8c33887411f131b3c7c4517d81fa45f2acfc2730711547e2af847b2a3d5676388959caae311dc5c6488d90d2569a083c6fd2ae2041c446959f0ce21d22083c8b10ffa0f7c17386fd06ca0ce419d88af100a418cadc888d067e22dc40a88630fee1bbca01915513fe11dc1258157020d1b3633895b6820f0e9c8bb840908161b34186810701c21e22addc3a7061556e6446867f2b3e56de3b48746911b22341d59414911b22bc40288b12b6e56f4adc90631622149451388630dfa0b9c3949403111a184c2e08d7f163d56e645888630ffa0f7c37e82e706ca0cecadd95b914dd10e620b8438ab7b0b9c37e83df11621ff4457880510c60d948318339045656f451383652806) (q (ReplayFast.packedGroup 6 0x27c0d086d50d9e0ba459286f90e3615a42ae8441050d0cf60d086ef164e1b5c8538f2921f216641d58a291636552c56043338df615b438d42e9834225b44b49553128a1bf454b429588fe116a143c6890bed09d62e0910683e71ca4ab3417f8932132a04fc1a107ce420c86c86f121fa3c5c4b485990922198c39185c1221a229c436817f212a2c4c4f3845103e6586c7a48ac11452066404f41f383420f9c84190d90de243f478b817f0b821c8c3318599221a452c453417f87ce07cc2ea86f10342420c86c90fd1e2e109c2cc910d1152205444f8851114a218c42188a70fd620d44b5896709221b3c34886130c1211042bb86630e46186c57c916716261bec8d091330b1604140bc817f097a0a1c560817d07060e1c13a871923810a1e8558a2904de0b5414a417fa1b21bc41f381a1210643f478b84910b32443444f88510aee184c8b38b132342162c39186fb226604144f381f3084e22a440a88a510c6210c4b589670d9e1a4430484410c36186404682750e3215b41438a9705ce0ba40bf4287811a04144b5896727562b041758383070e1dac20482d90eed09d60d089e70df625ac4b386d70d9e153438f812b066605541af8a97025a0d643d983e50ede0bac56041f3a1b2420c37883e7034243f478b8599221a227c45288631086229c41a886d060225ac4b384910d9e1a4430986090882198c391861b0c3217042ed93bd097e037c19e81f304ea2be48b38b130df6153438f8155208909d686c90830de20f9c0d090fd1e2e1664886889f10a2124418085c10c26186c39186630d22229c43685db106a4ef425f81f30b0a13f484a84dd162653544f3828708a24f3c51441f392d6259c2bb91a10a4e14a4589916715f2557413a81f3050e54d219ec3e72106198c86c86f1034243f478b8599221a229c41a8491097e4ef406f88a50ffa0c044b589670d9e1a4430986090882414411585770c36186436a85690e321c5c20a86cb23422c4c5c68157067a2a5c44789e6882b198c2cc910d114e20d424884bf277a037c43685db113e214439185c1082a16142c59133011a04140fa87750ee21f7441e820d0a0a13741439468a1fb185459250d987ce18540d08b250de23c5c1f390830cc606842e086d516361c8c87e819f15822be41d587392ace227a548c3ab15811bc686c81a113ce51ec0d086130d222c6c37886cf0c123e1c28d86730d72533c84183e70cc61c8c2e09187114e227c428845116264684265848d092a2be48a5859f152111460d089690d9e184c828825b0d22533c30483e72106198c39185c122ce114457c849324ae021c16e9104a4af1b543678573027215828c3c969210243e41d294351451452e249914b2c362b028a5d0ab220b3d2451450d987ce18540d08b24a1071bbc0d08b269eef03aca8d4f6d838e4e8a78bc1a115ce3db41f38f77154e271c78b941715153c5e34b8f169eef1bbc5724f6d83422b9c9068b1d87d2271a546c6f70e6e43e24a9ca8d020e2aba4a2c6d50a2246c2442c3ab07aa43aa19cc6f706711d361ec954486ef1bdc39b43398c2a436444241a18dee0f9c36b833906ee06844a283ab076e54e445988b1115e21b44318779221a1d343a58599138e2a9c50a93ab29ad25161f383770dee420439bd5e3113d068658e83e706ee198c37b81a10e6e251c4a2868d07b643aca9283ab14365314556473787ce0ddc33186f70d161cdc1ed90ea8e6f1b541d590fd293e26fa0d0c3e706ee198c19c81a10dee170439b85a315be123ca9c83db1e5622cc458886d2b6a218c3a6c95315711cde56c8af12a721664abf46bf9f7e27422b2c9df0b4227721bbc6ef13ca1bdc377953911660f9c19c8ae50cca068439285c10dae0ddc57b87370b46123c2d28b192b5e2c4455f83bb0ac90dde37b86ef2a7222bc458886311660f6c19c8ae50daa0ddc0cf8b1886ef21d4377868d07ce19940d086f70e4a170424885a11e5656bc1bb8b11144e2afc136955307763e6cad98a94867306841f386ef0daa441419c8b190b46168457b8b11092a14248a58b2307b618548cd844108ab1a5427843398d1a0f6c1f3866303421b5488286f70e9a43aca928fa7074a22cc4368f5f1442168c50d41a18dee0f9c19c86630d7e1bdca9c8339076e0e941f384550342232c33188b310da21d428d867307ce1bc436b86cf03d23d7c505818b27560e840df8a070ca6197405c90830996495c5128f8724fa0b7a7a9c61b049e50ea439c3ab155d1dee0f481dc86731bdca9c81a10ce6115437b83e70dde1b4c36886cf116622c445788b71f1e1ff47de881510e6184c30a8b230d224144aea822b05a6096c3bd8a952bc2041c1ec83651eda197c55f833908122c6424686cb074a16340bc93ec8ef71a341ed877b1f3a289c55f83e5221121ce45888631166068422a86f70dde1b5c36794030e361c7454a856906be21cc7a9835b039a146c2db4f538dde11541af887307ca2afc1ed868d1f1e068437b822b0ef63e7451383ff1ea605e4a70487383421bbc4b2896308aa1bdc36b86cf10e60d5c7bb8b23045604f411b877b1f6e289c28d90faa2a3210c2a550f390a243ca3a6c6f12c291cde2e08ae5281e289c8c38af683431cdc3a681a108aa1bbc9d58a948e6f1cdc3a686f707ce17043778ae5157e2c64332849107aa1d44ad788b28e9b) (ReplayFast.packedGroup 6 0x335682a91cf251e4bb44be86570b92172c1de8cd5288e4fec16f918b00fe03c405181090c564a429fdc2691f164a4694889a899ab4bb436c86e7072a4ecc1ab80732a35029e2e585cf19aa450c05353f79926325e3578c96a7cf172451a93fb1501029e66a91cf01ea4a3c976897d0db2193432a86570dce19141ab81cd014e4f9c1f982df25aa4ed29f3d1cf039a03d40d493e707e5029e1e781e10cae1b9c03b82db04d20fcc9d983a1218e06cc9488a05014e2a0266ac6d90c9a195437286e70c8a4fdc35d94c928560d6c0e685af20e6163c9d78cd4a7ef1914947865729aa0ad436c864d0caa1b9caa085b32a6a0d5c1ad81cd2a8a1bc403e955327ee0a5427b90d32a95554e0e686570dce499c087954b87420fcaaa2c5b30caa191403f847f090a4fdc2659267287e008c08780bd038154d6a3d9540a9ab172c2e794d52a8208ee12f823aa9ab1b9c36c8357079e078494786570c8a06d415b8b27014e28a2a64c6d90dce0d5ca15c64d0b9219142e586bb0d6e122412f862a96af30f4605828b16ad4fee56b94c929a94a3e4be93fb259e4a6494753fb807e4bb436c864d0caa1b9c2e486450b9e4fec8e78261044a215c1ab9535028650aa9fdc6e70da65514194897d0cae172432285cf2a964fec2fb554b98e231441ff8c92aa8b25f42e485cf27ea0f142fb928fa51e300caa0c64d0c8a1adc2d986b8a03b17242e7803f04c2407411255378b9617342aa845caa6b172c2e79143239e4bb436c86e70b921b4c96793f5231a0ca4084943f26863f040514c07980e17546165529850a0b7aa77c5cb0b9e450aa09d2ed0db21b9c16d82a910ae504c1ab50fd89024a524bec5c921fa2c824bdc5c912fa25ec32686550dce19141d593b515a943f62e590fca9d341b484054e7a7660e828e7c5cb0b9e450c8e754e183aa0fca951d2a317d1504e36c86570dce191415b94df05b60d6c1f99413027a075405154df8cae191415b82db10ad53561d68c0ea9932d041058a349ffb173c2e68ffca98b19143698740a96b0b941d7830aa91f191436981b50e912eb66108c73060e2eb266ac9ef19a951ee12f8856852b172c2e682949ffb06547fe546996262be4a18c59f163550ae9da83f2a8271b6437385cb0b9e08ec1ab8fc107e54fee15c81b118b331645f98bef07fe2fb29fbc6d90dca16c42ae53f58b92173c15193ed84c208929eacc1b0baa32a29d1c6550b9219142e684812703134421e503797ee2d7c5ed80db02b240da977c10f25dd2fd662f8c43080a2fd29a0c69908ae4fd297fc4890de14a6e32586530d6d49f6140819d288d470607a901aa033121c80c51b9a37222928d0c02d046e116a8c3c64327a945ee8bd873c9e9b0eac39e42fb85f63d328a5c6cf0daa43628a2c051009641ea899c50909e53c066c984e11e013c2e7858f0509b6367288bc445045e39827d8c68b1f611a5e34b870b299d443603680710ae9441e23e848709e1066ea16819b286121f601f934088b311f4088855500561162361c26f0cd60f6c34687250b32124443e88a7113e219479086c32a61401e1379006a20b1c0c1ec9060a1b301340288566a16b42d406050838e2a0be437550778a7a150c6fa505d811652d27cfc4b709be1f0243bc40307fa3b32438c3350461200608491448eff01449c0468f8d1e0b9c1e88709045e14344388877100a1dfc40090771f3e3e72828c0f101f24852822c1d12605408e1ea92408f034c543c0908e9fef1494a4745fb8d1217ea455c3b104e222aa7f5c599214d3f66a1785e10c153f061ab81d106b522467e38fb511213e6e3fb95289ea711ec22e470585ca55e2286c7050a193d2e04f872f0caa1294a6f4f358e5e539c2ca4f17846e4fd24a2c7290e72229c44f94e92c351dd62e086631f82420238bc3a723951bc62e585c90c551bbe33485992991165e2cb889e8c3709c41d883d51005186633285990e791846308860b083a504a2fdc3dd20ee08bc82e82cc86f309ac1bc4239813e3eb411c825d064d17de13282248b130bf413f83a28adb027c196832904c6449a2a6c28b169d143634385fa89bb149479a44bd89261622247c093005d114639792fe882b1b2c36283ab07cf0f541c3d3f72b064fec39c4383913e1ce219ec09f007e00f419543338a1a4a6a174c18b218d0a1e802959e84eb011c81141f58d263faa0d0c3ab2b9d027eb0c809e814f43e47ec8ff6813f06840538ae707ce1bbc59386630e46027c2e081f501760f1413a88a710da50ec2eb8203084a21eca15950f04da2c6ca688af884eb0f144b6896921020eacb068ac083eb068451483e703421bbc5938663013e07d456083b12102229c43685d7084a09bc0538ae70e46170436a827515f2534458d8f4b031a279a13ad50f014a524a0fac1a1013e1bbc593826f014e2b9c1f386d5222e2c6c33187230b8243e41db9493114e029443694d10bae57fc57c40a7814e22543bc833c814f0f9c0d086ef164e198c391896b12ce027c18086d504ea2c4c37d83330e361c742b5833d114e227c43688512b4e175c7a9842713ce527c58d91a109221664899858b03ea0414a018a9727562b041d5817d0ede54dc3c180a7292509d61f381a10dde2c9c3318723013e1704a01833d152e229c44f8875050e2be4247827503e655745148ac104da0eec7cd89e6850f))))) (q (q (q (ReplayFast.packedGroup 6 0xeac1d48b43222628ca15fc5cb0b9e01cc12080a707de30ac117893918be0d8453f82bf07922d0a15fc5cb00e6173c12080a707de30ac2e4822f167e505c52c40a78cae1b9c15f82c507424fd4053822f0b96172459f86e70cae0e8449c83bd219229fc51983610416302a053c6e70cae0b141d083a5057e0b4c2e585cf00e6090449c85c9184a0d841e183bd2192281453f8a7d150209bc34482cd014e1fba162c5cb0b9e01cc1208939058a309461583f5072a0724614840117d50b1603985cb130608bc4c093b2857f24e403985cb1682260c1178981057e06741fa8bf5188649cc1618b7c857f172c11780731272195c37383a307ea0afc61e836105d229fa15fc6e70cae0e841d285cb0b9208bc59f89390db21b9436982c5057e0b54519911321562d0c53f872306c22f546378f350b062ce25a0c5cb0b9e01cc120893906ca30922c1c5830ee929661178abc87bb1c1c34483dd2885293e5278cb0946328c45fc4a4f998617d46184a3197d617d46014a19895210f2509c47108ee329a4bec5cb0b9e4a024bacca30baa305249cc97d142624e412e8c3900e6172c4ba4a139272173c2e58073047a25d461c498795820cfc54b4983924208bc4c1498599ae32bc2ea8c2092f74a8c601419d833206747d949778cae1b9ca734975964a08bc54b49398b9601cc13585c9232a18aa039c0730ed224e248bc48b122d24e6a628072926f193432286b70d76314c13592fe922f09a437848f98b92173c9f6486986d24132267cb5f096e3292144cbed05122fca053c779210101ce0398b2680ff0e9c56b407380e6029c4be84cf00fd1fa61da83ab149d133e1af85c90b9621a413592a70c5646b403887e9099d21a636c864d0dca1b9c32285cb0b9a1b4c434808500de099c7f686b90d6e16b4288845b1e6a1574a348cd290d305bc32b86e7235a0df464983ab0fd224e40d583a08fd300ec32b86e71fda0e844bb80b3024a3eca03fc07f0fd20e94053835f099d1fa6039803b12fa193437385c90c8a173c3698c93076a0eac1db87e9065a463435b86b918a216cc2018c028fd3193432a86e70c8a293c48b93b5140917de07882a9203501fe053835f00fe0e94267c5c90b9623e203fc0a712fa0d7c37385c90b961b4c953832d04062c844348b2480e7029c32b85c90c8a172c2e7807300fe0dbc267822506320ae43f4936d0bed1fa63f485cf0b92029c039807f06de133c112831904060d7c4be85cb19260eac4bd886915791fa6053807300fe133c18e830112fa172c56b83d3126e4db43f4493786622eac650834729622f2a3f4c0730b9e1724053807f06de133c11283190c8a195c15c85f7a5fe1abc3f444cf814e01cc03f836f12fa19542e486450b9617dc49b91ad12ea18ac97f8485099e261451a8ad715da0ea45ad8c7b0966320a4c2c6550c8a133c4bb8c0f16b631ec64184b314320a2c64b8c4092ef0eac1db8a1292eb2dac60f8c93051e28d41d58a12926f01cc03f86e70da624dc1964943a7464a5249bc3a5014e0d7c2e485cb164e23e65908b25128642023f4c6550c8a133c6628b6d0fd232ba2fbc07300fe195c32283c5057501fe053897d0662195c322928b254e01fc15d82b704ce3fe48d68169175647945e5407f879a4f9c4fc8c9280e7029c4be807300fe195c2e486450b964ae49978b6b0bee23e416e912491f3195c47c90c68bef01f42e485cf050a089460f828f077a324a039c073014e25f449b828520360b542e485cb0b9e31445aa826b28f617dc315847f090a122c01980db184630242318489188e31146258047048a312420981610f0612cc85d486990d250ea4a1d0d121951fa62598ae680e724dc14280a70cae1b9c4ba83a1031e064c03987e920362d3c5f9828d17d91fa60c7819300e60a1405386e70da647044a195410fd23d9a039c5cf0b9a01cca7f4975926e0a1405386570dce0ef44bb81a907460d1c4a1807300d625d24a1c285128525de05383bd12fa4a9c6014937926e0f044c249758db21b9437386df0da606cc85080e91287406c9369540926f029c3738657074225f432a8645032e23e415d92d50fd24ecc6678fe7130e25dc2cc894291f323e447b93b28fd317242e5803f276601c4997454d97a62f542028bcc814f029c49b928f18b24bb44be86e70b921b4c4ba832b0a9a00ec0528ffd251a1fa45188a81140a29e405d859914b128c62e4897d251e029c49b8c590dce1b4c97689750656153405287e90076173c2e68a3112e202cc017813d13cd28c62e485cb146228cc51a86f927711fa61d28b5729261fa45a04b57a9262a022a6d28f0dce1b4c4be92ed014e24dc4ba832b18b2195c32282b7079a26145ab854d17da30245cc83fb060e2fd41f289a8930b23dc844899492eb316432a86570c8a00f40db8ffd251a0adc4ba8a35145e16647f28a1892eb4a3462986550c8a2d5c2a68c5116aa1ab42688c49096e2b9a2a6c4050a9a2fa24b8c6e50cae1b9c32285cf0b9a0adc0db80b3035e466249bc0a712fa24dc4b88c030d5e30124b8d3f7080231c43578c72926f33541e086e70db2335494782a929be0d5c1e791cf0caa1b942e5941307e60cf44c28915130224dc0a1872322c60b942c78971100e3fdc4ba4cd5a39e4a3c97686d90dce1b4c66a83cd067a0cac0d68125036e028c7bb94e106ad) (ReplayFast.packedGroup 6 0x10c3c1902d12fa304c1838299023e2f6c07d8b57091f173c2e6803b091d25f61138ca5168200d450982a918c6056c0028b7f00861e0c8168a7f0f5601342e785cd007e25f4180811f01f603fc0178bdb01262d5e5af8c77271d25f6154811b17ea31142e4832f058630b2002c227194a2d0453f87ab142601341548c6302b600d42e485cf16ae31140028c13007e4bbc5ed80ff023e0c04182832f253208a463d8c2d195a0a141578c2516be40b44be400594fe1eac5ab8c45044e32945a08a13009a0aa4631815b006a0c1c14c811f17b6001400792ef0f0600ec3eb8b5f051608325abc2a918c6046c5fa8c1305322f6c0e793cc9683034406c80df01c62dfc5af8bf7012248a253fc227194a1f6c53f80e518a63114a778c2c94ff089c6528a130552318c0ad80351fde011c6168a7f010a215a53fc035044e329450982a918c6056c7f78049194600142e585cd08ba54dc29b9289194d284e231847308ce302465342278552046c37386d3044e0cac5fa8c4518c610145ab42278552318c1138a1317ed089e1548c6316fa302c6098a7f17b603fc1548c6302b6089c08f87ab0f2a31145a08b5f051625f25a0cc450552318c0da8b40981729fc5ed80ff0552318c0ad8227023e1eac3ca811b0b92173c5fa8229188a0a144be8b5f055e2d061ff8c7a92fb023406e80a8844f29fc5ed82a918c625f40ad811b006a1b6437286e70dbe17242e585cf0b9a1b4c1838305182631ec01f8bf5044e4a646df8229065e0abc6228085195a0a146168b5f01ba011c96887930f0e480c6058ca3254a428253fc2a918c629fc5fb8b41060a06a463d4b418552046c37386d316822d7c6118c130656303c63d92e9051e27fa611ca7f17ee2d04154811b0cae172432285cf17ea308c11481a90571308e15486e702361b4c1948c0f94fe303a5a0ca7f034e2fda53fc2a918c6284e2028b4092fb095c129897c9273135c22342a9995e29fc6228c2317ee03840ac8939055200d435685ad195a329c12a8a132bae2e343c48bbf0a6e0ff407d816902920d1c64d4c29811602a2611cb430551303e0d48bf694ff29fc1544b41988a29fe3598cae92fb31143588cac9273011c611897d18590aa608d86e50dce173c2e68c2b185a0aa46228b4117ee0ff464d82c316fe012c6078a7f0076039c048802f1272031a53fcc0f168230ac61682a9188a091c0238c29006a2d7c53f9036981f0aa46228c2b185a00d40238c0f0fae314c1238b4117ee05646528c2907fa326c1618b7f0f0e20f40e990a921812f5625b80b096830aa46228c0f0fae30ac6168c530f4e40b45a08b5f034e2f6c9e88bd49683029453f8c77016129fe2e485cf050a0a2c8e28c128553303c3eb8c2b185a314c8168b4116fe0aa45af808b14fe2fdc054828511f230f46094a7f96822dfc1548b5f0116303c3eb8c2b185a314c0238c29205a00d40ac8a7f182609149bc42a984ce03c462f82a905bd317e2e785c9231a304c6158c2d181e1f5c3d38c7b06124b741428c5f01262f6c07f811f02b247045fb4c5f8caa1914265946c967303fc59c4b41981e1f5c6158c2d18a61e9c0258c5f18262d045fb815918e200ec0488fb301f62cfc63d8c978612047a59fc6550c8a0aa459f4c71985630b460787d718a6317c5a08bf7205a2d7c638828522ba31de2678ca898e303ac80d4c5f8096099c607902d0b92173c01f928b044a4634180828516be47c4968815117b64bbc5df4b41981e1f5c6158c2d18262d045af8c3d987a31ec14792dc987b2d7c60787d7185630b4629902d03522f6c65484cf26b12d060da8b41187a31ea629cca50b92173c07280d901be038c6228b7f16be2fdc0da918d168231ec6098c3d850a4b72615c25d10ad30a62318c28981f1ecc6078c2b12f9303e6078bbf0f66221c61c8caa985317242e58c5e981f30a46078c449853314c64d8c2901a2037407080d716be2fdc5bf8091039a031a614cc2d048e314c64d8c29185a011c01a85c90b9631c43c18463187931c632b815902ba2fdc65381cd26060fb4863837498bf4cbc9634c5382d230a461682c128ae3112607ccaf04ce05a46148c2d008e00d43578c0f195a0dcc9a6824b194e05743c18c530d663292629c6e70b92173c36980e301be2fdc5af918d1ec930a6614834719361b64326876107b601ca628c0e303c530f6605932f195930a619887b3185130e629b85cb0b9a15042a38ca72bf2328a615c34b066230a696f8bbe984b011c12587829847011c0228c2d06962efa607cc0b0d5e32b2605c463142611ac604d53719452fd637386d327ea0ca49674b7d96fa32b438c8bd5994e16c46574b7d8d5e32ba5abcbf7168716cc6574b418caa191459fc4cb23792ce60ac811e94ff23e414280a894b3022c2e585cd264e4d3c65284d709c24eb465140a381f62f6c07f8103173e2efc01e804d014528ce147918e924306247d9491f8c8a1b4c3a4419d81aa03845bb40a7976e04245cc407380e60f5c053407380e6247c49080a7079e195c3738a89074606744dc4a05973610145cc40a780e6029c54b49838b96173c12d823c857f0afc5f74981807a173c2e68099021600ba49cc1d50231160e2e585cf04be08f2166cbb5179617d45e042c5a1da1ae215fd29317d5029e03985cb0b9e090405383ef185608bc52c82bf18ee)) (q (ReplayFast.packedGroup 6 0x1426b84eb0b0632d40978413033b1edc4168446814f038462680e1033a252c0718c49014e04ac00284250db21b943228a5f23a6067c7f984eb13be46f44e38c4f188e159c2cc91130a8e2c4252fc12b009600ec0488fb30caa1b9437386450da6297c62181d317a604642ca8c4f0afa06dc0928749188229a41da8b1894bf4bc452f81b71731297e09586e50dce046ca9040a7809600ec0488fb30db21b9437386d3014e2edc1c28bd31e6a313c99587a50f7a31342be89df030604f40ea8a8f07a2310a52cc4671fdd28662358fee8147319c2008c82800b001492a80a2942703fc3c449fd84d63eea4ecc04d142525f62398501204215ba051c00521fa028a4a5c0e101b62d524a1c049008e30ba490c023027a031a051d423014521ce0af8c6890af090c42b905a8f3b038c975443d8c9a195427892c0832b332c9798cb88147001449080a3252a06540d893a2832b010432686550b924a547c38481274621cc27891d2814724840ca80a3000a10f436c86e50b6616c45c1879d170a44cc5c4855d256a2e02490c00521fa49542db419581460654602491f84d63dd2439c5cf0b9a012c0488872915713ac7c24873805e1b9437381cb038e04620cac00510e6193432a85c9295a0652439d0fd000913d60f489e8832b2e2c0f491d31285028e00285cb032a135c7c292950902028a1efc3df00e508a633388aa832b00142e4819504523e1c5fc4229800a43f4114448f830e2482114c0050b9217349b382290f3a32e4247843d0952069c5ee84750ed908a62e48f87196106560028195045243f427a81b1091d13d6a9190fd198611ac2208ba310e6327427a891f12960b24618494b93060cc41a591e51785247e64e82c7189113d664e86550882193405f84f518ce247c1fc8c48923f319c5d18cc30dce17242e586d317ea305c195830714c2185452f48739746195432680bf09ea172c2e788732286293c2e58af490e7330c02180bf18924b3412a891f24aa32f40ae88730f122f0c07d8949839a4e6248fd25518ce330c38c8cbc90e70544aeb48398afa151c3da4229a1fa2fea0cac19517fe065400286550882193405f84fd09ea123c32a86570dce17242e786d3034e523c0da81b10742322c5d3843d21f6471c2e485cf0452247c60d41958caa110427e846701b2010c00286451072065424781a703622e4421e958d21f621cc94a491f8612290c53183b113f921ce02085c90b9e17340388085090a120c017822517ce2f8407d8bcf02ba09443c4448f8caa172432285cd270106565e6819501b22d3c04584b7205d065632a864d017e13f427a80410c8a1b4c0d78749032a2534247818713b106561c28bb103562e4c32a864d017e13f427a80d90b9e173448f819510e616649cd94850a01247e32a864d017e13d42e485cb00e201bc027894b0c5628c2439c1af17e625249d98872887b17242e6843c907317242e68a1908ce036428088390f364c92440c6631f911e762e48f868b07333465a8547178d133e1f080728147028c66084db196d12d666484b50a7a15045e044b59966151c5e244ab82ce4d4a1c2c04d021e123a113c5b319a1028e26f84e1196100160028b9f01462f6c11381a517ed089e65580a317b6133c5bf8005173e03540d681ab18f62d7c113808b14b2475c05440a38b0625f4654891f099e2dfc655857d01461b9432a81790b2a023c0028b9f0c9a19142e58ca5099613dc99384df23d21e744ea8adb16021a143df81dd036e12d42558183079e31ec1c28880814732a45af84cf02f2028c5bf808f195615f452c8b43a2be06024c0c4db0f81133e6558b43194a133c0718c08899f133c5df8c39009600145cf898117b64d54604c91f17ed133e5a18ca5009600145cf8583195200f40848fb3195602240488b5f099e037c055879910824cdc6518b7d88fa54da5a1c58312fb16b46574583800a2e7c01e85cf0b9a247c5fb897d036e31ec2c18bbf16fa038406a8c4516fe012c048802f0802048c0928ff918c5160e0028b9f12fa00f402681091f6602445bf891f17ee03546048bdb194e05840f187c50f3646ac26b8b4319564ebc270858292fb2d0c0028b9f123e30240df8bf716be036c5be8bbf1f160c6c6318ca712fa16e25becc0917b62d0c48f8bf7194e2df49aa4c09994e247c5fb8161000a2e7c47c81ad03562dfc63d8b5f01aa089c04592aa9687247c2db49cd938e27942cc89de923f32a40028b9f0caa1b9432b86e70c8a06c40d281b303d216542698bdb18f6247c1d08b43099e2734655857d07562aa25bec5370a86160a5abc0db26a9158e36c86e5009a01442b14b4180de01c43784a7f8096451a509c1091f6525f638c86ad195923e602589808b07328c154c5cb0b9a3d4a113c285051e0a3460988f91889001600282a918c6046c129824f188a2fd46094005844e32941548c6302b600145df80fd12fa2d7c509811f0f56160c3ed80e518a6311461691cf1305284e1548c630b92173c1808307060a304c63d82af045125f60028bbf01fa089c65282a918c6056c08d864d0c8a037c2c1811f06020c1c6098bf525321ae22c1c0fd008a32941548c6302b600d42e585cd0f4a1eac3d88fef08c64b1c2338ca308ba14dc0988331066a160c6164005844e32941548c6302b600d40268a1314fe1eac5a0800516fe) (ReplayFast.packedGroup 6 0x4c00284250caa19142e5812d070206742d782a917622fb45fc8bff18021ac4a778547097228c42698ae8833b037c009819c8703067436c86e50b5e2dcc2188566833b2fec2d88cc4825b1b64372856101220374002812d033a0f7c21e839b096a0e045e3443d800a172c62586b129de12d46638c3309722ba21efc005084a195432284d287370374009805b00be00141cd8bed17f21ac4a7784130a8628c42258829108a15ba1cdc0050b6612d41c08cd0833b04b404880d301be004c326865517f62f0c5c18cbd03d23304278819c870312e456e419d80be034405390b117bd04b604880df0b9617341549365178632f46618cc10a822c3a048c09116c2004c5a7812d0b622db2096cb6916961b6437285cb0b9a2d942b0854126ca2c3c5b540a78a82040c81d40a3a53e0aa2048cb4b01222da42a392fd169102465a5812d000a104c5a5809116c603645a388f9169a040c5b484d9033902460488b4701ae2d545b486b116d62d1c22086d90c9a195437285c90b9613842b384fb15f6185457e409188821b6437286e70da623e45a68b690ace3cd45b3857d1615004e02f800501b603540538091258a2d1c35894ef16d62d4c2188b61082617d40098b4b01462d3408183810896483c950438188622d84096c54716d1028e002843116c2104c47c8b4916d2151c029d373110d004e06d8091014e4b143588b6b01aa2d1ca778b5308622d842fa805300964bbc0094053800a17242e5803f014625e2009c09101b6029c06a8b4729de2d4c96286b116d610c45b085f50096001436c86e50cae1b9c2e485cb169a004c01e816500a62d6c1d08abd07022d740ea93430aba406413089f5014717545a840538122036c05380d5168e53bc5a992c50d622dac2188b610bea00142e485cb27ea2d442ea805303aa27d2029c6d90c9a195c37385cb16ba0e8c55e8761099d004e06d8091169a029c06a8b4729de2d4c96286b116d610c45b085f50096034400286d90c9a195c37385c90b9654149fa8b510baa004c4bc8a611f662d741d18abd13ea04f43b083df153d004e04880db014e03545a394ef16a62d440f88005258a1ac45b58b4901fe10c45b085f50826014c02f80390112004c3b988330f864c8422581810b3e2da2048c0a701c603440028425025a1e7459f804b012253bc6418c310736252c0518a610879252e2e785c9231a305c00284250caa19147f68ba325ba0a1426580bc8147038c09680a7000a173c2e4918d182e028c2ea8cc30f3a012c01d80911f66034437286e7075a046221ec3f719390eb6134803b0db21b942e585cd087a4d947b481710ac10e6e071812d000a173c05385c9231a305c05185d519861e74a778c31009600ec0488fb301f6109459f805b01a21b6432b86e70faa1f6c3d5839b1786486c4a58331193a1abc98f80cb1f220e841f7439b990600ec56840a381c6173c05385c9231a04b460b879d29de30c4025803b01223ecc07d8005084a2cfc641805b0cae1b9c0518c9d07360eb43ea87db0f56252c5e18ad193b2325c5d1494b80b60cdc90d43ad83e2017406885c90da64c04107828507720eb405e93e515a5028e05380a304ce038c2e785c9231a04b460b879d29de30c40f8804b007602447d980fb00b6017406886e50dce29848c5931f087a2f0c08c82851eea083c660847d0faa32f43d887b98a8204ba051c12d01c6029c3ce8005084a2cfc051412d81aa04b405386b317150d8e0f8805d0fc61f7411883632601160e0278983202a473a0cec05b00be0672096c12d086313ac166412d8c8a029c09681af0da61d24002804b1fda1b9432a858f070a00ec0488fb301f653bc35885cf0b92463402d86d90b96159c3dc84d71296160c2188b8f17522e545cb8ba10baa17d42a38b2c8b07160c5e3443180b6017c00285c9023a1e943d5882910462b4458a8b1f0b3210c2568c005084a25d49908c0692972f2c60f8cd31756324c65c8547061245f23dcc0a7009600ec0488fb3030e3ffa096c09101a204b406542cd8b9617349d6412d814e1ac409686b319ad04b60538091025a13ac06882cd29de1b6432686570dce172c5e88baf17ba29842fa876107462f642678abc859b173c05385c9231a1ac4048804b00763ecc07d812d09ae13ac3dc86e70da61b643728f3529de0344166894b14c3075406342cd800a17242e58bb3059a17549598b349297029c26b84eb0dce1b4c36c86e51e6a193432b8761074601cc4a586b31975252e025803b01223ecc07d80a729de173c2e4918d00a6252c3598c3a9297001420985cb0bea4c8455e882b12960f84608494b800a00e42e485cb03e217543b7817d16691ee637386d30db21b9479a80a729de014c00280390cae17242e58c37183a2f945e48cb719a607c420985d50bea4c844fa8b35105607543b783a302fa2b42096c0a70122012c01d8fb30dca1b9c0958119036e173c2e4918d01f6252ca77805b00be034400280cb09ae13ac0968c37185e104c2a3819d833a04ba096c6e50dce04ac08c80fb014e016c06887b9254204b425a83352706099c637854718c91ee6053805f00ba1ee43d987b70fba1efc4168a6115ea32dc60a8c7f0afa07c40c183a9074e083257ac0050826111c99085470d62334a530c00517ca4d1c5ee4a5f8826111a4a5c0d10196160e095805b00be))) (q (q (ReplayFast.packedGroup 6 0x1d944b44289a7fe415403b80750e8a0df41548289121a23ac1b482d51ce10a261448745002a56dc48a4289a7fe415414493ff002a56dc47b4289807e414a114c2e523950056114801505aa1d0c37b9539116e20541d6891105120e9422888a3073624721d6c74305520eb4422890c875b1bdca9c88b110c61d0c114828520aa0b5403a8077081a0e941d4828911fa0df425683ad116a22fa256c03f0e4239042ea871c881b0f6c11486f72a7222cc2e086671e5619c413782d5116e20543f58743050a415401e803b081a0a5c0f081c3091a00ec02084d311b612bc25687c291b70f2447f484587920a223a1d5430453005411488e10ce21d0c42292d504f6249a422c229002a23841448671108a236c37b905506d254e4458886321961c7447686130d22574a3a1c22905121d0c46d871785ca1bdc38b4743802a08a44708769045251fc16983e10d1a0054470828911e21bdca9c88b31f1e3e74115810711f601d401d8ff906fe19c43a5803d0e861b3c36b835b06ae0fcc7e081cd037123c616994a091c323c4a3f867505a64b54144827b122252844984229802a08a44788675074a005401d803f0dee2384498827b07760adc48883db2a720b4c1b4901691c31bdc1d2801523960b941e2891084530f2c11445f98dee0da4af2871c84530f6c1e488db074a1bdca9c88af100a22241e188dc80d30ebc8424015927619a401f804114f60054034866f0bd2256c48188e10bda184c4af83b91e821bdc34690eb079e0f8c2fc891a80d329ec470801512ae0edc137868d12761c948408775114e21b4a4984ad1e72240a00aca7b127612a400a88f911c2255c1148926802b01a400b80150032515253dc03d007e29ec04f8a7f07763d3a53fc93b0cd229fc530c68d07b6298253fc3ab124d29ee49d866907b646a433a8a7b074a4b5413d83b511f929ee34683db127619a4530c6f721d524ee83e893a9463218caf949f5878a0a22401c3b1100525ee337895a92f3227c79089758dee54c24adc03f0082570a4a5c22f220924e61da90ea91f3027c832484591e20aa447547f3a02e1d4a3e1c0411cf51eb601d804109324be23cbc66f0bd10e6e1af839a8e4300ec01f80411c8e343c1458e6a8cef12cc75c45958b42410a2c1c0452165133e105906288a30f641b28408887b19bc2f644398cd2430a218c4b3271d0a26144942887bf380c1848e14875b0d941b488fa87370bbc19e43818cc619ac475432fa1a21c820edc1e903b50afe22d8566856b1c5404f82ef08a10aa637686768513027c177953c833b3e9c3f9873a816711e421c40a38f5a0a62048c013000a1b9437385c90b9e1b4c04880a3176206c40d381b5171e04645de839b16e2035c0598bb7179646345d98f650f3902ce05180d901ae2f0c3588bb68147024400980d1000a109432a85c90c8a173c36980a3036206dc5ff8749016646340ce8bfb099603642588b73073604941448aeb075a25ea144cbf3076a294a0cec0130122028c0d880b303562f345ff819d16e6023c144801300b60aa429b91e318010a2604880a30362004c5ff81ab179a02cc0ce8b73011e016c5fc8839180106762e785c9231a001421281b10d6225ec37381ab0cae06dc1d08bf30c8a1b4c3a485cb29de0e6c2188a31024a2af453d83af167902ce04880a30356004c0d886e70cae06dc1d086450da61d245f680d701ca2dcc5fd839b086204945f986570c8a02cc15a8be9051227fc51383af141502ce36c86e70b92172c961832f25320d6c15f8a311525028e048803b0026016c02f80050146069c0d78b9301fa04743d2882901662fb406b80e516e62fec0258431091e2fe460091d30826151c49c40b380262fcc5c98091000a109437385c90b9e1b4c8c6838117d20cb41ef8b728147028c0488013000a109437286e70b92173c08c839b01662dcc06c80d717f62fb4243918d0d6225ec06880910076160c0098b930b92256c8f29015057d02ce37286e70232028c048948f016603642d7879681671b9c32b81b507421b9432a8595073617242e78b6f016646345bb85af259902ce1cd8b87036a2deca47803b0dce173c2e686d31eca02ca051c0910076195437286570dce17242e785cd0da6028c8c68381087a046426781b5291e3d942ca83a1033a2dbc5c38b7b01672dd41848907148a29a4537802f0762166405980b514290676373809101460e0421e84cf036a1b4c2e785c9231a3d94a47800501b21e5c358819d19962e9460c8c870f3b175496547978dca19542ca8005084a19142658cbf0ec307a44e6419d8b9e02442e4918d000a4a7c15486b1033a2e5495d8b0d1755067600284250b92067465c8c7f182a25d4965419d81fa0672267c01300b62ff45c98b7301fa036408e8bfb0f4a4a7c15487b10f2e2fe221ec5cf0b92463400284250da6004c37381a7035e2e4c5f48b7317e60cb41efc30901b229ac5fd86b112f50e06048803b01a21b94373804b0736046424790d28147004c0518bed17fa2e4c06b80e501fa2dcc5fd843117f206762a183808147024437286e7034e04641cd819d07be2e142a180a287bf14dc06c80d71892312c1548543188d028e5bb8b8101464b320cec05f033a035c5b780fd07022e121cdc03b0b9e173453f438180be4a220cecc4b173204b607e92888123024406e80d301be) (ReplayFast.packedGroup 6 0x3f49504bcd8ae62b4a5e5d23124cd0f9e17283a707cd2f260758086978b013c12f80868a27149450f450f8a26143c043438194e228a41c08ac09787371c1838ea0978329241718a86977f1244ada4bbd8dee57ca5dbce4b1d160c1c6dd4bb387560f5439d889f0d1a09cc3a74baf8e1e3fa21c6c27307c20e3242ec769077d066617f81990739176642e88630bb21c745d5c20306be0c9a5d4c35f06552e9630f9558974709e49d34ba184ce098c1594b9f806603747f74b9987b241e443c4b978742488437382ff16a51eb61d787ac972b040c0c04b9385de0c9a5c8c03502b203843bb47b982061ee25c7c261064d0e2e365838a928b0f4c4a24b8b9b824b64a394ad189223fac2cc9264928b0eac4a2425984b25302296c52d15a12e26093832a812b025405e4625846a1894a974b5b83123ba227dd1672682097c11b84570e261a64a678b5b0aba56740a0816b14be2d9427d4b87877642ac13d82f11d6a19ec110946a970b18047b14b838e4e57425bfc0bb290243ea5bdc4c9016a2d421b9c26306e52dde29090e2833b0eac1ea819c92570ef44954b6b8cc62dac7cc4b7587d23f6a5b9c52105ba1af25b8c3d91f8d264e1f1899296df19c48ff4b6d813e55225b5d041006e00e42ed448fa5ba0c243ed87ab129d005600a848e93b300544ec4b65802a40624b8c01512e12d7e00a8ffc96bb00547a541e5802a07923bfc0150efd0bee00a82fa833700540cd4b5b802a46c25aac01528692d4e00a91528bcb00542f24b51802a561a5a7c01529ed2d3600a94be96970054a724b49802a3d1a5a3c015212d147600a851c967f0054a194b3d802a40ca596c015204d2c3600a900c960300549db4afd802a49da57dc01527b52bd600a93c295d7005480a4ae9802a3c72569c0151eb12b4600a923c953f00548a74a93802a427253fc015213d29ee00a902a910700544414a5f802a3f3252cc0151f6d285e00a8f6e93eb00547b4402f802a00ba043c015010d264e117899292ef34841458e4c925700544bb892a93d3005437182ff05fa09ec8a949938a1a3ed4acd498b802a121c805497d810a1324991821f087d25ee0ab854309b625f245fc049117d002e126800a80ef0b9403b496981b65022382c3af0e091dd6391877484eb00dc13a49638dfa56924afc7272c351846328861092b7173c8414333892a0cca4abc09f1ecd253e0a892248bf703b42fd494188ca297a211c52d084524ee3378a169263027ca85492d813e4482495c09f203d249e04f923e864f027c193432d813e0cb2194c09f06511bce04f86f2838f071c9394925813e47ca368c6d10da61b5436783209247027c935491d813e435248dc6732b95246633790bc922b027c78f4911813e3d92486c2e52b75128e32484a292071c9ca6848ff8cde4fe247ed4b3294d23ee28f91fc91f3105c8fd48f78ece5712478c015091609a481548ed88364d9a475c8dd11c3180c85148dd813e4c3246dc34b2199230e00a82a5231a024cac3946c917f038c52c48b982a203f42a3800d257921164c983ab076e262a3e1ce2507f63a523d6c779100a0b9491c86350711165e2cb90a687cf1c041f347a181fa054490f479782c2057c38f47819bda136c6f7474380a2012c71b8d4f09b638ca390c509215a13cc96c92088a174ab484382690a1619cc34a849528e6132c0788425000a3eac16f432b813e0caa363c62520e1001e2378006888f005496440ad8a8e4d52005c28b015a002c107400d8f4220b4060800d088d1a9e2098465085d19de375831123e6178499786911e2d17ee27580c88bdb05c49b144d3a42a482426a82b70bc64f3a257c5a513d112b614780ae8937036c9ac445188da11d477c440d858e0b0c72d42c59ac2356c1608d7a857319d415c82b30ca6080c16243818f022c8219ec33d1c5a0fe470f433d880a576217ac1d128c90bb604f82f506590a260e29272841b055c0974041901620343be88a90b1618cc39e403f9a9238241618e0c807b005428e90fa8077450c1ad4031802a013481f4017804e126c7a1958c802b00c42068017002a27d446e4031802e27d401d8015117200c201dc289002e00fc020866124220e02018c28907a60eac1398015002e0c0401e803b006200fc39c8fe3114a227c45484ad10c63d5c40a82d905ae0e2417086c705d60bb419e835f08161c7438f847702c23fbc3c287830f561f74816811f041a4b4c674401584de0a241db866b002a10343918451095e0f4c1eb88c3125a24647b585c121022494453889f2aba534449187ad125512be22882d505120edc2068017095e24b4a74835f067a0bbc1b28918895f09bc16a8289076e19ac39c84ad802e227c4548f57102a0e2420482e106be0cf2228c03f0082005c3379210881b23e400b42898512258a03cc70f2c2d01de1d7958080eb0da489440179206005c00ac01512d1005e03b807506fa01dc03c80170ba2114400b8369007e01043b3904e802f00fc02080170f2e005c1b48693007601043b392691d5234744a084b91d81005e1b4807700f210343b395bf002e114631580198e16585a00bc04100ea005c00c803f00f225ec2f6857508ba1b3c75e875d246e43c44a7440d80760104339866f0d4a1a9c4a08ea90cee34721d6c86306d252621cdce751a160a3c72142a984e617ea144c0150512)) (q (ReplayFast.packedGroup 6 0x3aae3148627010d3a9624091009cf71204a294e6f811a023c6734117942e045a736c6490ca21ae2718d0e71c624be26eac6731ba939ae2428bc49cbb0bbc1944e5b8bf6009c9bf4dc18806100473748778c96194c35c43df86020f7c60882a5004a4fc21fbc8771cea0fdc73c4bc19b822f0272bcf0d1be6150c7814e51813e490a727c0f30125264e4c98af69c97084c1934db78cd636da4c9cb11152a264c5914e4784ba577a722c6f724761c724e1ca2707522afa4d3c9c3074e269a30dc66b0c35386e34f8e1a9c833e2ca8e4e3784f200ba3e7c7cf0a09386e354885381e602523aac49310a61d5270ac0d5206246aa707c69f1c1d308670a9176975b192432886ba930b00142128c2118762eb44c2930097330d945cc4c4f85e6313a65dc3db20f254e247ec8fd1976386a71ace2d2c212d8e00284b909622d8a719c6f707aa0b94ad58f26960f2c1c23884651b11383e354865e9a133c1478a85f51cd133f66848e0f01ba33f2684c0e101b63422716c48b090e1af2687c4831a1d388e002847108ca32e270ac8070fee41a2708c36506d228da706c4b31301221634288849c1720349d44e0980960144279439785fe0e5c5a94e0582860fba701c3d327f90b6e16d82dd010d376656f86692109375690486b89ba719cca99445388a612726e3c73b113e214479088969b830b9c1728a3c9b773cf4b104db78cc6288a6d7cdaf09a10afe30582be9b5f125ca4b4dab9cba0b041638d5e80a7119c0294bcf882611942254b2996522f3a6d4c829089536963e287c70f6240b48f0812e93d3040c95040b58dce27a200bc0b5002d360e0ac8d8297ab037c5ea4d4da25a353261ec66318791ee60b087b8895f168c2574da3848a4762098c1510261248e12293dc893b1a548564423893a108a33dc6f91245134e33d84d29b07036c82e4b0d8cba2c32580c4f31b0613dc0288b009b4344049ad85669883120c9ca4b5d80a2154c5ae433d867a31026c1c4f320d6360632a864d09ed2e561ca83ee966f023c5ca48b988d622e2583cd8308d63602565d4a92122164a54dcb07204a2b2c0838a9a960f2c1c59b4d61a92a12dc25c8ea49ab749fc87483569ab349d41fa435383ba0d4c0ec4d2f81b2034c6974d4f81c603546c74d4d9f5a090417983269a8f03b48694d3f836e30e269dc5910b261b6c8144a6395660e9c531497792ee3c047854d3381b203946b1475f81ba037c740475d8ebe1d72622c3e92c021d7e3af86dd22d92f8626c8be0985f30bc6224d2782b2057c6dc4d0f890e135218bc31704ca47d267fcaf5065933ee06a80db19cd33d67098d510586382a66dccdb1d1130be0708c2e99b7394c2fa8e7e8c87190cad84c638492395a61ccc3918c50cde19b94b0881b3fc40c042c5881a0b1466d8e7699d319742784093812602f266fc5472b79132e32286550995336e1648e5099b32bd41944cd582125622618c045186133262419452998b02140408574997b05ac60e4cbb9cda23f41fe8e9c8557037c792429d85560a7265bc2691791103620682c4995f0a7c156865e98e30d4411e4c49989231c2656c47d08bd32ae99c831f03452f0e5e18e4e99531924a6643df87be36946d383031b51284e0ac8a129937012402380431ab107fe0ff91f5193530c60248c3098e331c46d081551b4d329e52f84f0994713cc23e8ca2994b15f41b489a299471a6c650c4f709e6127422e445181c6078c3e487cb0f0e22fc2284c9d89c23aaa624c1591891326e2e786ea992f064c0174c938fae0842643c04f04b6021a63fcc7f1ba60c246ec43df87be0c141838e049907320c6db82511b55320e12782571b5d31fe18283071ba931ee06f80d31b2531de0459326988f038c6234c7182b605640a88dd098df11b42174c699a6630a46c94c67a5ca02a40458d849793012c5e44c5381a2314c025808698cb0c7c05e4c5f81be317a631ce131cea10047384c5f81a634ea622cc451a8e034c67a4c5398a6317c06f80d919b1317e67d80d31a99314e06d80e301aa337a627c2130655312e2be859a9893057c0a98da281cf012c0738086988f03546c94c238902308a622c0db01aa336a621c1eb03da021a620ce711c260fec73c4c2381e6308a61ed1b3210130e6169909b08060ffc70f4c3789924ca2619c05108f2021a618c0431a7d30be06b80dd19b104c607e8130985b05647bf8120985700c41b7814898470c7c9964a198092286260fc0e101ba33da60ec10f029130663398ff2959f023c0c043e387c20f8c5434a9d959e0f4454e435386a64fba60ace1d1c220ffc7114c13813e0c5c3754c11854a51b2607ce55048e39c2605c3472ad1302618283091c89301e90386a6969f05ac3bf436785ee2d3a19dc3670676055c38f432f876a0da419787389173138445c4be589c22f925fbcbf7180e34dc2588d26980f12cc25b8efc97ef3bec69984b91e1125de78584df09b2362a1cdc39b19fe25da5f9c09f0b961c4c9214be98b7216d45f3c17301ee111a401c27110052d960258b6497cb034c45c4001896211b406f8501107a20ec410902d00024cd25f0c46726892f7612b803502b6480a5edc5e3266223b43754bd988da52bc2804bd381da012c0bb844694b307e42ff804f090a178c71a82a714b24cca5e8c0e3096e25a43e287c70f6240b48f092a0979f) (q (ReplayFast.packedGroup 6 0x2732002c19503fe004c0028ccf2a8201cc0488b6680e7004c0da879d191500160028cc708de01cc65f822716ce12cc06f8507107a20ec410902d10dd089e2e58005198e11bc00985cd0362069c5d38be301fe4a2429b9365196a14f466641ff800a109428d84ca832b004c2d88cd08123004c0028c3b0966089c65f4073844e004a00acda90eed004e36c86e50026005401dcb4100a201342b1895125c6065200ad0d92219004e36995eb002a004c2d68c0500e6004c00a8511059a388c2d686450c9a1adc36f8c1b00762cf41218c7302be244201dc6d90dce172c2e7817102d62fd401d8983130901ce00980150b5a245c49b4013802a001401c84250c9a19142e585cd002607fc96380732bf211f45be845b0ae6024426b8d81052a2fec5d884b10a02011435c901d107a03ac42b878715d62aaa14ac005084a360404892c70072193432286b9203a53bc0758857176a2bac555937880e7195432684f10dca163c2dd81ff0026001400a86d90b9219142e585cf052a1d9c35c8073056e2d8c25880f1231a330460b85d5063e15cc2b88567190e0e145278bdf0afa2cd218fd02516290ade0ff8013000a10942658c3b052b195432684f1000a10942658cc31972334c25884d915b107fe0098005084a132c00a80390c9a195437285c90c8a172c48b848b0d762fb43b3932f0de201cc121825f0b1e07fc5fd8c0117d611b4258881f008e20f440b878715562df42788bf9082613649c485a115b507fe00a864d0b96172432289170d76122c37882650ece01cc9978013000a1094265856903fe11045be82951b0231644b891bd16c617242e58ae106722b8a0ffc01509161bc412f82650486020432685cb0b92191448b86bb0ece01cc9978013128632c437286d90aea159c62c8005084a132c36c86e50cae172432285cb03fe06dc7c58b63056e24ac5728ae115c62a9c37c940f110907fe5f6800500722e6c50280670f12284c41380110a9a10ac1c28b62802700542e585cd17fe32fc00981ff063e11f45be845b178e135c0a981e3000a11b400987cb105e141218fcccd199e001465f864d0c8a32d420984d90d723cd42fa94ef186907fe2e485cb122e122c626932f080a31aa00ac5b90ece07fc2db86ad0a42146c288851f0d660b349d7801517fa2fe46018c010a7a2c3a00ac073002a004c5088005007215745878c3b096a12e44ec816502123e2c18f8c2b048621cc62c9379036e01245b0401594221954372858f000a3d0c2ae8b0f187612d425c8b81002a0e142b28b68970306ec96080130caa1b942c780050072172c2e78b81139a4de40ee824318e24afa61dc5c90b964ac240fc4b10a0d07fe2dc876700e6001401c84250caa1b945ff8cc7002611bc0b085b70d5a1444359858f199a333c16693af189a2c0c65a8403251a0ff412a873b0092322c3c2889f03fe207c79093d51f8e18722aeccd30caa1b942c78ccb0db2157465c853d15ba2c2c2cc8b10930b001401c8c0519ae30ec4c28013173611c43eb8c24983703e42438aea9223004c7a3479d800a1b9c2e485cf231a06c44888c1b0f3a2e9a658c00508ca11b46584b9b82b2057c5cd46dfa9de250a0ffc005084a1b6437286df0b921b4c131831903fd2fb60098bfb01ca2fb25f7c31b2ae929360ec88ce942332cc00249f993f22844526487397de21cc5fe4f47800a00e49bc4b818092010c5c04f43a5b64b9a79ec265064d2fbe0b1816117dd2ed60238045176926f61529250935f26f44d74bb98ce2494a555caab17de05545d84aab82a6057c5dc49db87b60f4c55544f9a80a481c27c49bd937a041c4ed47fb8ff62afa774c68b13ad303e7748c0e9e730da41b289969de71bf437b89b89ddf3bcc77787191d393cd623384491e5743dc2824741a9ba1d02659c46508de32ca1adc71506b53c8e4e789bb020e26b278fc6f723221c7a78ec24b14313c561eb8a9695471bf455142cf8d1a0b3a6d5cdab1cf2394c1648d629b67192c82f4c6384ae318a11dc6030475131626284189b5b00d40198cea95471be455142b185420ac432f4d6f805e2a4cb054c098d9e1b542b047ff86d21ffa2a9c55320d5094612782511add28ee6048dad060636ca3ffc365147114fe1b28a3a8a7314e429f47078e0e1a243ff4f0b86d21bdc65d4f038dee0da417283d5249e4812541c3db15063c8ca98472587c2382cacf435d8e4a1a341378fc286b30d741ac92b7142d3bee1b28efa9e030f6ca988f8d20953bf62e18689170528f61b4836514793bee1eb84088fff08bc1eb82e306c21ffa653c50f194d3be616a826f052537063358f4889a3146c33984d095070f6c7fa49638b1a3d547ee48ad820e2a3a29dc3d915051056177832a87170f4429d4041882a0f5402088ad1f260e2a3fdc10715291b26169957a8c5f0f846e0453b85ce14ec0d041f39eae0f4c36481f28a7718bca69853b0ff6258a384d50f1e7612721c5c38b29351436384822f07ae402428647f189261fc47fd4e939db2379c2a08ede9b77420439c866b144522261f08dbb11113706749959a80ef0f4c03b47c38f863b3260acdc118293a4e79e838c9ce7192432886b489ef193c32c84f69b83370474984051ce53ba612482531ca53af667d80d31aa13ae614e82de9d6b098c1114e779cee3b2c1ff8e9c934f269c1d583b51331) (ReplayFast.packedGroup 6 0x594084804d18aa16e42da81e9034a447c0d881b309023de41778e75248e21bc54f8845098e14b219bc177090e1e6406880db01aa1e0450b8d0b1ac6098c72981ab035e073c0e98e431b6239d46eb8e7906120cda3ccc7991bae0bd40e78e791ac648741648e528f3305dc0c381290f134d246d8478181c603547408b651ac51b464378f8a8c1b2004084943f069a0d0c36885510c99177e58a8599163d0c56254826904d639c41328e4304be394c0f083151cfa12e4685849b0fb61eac69f93cb1b61126e8de828503e2177c91a8db0862b12a404283150936174421f45dfa37a06dc1428e750606463a18ac26904d639c41328e4300fa02143ed87ab087e177c28383151b620c1c14c894f1bee4f8c6eb431584d231541358081010a0784a439363220200ac29b8129187206dc0d683151a1637dc3268b570aae375a283c1e10b71126e134826b1ce20994721825f1ca607c4121808100fa07841078211050a0c0418391bd1b62342c283828b1cd61214052804b196e27f41cd8e131ca639c40d6815f1bee3e2c0948dd7005603ec19a8437243612a43c7849a8a0f381c2838e430c1a355402589fd080a3922306c5071c8639ac1618e3e8a0f09a4aba8fba886731ec6348c7b18cd0aae1558d6d1d6e136c75742ab855635a426c8d6a8557137c64e41fb93de377a0f7c7811a810246219827b078221ec10c80bb0122518c98495f481230f0413d887b086607ec4c186f12442062c7f093cd03f208640f7802d04c22ba405d81ed03d60694621851d09aa47b4619860d01221d9cb04409183da07ac1e0827b10f63f8413080bb09aa30cc68784630952190c14292b729ae0cc404882ab18be02c43cc88410a0e36d46e487191b950aae6778ced0e3233aa048c0910a6e0aac3c480d301b234c468f8d131a52340c2fa830514d91e264c08b0d0a0e20f43c48d151a6a2f74695478990921e22586c0351a6234b46948d0302ba4c2a4c0c08b271e45d43c988490f123acc77f8bdd1e0d1e260ae856e8557326c155878913024cec6c38d690e3236224c0cce519c21c6466e47899b1a35ac38c8d90855736546b68ce31b36363c0ae82570555024664d84af028e2604048815101fa2c343c48d2f178e338a048ce5f1cc639940488d5c978f037c6c74b0d8492092c7614983878209ec43d8433043200b405d86810ca251e2321c2ff031e4322219c0bb078209ec8e483c1161a3e8c13d887b1fc2098405d803d03d6190c0df843313052ee67c48bb8976b148494b4bb18a2216d24dec0f1137926066a08cf31bda26046f746bba022164230bcd5f066a350a205c6bb1ef9089e1c5822686db1e5c1b6840a8887110c30b919a97571bdc8118ba7a21e57ca3f6c7231b810a4e335919d0fda0a4a5cdd26121f12e5e026908c970343247978f3296fb3d5c79083ab0b46587a5b4c1dd1c0a0762271c0d501c6138a5b3cd59073d2046408897187861b32408caa716de2042409c3c7142920465298add074e1c04114480786c20ed490084090c5a49644094227875609cc8018f571022201c43187fd05ce0f4c77d81a12806089c16c82d72ae1033e8858971019d2d8e4548815114e1fac1498bab08112d865b08d07080a33e25b0cd051a1a0ff467b4b5f8e0241bc2d085251ee52d761b48f1e88bb483498b845c96ab194c3258ff31f0e42b213ec27d1c6d2d4e7c2850926b52d0606c84db00192cd60ab91de93df150c2a08eae93a7122c7399106934316844d049118d2a32821abc6d706ad12be4f7891113de12bc2d089d2961f027c8d3468f962e2c2c5478af10d1e2ae232bc6750cad2beea3793ed28ae0c9a56dc76725052aae4e8859f13b92a8e1db898894030ed41db8a009543297c800802e94b31cdc39d4a4f88ee404a29dc3d50a75284e1ec89b4816b02d4a6b4a11abde2c2a502c15926f127661de892c930b0e2c4d84983831e325a4bdc6992206496c22b8f170a5e297a456c8ad157125c604e865492872a9c19f8a8a926f02649e3492b95aa0cfc5504917ab0a1b62488c4af13a9154e07690b0800b00142a942b1800a0ac2479c0051d7123ae0028c12910b00146574853800a214a439c0051c1d21be0028e5090af001470d4397800a0e5a14ec0050539207e0029232900700145e5479d800a29623c3c00517b502560028094854f00141534677800a19da392c00523dd0ad600282b485f7001417d46fd800a2d4a378c0051f551bae00293b08dcf001485246e5800a4efa36fc005263104560028114862300141884321800a0c8236cc0051e351b4e002919e8d770014918465f800a23ca32bc0051ee11956002865e8c9b0014375464587b654922e7c413089517363298ce88b97192c32986b48b93043c86f925d028d163e3458fce8ac719d413d81fe8abb26fc08389b08a9b19442528afb0c1514fe76484df1ae5132e37b871c898b1bdc8dc44c186d214fa25ac3a71e0510ae3468724883b1a347804041875601021c2d4731c610cee1eb9140867316b4af4431f814a3af2166c3a71c6500ee295803a816b19d405a42b78dee2a8a04bc09709890a562608e7a844f1bf419d41ff8e622e5a0cac47f11d5024606c897a80e70f145aa403b883a2d72009c66b100500160028b4100261934322803b0b6216bc35a403b8076001600281ff16be004c0f486d32bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3260008dd7015a3a0c0138df71d0e00447098e850b7602646b1954d0f8a1f7c3cd88290f960354087816b22e6489c29b8e7f09c200349a889410b4e11ac6858e7d0aee3a240d784c9139a17743a34099839e351a013c0111c2600046eb8e85020e3a1c2be80271c2a358c06481d51cf2048404c81e30f8a1ef43ef818307aa16a2090ce87004e3a142be8179025a061457840999c26036c68580011bae075462a850909ce13b404c82b107ed03260568e830002375c0b581070022384c74380271c2a358c5b2824301da3a142be817918aa0324565850909d6234446989c91cfe0c54744846b26f202649ff89cc804f3a140568e83020e3a1c2be81790022384c0008dd718aa135c01380c91ac6023caa684e10f8a39fc3de922701f60602064c16b01da474c06480231d5a3df47bc81bb0aa21b42013c4d71d0a02b474181071d0e15f42438179002200046eb816b009a04840ea80ed004e04b40c2833d088e285c66d93df162d04b60008dd7015a3a0c008816b2b29009e2aa934b004e47e2090c4d71d0a02b47418e870afa05e40088e130002375c6b181dd011e553427087c51cfe1ef43e98555195a11640c085ef06620d441a3800f1ca6303c11841078b7600460f480ad1d0616bc7408e870002375c09085551cfe136423380490ae23a1402680110afa37dc0d2839b1b623db401a8d631a66041c28085031076090c816936f2722342a008c0ad1d0600046eb81210aaa14dc008812d1bed0e6e14484f2825b16bc7408e871cfe136423380011bae05ac2d3885f10c2205c5a0938b0822358c73e80e927c24b5ca434011815a3a0c2d78e811d0e00046eb81210aaa39fc26c84670ae214dc0b58e8502f206149c389d510be1c8440b938b002104860568e831d0e16bc74080011bae05ac742804d095637dc2be81211b6203fc0969267029600a459f82f58002375c0898e811d0a31543c08d0b036a39d417a89a3013e1c9449342f587660ed44c893ff13e104b60e58d631a66023c26f8b4301810486000812d1bad02b60008dd7015a36c4ad68121025b07a4a1f41218002375c0568db12b5a15a429b812d0ade11bc090412d8002375c0d28e851bee3a1c2be88471036166c0d88d0b097204862638e7c822f12245e240ad8ad216e405685690002375c0268e870b6a2fa47448477022e14dc9828df7021e0bd40e288db1cf2394c1648d471ac5045e744847701ee3a140008dd7095637dc9e880ff0afa4c143d2853d0f7a39fc23d811703960e6a08bc16924ce052c015834d022d02b673880ad27a237dcad68121060a06a473a4107896e041a056c5690b7239c40968d0b0e323a243d587db0002375c0b380ef081a02b42448b2d178a090c1328e531c86011c183930125ea463c2e88e7d050a13249f9440d9ce204b468580011bae1ebc42787191d12216c3d587db0f4a1ef42b4805f0ade14dc2558df701fe16d407780011bae059c7428489165a2f1474382651ca615f46258e430952126c1cdcacf1ac504b63d7884f0e321e9c3e3885b0f561f6c3ca80011bae02b4096805f01b6034c2b78e131ac614dc0e58e5b1d0e14f473f412d9d12122474280a50002375c0f18e1302ce03dc596812d178a3a1c1328df71ca615f47218c4b25a21674183930109720a3c61e412d8912059c07b8b2d178a09947298e43060e463c0d4839a815b15a42da40118822004204cc0db01aa342c8de8d62802310dc73e4001813202b46d88e85000237dc08180111d023a1c2be87810362342a056ce8502a200046fb8103023a1ebc42d80111d023a1c97e8c4b0a8e12a4258840c800300040d28db080033a140088e810002358c0a880fd015900060088e81034e3db468584d7034a1d7c6d8815101fa000473f84671d0a12dc2809485023900060d38f6d09de000473e8479002213349ad400180223a0409681a71a160004742412d89ae3db46b184df1d0d02b608380a7a2f24e42008c5af1d0e3a0c74281570a8202b473e846f014e37dc81d80110c0e12e4083c1a71a1502b674385af1d0615040568b351b6102b605685af1d063a1c07b816d1866041c0d288ab1bee029c23b8f870c423a22083ce870b5e3a0c2a081571d0a358c0d28df70afa5702056ce870b5e3a0c73f8469015a36c40d28e870b5e3a0c742812b0abe15046fb857d052a164c27a40ad8a8204b204cce1302a601147428e870b7216ec05681071ac603b435d8e7d007202646d88171035606b45b28d0b0486036c4b484b926f21f1c2388465205a3a2473f915d0bf721f41cd40998132054c07e92f723ee036c3d28d0b0f6206bc443854707ee39fc0e985fa8d77041c6b187990d761e245948db08f3314dc2a38e7f082e4dfa3c4c0ed12d2342c0d7931f07ed1aee0838d630132054c742817103562d9468582430066036c4b487cb23f239fc2a38a191b4a0c54744410782a63a1406a954d0f8a1f1c3cd902d020e342c045938f26a24cd425484e1081b39f49ad8e7e820f03540d58788815b37dc0818e131d0a3a1c2be80ad1a1625a4046840c815b3a147098df7090e3a1c288857d0f32054c3da81e3015a4c1c3e28e7f0f7a117c35d818321fe041ca3447b59c2603549608d628f333a1c0a9853713d24e143da87bb1ac6022440785a709ae4f1a3c0c75f011a14b625b91d50155131e7c58745013e) (ReplayFast.packedGroup 6 0x5249f780c8803f007c6ba80ad1ae202bc5f78d3c815f01346a180ad1ae201b403780af066252c4180837c815f02b46b8806d00de0dea00fc1b70756007c0588d51015e069c0f890ab125107c60db83b7003e02c46a880af036234f40d380511b1601346a1806d00d601bc0388c6511be12a486387a12b0a36146118db2836f007c3a28964803f02c46a880af034e06c469e83a5015a35c40278d5f009a350c036801f00de06dc2478d55044636fc9ff81f104ea226449a4275a31243241a0837283e30ed448341b78162354405781b11a7a0e940568d7100da01ac00f806f00e20a1475a8c651aaa1cac18483b7122502be0db957519ce02c46a881b71b3202bc6c284b9034a351473780ad1ae2013c6af8301063a12b46aa40af816235440db81a51a8a39bc67380ad1ae2013c6af802100e207c4180831d1aaa10dc14784a9015d07c6aba81b799ce0e940568d7100a2362c0278d5f009a350c036801f1a7a07c46aa81b704ea36fc9e98f5b1b3e17d41b9860f121e0ed44bf4275804201c421d8d3d009a350c180894f0f5620fc0278d5f03e235540288d8b0ba2178c6cf824b0bea11ac30e41b7809a350c0278d5f19ce07c46aa80b11aa201446c5801f00de36142328413036e0c0404f894f04ea1eac142828d1046089400085d1085a12ccaac86b11b2506de0268d43009e357c0f88d55036e36fa13ac0511b163614232804d1a86339c056894f0f4a1eac4148795104610cc2d78d970a8613e42e7888d0d4d07c6147848e836f36140268d4302a203f40288d8b0ba204c6603811c81630e940f080b1026255d40e14131816204c46aa806f003e088c1528403000104c6058804d1a86054c0288d8b009e357c036806f006e09140988d85036e55d469e848f062a0a143d58c23117e364a0dbc04f1abe02c40268d4319ce0a3c247840c8263013c6af8245009a350c0a980511b16015c232813119ce33ec1478f2509723662098c1311a7a02c4aba4131809e357c0268d4300a2362c036806b00de01c4247828518ca12a43d040b180a2362c0278d5f009a350c036806b00de01c40588d3d026233ec0708c47000207c46aa848f050a308c0db8c6483e301446c5804d1a8601b400d806f054a304461181b789521e846c24131860201346a180b11a7a253c3d588230f2a1e9c01a815300a2362c0278d5f0042015c78e8d9f026235540db878323da36140f885d10d4d07c60278d5f048e000400f806f044a46341428ce7073610ca0dbc0511b160084232841e82630c040268d43016234f44a787ab0fb600d40a980511b16013c6af806d00de015c12281f11466084445f8fef19ce17446c9846527923612058c301009a350c0a980ad1ae201446c5804f1abe0084038831d1aaa04c40db8ce7051e28cc13a87d908ca1e4c6c29377016106de098804f1abe02b46b8831d1aaa091401b804d1a86054c0288d8b0042015c1818d9326f606da181c46726f106de0138d84826302b46b8831d1aaa0c040288d8b009e357c0268d4300da01ac037807119f603840d580011a8a04c46328285231e1f543d889e90a8e3672098c06b00de4692056c04f009a350c30b8411026202b41fb8d3c815b06dc673803300a2362c036806f015a354418f830308ca119c6c288fb1b250c0e208804f009a357c6a18155066e040c2008d45035a35d2056cce7009a350c0aa80511b1606946a28d99015a36720dbc1b1036e11e46a84131803e01bc18083031aaa088c09882af054a35d41ff8000826301bc180801f060635541118411009e013430b8d5f0492350c0aa80511b16015c6738033093634f409883050f6e35d4151800101ba2e7c50c84651b3e4f4c6c2449b860255d223cc4011ae90c0e208804d1a860c1c1818d3d1aea06cc0db81ad1aa233ec9aa8d44883f47b46c24411809a350c0288d8b0a86365c29b910c881b55d469e43f7a2fe04c21cdc2470d62000219bc249066a160a18dc6a311e50c56184894e85eb39cc22a42b38d2a197a144c171287e20040848f8b1ef21544437414ba45e46aa0a3c4d7258104b690789e882430cd40a991ae815b023441c4027809200e423293788023058423b9378800300046eb8011015a3a0c0ae8db10212058c73881611c26009c0a78129242607a40d881b30e8a0c4c15993991cea0e7442240ad802200046eb8c55015a384c0af81591ce236c40848121002202b4709815f1ce200046eb81591b6204246058f8b06360fda056c1e91d0a009c6fb8e870afa16bc740801100c6053c0008dd7015a14dc0c285551cfe13642d389d510be1c8440b938b0822521c73e40ad804e3a146fb8e870afa00440a780011bae051c0a580fb0226164417a4027804e02b47094027804e00046eb810f002231540af81590a0e39c46d881218aae03262a88320815b004474280011bae069414481a71b62358c685815d1d0616bc7438f9f1d01009e0008dd70022053c2559594802300046eb8c55015a3a0c0b580111c26009c6fb8e870b7602646b180d52a9a1f143e3879b0f4e03240e88e790242307409684d709c239fc656934b0e26107c4378337067904b69a880c10592342c0048e53035606bc1a58db11cea4b8473841218002375c0138df70192074473c80111c2602b47418e870b7602646b1954d0f8a1f7c29b903d1cfe041e27083db0b55)) (q (ReplayFast.packedGroup 6 0x28822c6cdb3099a4a6a2c3c4f905aa0edc87c88a9102a3bec54784fb9fa6277a27cc4f916361a341d283c3077a0f0458c8a6914420b549008a8f09f6277a27cc3c3163256fc58589df0ac62c6c2c384f9151e0d9445695070a0e288227ccb1b13be13e47e98ab889f31ccc1f383ab09f1161e2b18b1b0e660e942c38ab907ce13e653484f903e22c522c3c58713be158c58d83e5077a29a427d900f1441161e4ef8563163622b41de8a690a0e550c510456393be1d9c08c85628b0704643b185638d261d6c9248fdb21fe0fa4347453585ca0f541d38f9b121914762878ab90e5246ec57880bb078e0f140f78b19162a170433184d11ebe12344338273226d143e89180908a0f09ec547950305d2062c8078091163629a486483cf15be1c0c36b868d0a0e445458c45078cd224e2281c3b513be13ec510850115720f54020450187ca403a27dcf41113e3c847ab90231572527450842e788ae0e6c173855e89f32c64aa88a2103de3762099c153207204ca1cdc457073513d6329864b01da197a1c3c613070d0c7e3e090068037006c18f40918036024213ec01b04f913be00d8aa0816b006c05a44ed8036158a275c01b1835133600d8be6898f006c6b744bd80363aaa256c01b2ae50e5e00d839685b7006c16d44a78036513a251c01b19b1126e00d8cfe891f006c621447980362f32223c01b0a1d110e00d8b7a83ff006c0ff443d803627f201ec01b007910de00d898a8867006c461441f803623c2208c01b088d103600d891e85f7006c17d419b8036066a039c01b00e5102e00d8b4c8807006c37e43ff803617921cac01b16a10e4600d84a286cf006c1b3438d803624621c5c01b16950e1e00d8b488673006c28e431b80362cfa181c01b167907be00d8afc8393006c57541a380364c6a043c01b15a501c600d8fba80df006c549406b803629fa028c01b14f5013e00d8882809b006c52f404b80363dd2017c01b005d0076043801b80360074027804b03d2233a025c04b009a2932027c04b009e0074028804d0abe16bc035401b809a0074025801b00d70764466401b803601ac2d2804f0b5e16cc028804d1e1e41dc782406b803a4514035406da9d606ea035c8c9009601340f481d880830b9400fc6f7070d007600e8769009e068c2dc81a929e9007600e8965009e103428d8402803b013c028804d003a07840d2801f008207242d7855f0b660ffc467404180a2012c02683031b863bc46f48ee71af6022c06980fd02a2151c270879f0181007e1ed801a803b006c1ed801d00361d2c00f88d5032e0fcc028804b009a3bc46f48ee71af6151c27088cf1e8a232200fc01d003601b4035804b00de01c42bb8cab003e0e940d681af072a536c6e18ef11a4635ec2d18d82803f006c027801f119e2e5c2b485ad03461bdc76e88d91c7646d485c401f8036013c38085252a561444464401d831624a40c68179003a007c40688a910161df400d804f00a2012c83d851b008225cc49f86691e99010625e8040803f013c3b481a30b71007629a83cf003a006c8bb9111121623a41e3897307560e3200ec01d0036012c026801f1c763c446f980d50b46054c0f187c507221b02020c0411299068e0f78338803b006c0278051009a16b42af8021003a45dc8888909078e238a010c7010b0d0076020896e803725b43b3896d003601b40f495bf2b29006eadf831b0822006cb0b81970715006e20895bf0d26013c28d85110636007400d8021094e102c0d14411ab7e1a4c027851b0a220c6c00d8021082234ec253840b8cae102a208d5bf06363fa41c5c70f11b22304467838b1189102e34b88d91192235c46a88bd118e233c39186870b8609bc33685990fe1100e2cc893c83df01b403881ee86371d64a2e86970e5a013c035801b004201bc03885110a361a4c33894f5094e1954315831b25350ffe028804d1cad0cde1378efc809f013c025805109e625dc20585ba83df452c2ba404f8ece1034201849300a2013c025804d082225445cb85690b6225b445d85a30dee3ec40f78743116222bc6a7815326aa218c7de871f0e361634309852927be0fec4b0844307fe0cdc72f4411881a100c4b6859f0926012c0268faf115e23347de81e924de0762206c955119a012c02681e92b71102e0f488c88807012c02884f3128d0ffe027804b0bea357426d8e6287ef1a2c30d43dd837e56440e1439b8e221a647e28f4522ce0e6ca67825f091642b42b9850f010e585c83d944101d203acad0934d07ea273447e439ba2ce3f1412f87110d32533c8c084fb0a5e15cc65342e7a2ce3f1412f8b970276143c4bd422385ce0f74111913c86e71d9487f429b974e4c520f2d477223904667b5872d0ece43fc7c88fdb208e1b3c36e86db0232411c87f869b03ca07a456d41e58a224bec6628e3513a618ac16f867520ad04662888e090cde4c4483986290c4e55840f289110b72074c0ea8cb7231605c45d181190dfa297c14f829b08aa1c249ad843c868315ac9bc431f813e2bd432643159d623b142a38de2860b0c144d3407f8fd201fa184c7e915010c161d281e9031a06fc0de94a91c810c0e71581a71a450a3e46e864c851b21544598896850f102c2ab913084eb0a1c39c42238c261b220f8c6632c2506de16a826f0525032616a8b628163043c88f40af8bc623b447540ad8212) (ReplayFast.packedGroup 6 0x2c8213ac79118a1082e9bc816102a6152a102d1a3042107de04680df0a5906de1ea8271075220220bec3b52be64344794417b94fa436c540411d95aa436c56b407f80fe0c22035c5d106e601ac5608a710cc60ebc17283d304e901ae538806b12e22c9c51483b9041606da035c09107620474560806b0a02279a035c019023a2b041d8806b14e22a5c1718971164e16643328491076a0d8430c88a7114a20d43fb830b250a080c25f80a504f619d4824411d95ce047444f8a710ba20efa08ec06b023a175453882050ba600dc1d882850ba22144573849112d607dc1b98599075e0eec21c9035114e05ec0be8527061d07de4b58a7100d60ec408e8ae71eae175410285d3006e0b9414285d10b821c9c16581f70fa2149c29485810af20dcc24882e5075e0eec1c788a704ee0c3e41a8771097612fc3c980df015107de4b5849110a21b141b985990776162c453817b02fa20d425d84bf08ea037c0fb92d0859725ac538806b07620474573849110a2175410285d3006e0b9414285d10b821c9c29283730fa216641dd85450b16229c3c6817b02fa20d43b884bb097e1e4c06f92d083ef1e4c40b87710f1a13642f9844c823b09cc08e4101820203fc2c5411d94e2174400c811d113e0efa08ec1f700321994248896712d614a42938a7105ca17442e087271eae21fc1b98599075e1c1439e838f114a05f43fb94b5061e056c08e87a50ed60b2c3c541f794e20b942e08727078e07dc3e843c794e2174444f8ae7077f0dcc1ddc599075e1cfa0fbca7105ca0ec47ab81f7043a2bb41d783bb071107de37a806b0ba2170439384910cca21fc2f881f706e70dcc59341f78cca1c9c2e0849110fe1a0c538885105ca01ac3098599075e1cfc2c58b6b114e22940bd817d10da1fdc2ed830f061625ac592842702b6047430587a5045607dc3b543bb86fe276a1d8c5d107022b9c5388a2912e22c9c2cc913b114e1fac84742098736496a035ca71003219941d88b270b32133c1da873d114e21b4a1d85d70406082421480190b320ed439e88a9102a227c7ab88a7106a28a44f3806b05764c5456042bb8782506a035c3b50cea16644b3896b05a64c54560827b0782062c7e9806b0576432454b8f1515f2029417083610dde45ec20384ff14090ec62e8837392e208741c04359846608021a2c6712b421da482b826921b62ec41cd929c86771b3c9d0427984f2519a154c345172508a6a3e81be84471a345ae421d87961b320ffc6cf0dae0d620f8c36f043a2e4a05bc71510dd01ae0c5827b03fd0106aa18a0a80330104349801915c61d9c0358aa707a607c450a80b715160d9411140b78ece1a4c05b41f180d62a9c02087670d26006457182d507520aa454580b78eb6271a035c0410ece0064571868911162a2c11783d700d6285416a826f20961c1c3f78a530ef20efc87c8ae480d701043b3888b151619d40358a53163a4422035c0412b7e2b743b3801915c60b8c1b090670a1a184c82b8ad880830064571868915ce1bfc1ed806b15ca01047d38aa7116222bc3fe8779016e294c4a58f41151608a450a40b780322b9c0358ae500822a9c57186890dfe0f6c7d382f1016e28545c383bb0cf62b8205bc01915ce01ac57186890dfe0f6ca928ae480d72b9c1ed801915c602dc5538fc711621ff40358a53129607c2035cae707b600645718fc711663e3c05b8aa70d1201ac50a833b03e30ec4545406b95ce02dc553941f138d006603581f115ce02dc55386f70032294c34895432a720f6c50a88b10ffa218caf98613227e08ac4e390610a022a2a0f8d5bf0033006452981f12a8628520f8ca5310222b9456e83e7154e07c4114c501138d07c6529881115ca2b741f38aa70d22195c33a874b15160f6440382d307825064a6b80b51f5a1b74308406b83e22b94035822910222b9a114c1f116da2b92035c9c70e2207c4572809f06e62b9c05b806b154d088604f806b85e201ac17441f1938e07c400cc01915cd07c605b8aa72756507c545948b142902de05b8ae304422b94020d6130cc6010205bc1f1016e1854020c04115c108861ea8221239a07c405b86130dee08a4a9c91cb14a622cc170809f10220f248a691670a062b644af86610e9108861d383a91026294a0f8c6f707aa22c4a9840b780822b8405b81f115c902de43186f72be6294c0208ae10e960dfc4a182ef078e503c1e485d880830f5405b809f0dda294c57283a7008102de1bf874b016e2b8c28e88fe816f0f541bf874b0d0a3f1c45788050ef214d457287ad0c3645ac4e38a53142a05e40f483c51afe08840df81bd0c4e250c05b840d172514d6457880516de4c54529451d8e26250a1d8c8b5138d0a4e1d882710525140e2b18b1b0a3a2c642818a2109f2554455c45038a3a140c58c451d8a3a160c4ef451d9636141c1e48a6909f22ae41ea851d14421bdc1b487f5175614d47d28b148a3b0f2c283c4f91572141c58c851d14420f1c53483a705ca161ca9d8b1a8b0f141c58c851d144219fca00451d8a0e2c6428e8bb91635147627c8ab907aa141c58c8f83162a13e455c86710e921fd404f8a688a0f13e455c85031442158caa88b1a8a0713e42818563115a2c6a281c5631636140c53485070cd2147456f450789f2584c55c44f989f21b3427dc58709f6141c4ef44fb89f213ea2c3cb190b0e))) (q (q (ReplayFast.packedGroup 6 0x2e7401a80b118f20d1c63a804700c2321402a93eb1902120459683fd17e10a9e19885c70b86022461382310fc21f5c0588c79068605a40308c850b8230344918285054e11cc23b8c811922021c1358c3f18460a2c5ac400b8fae40b42e093c526b62d64254800a854f0cc42e385c30112309c11885c1068609143f288590fc62e7401a80b118f205a402380550f0a034421e861d192109161a18089184e0cc42e385c30b8204247c592130602303412291dc81630d0c0448c2701622e7408482a7048a484c60640b180c232142378343068e31d40448c27066201542e385c3026a209441387e30f5e08c412382c9187e2de407593e301610d0e0448c2700c2321419885c70b86315c12482310fc220641a1828f18f10d0e62b8089184e092419885c70b8608c43f087d706862e741838c0d1cba01846428719192212142f193d3005a10ea183c5c70b820c1c108434380c2321462b8089184e092438c8c91168a0a9c63c83091f150c861348070861312145c980af04ca178c9b842a78662171c2e18089184e08c43f0881900c23214147c5c50b820656237842e81130d2c62b8061190a02240abc719192104d62e285c1085d02261a88c750696315c14781950282050c09d8087190202242ac8c7d026a036406f81568113018464281950276021c64084730a6e022412f835118ea0d2c62b8355069e2d142e385c50b86170405b864d1f1623745ce8c0d060e08443ea8829089631f41fd89f501ea2fc20cac08906a231d41a58c5706aa0d3c0308c85168a171c2e081950c9a21bc46e8f8b181a2e7418382110fb61eac1fd8bf109564f445eb419586aa0d3c5a286d50226065409a8c7d08fe23820cac355168a065464080e301b22fc45bc81cb10050656068825f09122cb408b8bf1026e036c06a815796b24b645bc413580c23214234804901120d2c62b8055168a171c2e0813518f21e745c98c0d1f1600dc5ce8783060e324a09ac061190a11a402480550b8a170401c8067104e10ba044c25f0696315c1aa834f168a017409a824f04a6044c6068c3f03f21e742ff8c79054e06540ab8c7d0c6208940b2862701110a9e0308c8500aa171429b813b010e32049dd8c8882af0a9c1c88420811317142e08087196e00746408b7901e2136c5ac84b317b101860b580610112309c1a58c57026a095c2a8935f192102260308b4504920914125808918ae303464887150aa215541a1848b0ced0226124824b18ae4d84648406180c202245f883310b8e170c0ab8c2704621f4c3e2816b00aa31449f48c8080c3022419885c70b86055c61382310fca20cc03085c50a6e050c2aa8c8f18fa4e242278c8109ae13845bc91d30aa606e2044c3310b8e170c0ab8c2704621f9441985c5011214dc0a18555191e31f49c4844f1902135c270905916f1022619885c70b86055c61382310fc2011c0308b9d006a17142558bd701fe1dbc044808f24562de20abc15717e216c464a42cb8afa140a147c3f9187d0a1e12d805082c7155463e804900aa02ac235937c82af0d4463a834b02ab0fec62b414f81c603846408c3f04b610da09acb450492095c1278c27192230341a78355051d02c68f58bd6815717142e185370aaa31f4235844a80c717142e08c6f06990186030806317e22d140f4828880c3018462b816b168a090c129824904ae093c61f8c271922303421b834f06aa3e2c057848b11d6320463c801d179215440788b79032a2d647068c7c80c73e2c0308c570662171c2e180630fa608c4613835107f631d2031c0611726315c0b580550f8a101461f8261086e3144640406182d601545a2860d0696050c7c58c270bda0dbc18e804725f631e43bf8c0d26c24fa401c824503d232042288bf080ab171c2e1806100aa2fc40ac815f02a62e7462b8bbb00c60cc41a58f8b184e476c165406380aa2fc40a98bbb02b22e740af8c5702c232140a78b450159015609a805500b62eec0a881a51739016e0e280b080ab04d402d80630b8a2f5c02a8c5702c6056c0aa8c85173a2eec4008cd5191e072c29b855516f231f402cc4e1029501565eb8055173a05445dd815d190a04d45a28059013e07a41434059826a0dd202ac13500b6016402a814f0b8e17140d88c8916b2023418483211776055c0818c850ed61e3c05584b7069b16bc6404321900204244a481cb18ea2de486282c7187d0c260d88b59011a04d402d8061029e0c741658c0d0fb21e4c054828b28ae30fa165c5c70b820c2209ac05b00c2171c2e18331026a32140ae815702c62e745dd8c57034a04241a5834d17ae309c11887e1205a0b2a184c301063a0c22165cb45036232245ac808d01564cd425484b718f232047528320826b0b2c5dd8151173a0cc402d805900aa171c2e281a5036232245eb8b59020602343b587730f1e1edc99a813518f214dc2f6438f811a0dce0d88b58861f06945eb430984223032165c1e90662016402a80610b8e17142e182cb16f20c2407d810f02122f5c5ce808f02b61dbc62b87e1069608c461343098662018c030814f168a171c2e285c324ce489c7bc85370aa231f4437844b10621f8c11883088597018c030814f168a17142e180e91242499c9138f790a6e154463e886f089620c43f182cb0613309c1a58c571f16056c5ce42cb8b8e170c1188331018e008c7be427780d6) (ReplayFast.packedGroup 6 0x4d440c87c72a9901c60088c7900a232142378bf100e22e7409a9207265501c60088c7900a232142378049006217142e185c119aa14dc0388b7903aa31d40448c7d0b9e20ac40c842e811300c466a8bf1168a3e2c04f86d306260552038c03119aa14dc647801118f20144642846f17e200e402a8b450b8e17142e0804301aa3e2c180809f00b231f42ad85590da623ac1898c0d18ae093c102405182d600c40288c1d17ae2fc466a8b9d029203ec0158049002231e402a807118fa116423e84d71c2a2de40ea8c7503321174544407180aa17040984051802231e42e185370aaa323c63e84650b9e205c42f805117ae01c42d3857d191101c663e84d9190201862d68c9480a3004463c84650b86173c40b885f0092073c0e88b79020e31d2024cbf1006220040248c85260606f2024c03110022e740088c7900aa11bc09a8819104e211c3d7856f265614dc0a68bd6802300c40248801002232040288c3f0b8617040388167230a447c030883f0fb60224648825508ea1872044c023005200ac5ce8b450146315c2518253060e4f4c6064061809200c4038911f004600a4015918502ce01845eb8801173a2d143d580891922028c62b84a327a60a6460640a38a5e0de417683110e224db2044c7ab009200c4038918500c22f5c4008b9d006a014461f80111902039412a816327a23212038c06117ae00c40248801173a014461f8bf100e21eac59c840506020dd462b40718092004464080310b8a20b403891310a6e1554647938918f901c6416803100922fc40088c8100a230fc2e285c3190a11cc0388c7d080a112c62b853724bd01c60088c81190a11cc4178061006201244008051187e039403885372152439a038cc85173a4c145eb4061806201244008b9d006a014461f80111902039402a805b219e4c0c0a68bf118ae321429b825308e60184426884b0fba22fc7f783070e3231f40238c0d1922309c0fc936a8093014461f80310092016c0e88070809301246474071848e2fc2024cbd7002232040248c8508e601c463e808903962de426f85fd0ed9022600880490b6d01c60088c81009232142398051187e03942e284d90a7a052c5bc81cb0b6d01260288c3f00622d140b5823117e201c45eb8049173a02b415e407180a230fc0189045039e028a024c23117e2014461f8049011e092a024c0ff04622fc401a8011190201542e385c518a21f143b58049011100460288c3f00620044642807117e202c402d8f7d100200ac9bd81c080e30044642803103c201c49818f7d100200ac9bd81b880e3014461f80e1002232140b5803100aa2d142e385c100e22e740848cd527de15440568f8b18ae0c04475825303c61f346064071815e31f40248051187e03840088c8502d600c402a803503c61f144148c8f0156052460e807100562f5c9bd808d16b102ae0b585c50b8614dc055844f192213841608b79184e097c5b240af802232142aa88f8802312040288c3f01ae2fc412280af00220a9c0b482bc802b17142e1846900290a9e0188801003a3f5c07981b8815f00d40198b9d16b20594079801c802302bc648847700a230fc12a824501ae2fc40708481069631f420b82a7027200740768b7900860042153c05526fe2de40219378815f035c5f88051187e00c45a28343054e309c0fe8c7d015e0d2c129824d18ae30340fc8925170a1e1a057cb450b8600d401b895d068e2e746068601005a02bc9e9434b8092038402a85c50b861ddc414844b0a7a323a1a3c0370066303461b8b5883fb105c274921703f90d0e0288c3f00622d142348c7d082e13a490b81fd0582309a0fed36b0c0607f42728654848b014461f80d717e20d0c12242c185820b0c63a81d516f10d0e1538c2704ba0af62028c56854f0b0c125cb7903aa091e1fe8c74848b090c040807d01ae2fc42408051187e00c42e385c51fae05144008bd7004603ec5ce8245006a315c21e8a171922309c23b8047018e2e445bc808f0ed5035e2408051187e00c402a85c70b8a059c596805b01ee090c5eb8231223e200401180fb173a00d41228c57087a285c6488c2708ee011c0638b7901ae023c79b424580461c646488117184e0b0c0638b788463014461f80b1839a072c051cc75058e2de2028c0510d663252030c0550add014602880610b6d01c62e385c5029203ec3b582bc80c301445f880b118ae32040b5848300c232441348cb700e22de40788b590aea171429b8555191e31f463b87a3271101860b580e3006201542e385c504ae11d40308c0d04c200745e480f116f22d6402180332432022c0b1876b01f60522030c257006200dc0b18cbd19aa2f5c5ce80a3060d01460588c57006208c46428483083e01441438c9118c609846138c0d048a44c40e681cb00c231d2122c0370b861704055816306c620c2118c0f502ce02c462b8231003a09a40ab4231890a055a058c03102d2515a044c5eb18f900c60448c27068605a41a38c75016231e401882430496091c6488c3f00e203ac030c2c916f100c61228b9d006a02c463c834302d20224613804700c2321419880550b8e17142e182310fca1f4c3f18833054e098c1a58c3f0062320423992190f0a2d6406880e301b230cc5f88b7918fa072c8e984d7089100c624080f900610d2e1a182a704c60cc42e385c30112309c11887d3048a)) (q (ReplayFast.packedGroup 6 0x12b461f400b806e010c0188c7900222eec02285c70b8a170c0058c57002a2fc407b816d034a39ac5eb8c2702060234a558da2802b018c01b8043006231e40088bbb008a01545a280db002a04cc63e8331066a07f4613400b80c600dc0188c79008612040088bbb008a01540b784cd081a021c5f880d1187e00540f18c7d00161f1a01bc03118f2010c01a8b9d006e30340198b590092321407984c9090225f48df804b19221c6462b404981e612040b8897d0039010e0188c7900222eec6408043190a120c0288bf101c6012401a8033173a2d640b881ab17ae4dd49aa4049990201445f880e3008632140188c7900222eec02a85c5191e014c5ce80fd03c61f143e387cb10521ec43eb882f17c24a8463e85370091014e640805117e2014c5ac803118f2010c642848300222eec0b88c8926ea2f42029cc8100a22fc4029803118f201640218c8503562e740088bbb01fa038c02a8c510f8a1f1c3e587b10fae20bc950853700ce31f4024c41721ce4d6c26b84a9244653640328c9123da4d84024405980a62de402c8b9d00222eec07e805117e22de4640803118f2010c642848300aa31443e288290f624a8429b805f18fa4e5c873405f88ce022202cc05117e2320402a81ab16b2322413a939080a732040088bbb17ae040c0298b79011e0162029c05117e200445dd8bd71902038c0188c7900aa18dc31e805f011a2d6402987bf19124d5462893070a6e1f143ef806718fa439c64784d70afa16a47cb818280cf32040288bf100aa31443e288290b8a170c23381470891017e0088bbb020601142e385c50ede014e3e3805117e2320402a8c5080a300c463c8043190a120c64080111776011402a85c70b8a05d40288bd70206014c5ac803301be02343b7876b0f1e017c5bc80e9003a090c3c1846726b217f463e405f80222eec081805880a7014c0d88b9c80a7010c6428c8900a22f5c029801117760154647857d110e57043dd8b79101e051c9c3405382ea00c463c848326e901460188c7900222eec0288537191e151c63e8f8726b6439c33c81a722b501460088bbb006231e40d28b9d01fa00d464080450b8e171444387b30ede014463e8f8726b619e40d38b5922b6022c7b68b7880a317142e180528087010c5f88c8100a22e740088bbb00be040c187405f9902010c5f88051173a018c02f81a5071e2f5a031c01117761504647405f80222eec02285c70b8a08343d9876f00660dca02cc0d9006231e40088bbb008a01542e385c50ede01643d984d709b604bc63e853721cd01460288c8e80b3171c2e290b480a300445dd80fd08e64aba021cc8108e600445dd80e3191e150480940398b8a170c2a1844a806300e464285c10b8a00c40ca40398086320401c80508093315c1838c0c807300445dd8039173a03f401885c50b824bdc02f842e808700c42e285c118dd00e601885c50b8200e46488471085a0184024403982e2010c6408087187e00e462b840500a316bc5f84039808632042e285c1006200e42168171082203cc64484b916b1010e2e085c5006200e4021842c80933204021c4b1191100e60b885c70b8201942368465190231f40438c3f00722fc402180f70fc221f43eb8c0d041e0a2c1b9403982e2021c61f803916f22f4c15e403982e2021c61f848b00722f140244039807201261618c268073145402c4031904a207441387e30f361ebc018846300ca11bc236847108ca32146408c9118fa00e461f8049173a014407680f316f22d649a882c309ae309c02cd3d9005a08ea024c7b1009101460088bbb0b8e170c0b8840d178a315c4388c26809300445dd92df129e0cc418083611c52315a01cc03108e232442368c8108de321441387af00222eec02a808702e247dc5ce403180622fc440e87b100222eec02c8c8500e22e740b8803901c2038c0a78063187e32046138bd709d6048462b403980e22e7401c882700b232140088bbb008a01540338243009230fc129824d18ae303418e8f94809300445dd804500aa209c01c8067048601646428071173a05c440e8829086e32040248b7901d61dfc028404980b232140388b9d02e220843c9881d105200e40448c7d009203c42188b58811317142e184db089101c641387af00222eec02a91f680b300c45f888270f5e00445dd8059173a03f4a03406381b606ac5ac4059903a00c45f8805917ae00c45f888190f8e00445dd81ab12d22d6202cc7b100222eec3dc8c8e80a331f49ce8c8e8093209c41280111776011402a85c30b8211f43bf824300ce039461f8c87039209846138c5706c63032021c0111776170c237846d08e211946428c81192231f40ba80f7022e133443e8c2718ae368c6064031904e1ebc0088bbb00624e6c5ce4031903a00e40088bbb008a171c2e281b1034a2d645eb808d02061daa008c0550b8a1704018801118f2010c5ce810919aa14dc0248c7d022232142378958809301240188043173a20040e58b7919aa14dc647805b17ae004463c85c508ca01640698372808700c4024805b17ae004463c80390b8e171407f806303962de4021808f0ed6207402840638062012402d8bd701fe004463c80550b86461429b806310562f3c63e8555190a482c14740638092004463c881900a30a3c0318c84809301240388bd7039e2de40088c7900a232142378bf100aa) (q (ReplayFast.packedGroup 6 0x16b494d80f384d63cf203ec171090e01f4adf857480fb03cc17883a11ef6069403e817101fe121c1fa80e90b5a30e2081c0e906b503fe078843681fb146ca7640f3a2ae0f941f482f10e6216bc28d82e90316535c0df864b0ca6214a078c267171d03be194832d04c64d32076c0f924a103a61b78371003903966bf843d2239036616d944481af137c26c8d7681a726ac74e40d18d0236ba066c3d31389030651e84f305562752058c599003102be5558502815b062c0df40ab8b32140a043c087139d028e5d0837a81330c9419682ef269902363fd8b26811319c436695171482436c52b83a50ed257ac3a286d507aa022452a949f133502263b48745043a20444fd83450cce09c452884932495021e56e85a1139101c60cb8a8880cf26544c885a1131d0196380852521e6227c39e862d0c664372031c4570736157a030c76703e9017e1348b770b7e0b7c24780bb090a57d202ec6bf003101661e689f90005015e922950d0d79015615980cc80a71c0c3a64051825607ea027c6e3072d0046325801080931ccc18240458ece56a2021c65b09e900e602e9348806f027c580402b80d627da00dc41f010e16d2007ca3b176d00363678356801316dc00284f0800f16bcafd40038012001c6f3800325fa36f2004c009000e3a4a004c0091c4a00ac0038de700064d246de40099dba3b7c2d78ed702ea001c6f380031b7a054401a804500121e943d587b10f7a1f7c3ca888725be151c769847d03d207b42478243001a069c69080df17aa3fbc23a80370bf63b82006c3311dba3b7c00180071bce37fc0e0857d166e060c6ba837f23a6135c1e885a91d9a1d2c1f84009800e379c001939b1b79000e0018009000e379c081800f001a3b5c00180071bce16bc76c8e930419003e3d987bf000e379c0818003036234840468edd030215f476f400d9dba001c6f3800d1bfe040c0018edf0afa06c40fb8d20801b06940014009834a37fa001c5b9000614dc76f80071bce151ca638ed28007001c6f38e2502a600ac0f187c7205a1f143d885b902e24d5409992a11bfe03ec0018009001e06ac76e85bb1a424cd42438da51d9e12a4a4381291d4a50b4180857509524d6c76995091eb61744a43802d0f8e1f5c3e480070ace1c44018800d24060844770936d1c9900361988243045a08f472c4007800e16ec00d8ed902d600349f4402b81c600e476b401b800e56b2006c00d000e16ea006c0070b72001c71280390a6e32642aa85711da63b740158289009e001c7128c99051236f40ac816b0072006c0f1809903861f143e387cb1aea03cc414879b0f4e0034060801d128211ac0048ecf1dc2047c4be841120fd00ae0b585551da614dc0a1802b02d6001c7128c9902be056474a80ad1b7900e607080db01aa00e473a8d211aea1424021402b8036001c7128edf03c61f143e587df0b4e15f46ff81d1039e3b346ba800d08d60b1c77080871ce9006e76f801b00a200ac2aa80491da613846ba81cf009d012600d804900a2135c76f85551da613846ba91d30aa60702028c0070b72006c0038051263a06f2028c0070036135c76f805103a2073c7668d7509be138476b8ed308f6117c2dc8cbd03860b240798e59046a2d3a028c01b009f001c0de4049800e3b7c76b85bd09b217ac769403981b6035469092c11ae9006e003801b0b7100ae00385b880373e2c00d8165000e3b7c64c85eb1da613642708ed71aea07545b287c306de02b200dcc99287e135c76f801b1dae41646ba84e11da61564024401ba87e001c76f84fd09b23b4c2aa85bc800f006c2da802b0a6e006c76c81671dba013c6ff81c5034a437c6de81a7006a05746908007003212e47678481248d001e25483390a12145c1218f6d00ae35d49c780d30f26001c5c68ecf08ee11a401c843b1dc23b4c310845a809f3b7c0158edd02f206142be850680573b7c2558dff03d2499c0898edd0b220b2a00dc1e91dba3b7c00d84ab1bfe15f493381130b22141a00dc5af1dae059c76f85370ae21554769846709b2006c027800101ca014c07781a3142e09ac72c8ee10bea141487b844c803707a474a85510aae326402a802b0046006c02840559dbe16bc76b85370aaa3b4c64c80531d2a154476e8167028a069c05b8dff030a3292029cedd289a3482028cedd1dbe05040878dff030a15f451e4049a87e0124400404b880a0002024c0b71f15010e8de8c99053e0ab436f92c0807311a42378ed3082e3b3a01bc47508e63b8420f8ed88063140c2cc8b22802b09942f193c123d9004632982a10129002e00a8c8500222eec031800b166a2e72005c00b002b0184021400b990a00540058b58802b018c021803118f200445dd93c5036206ac63e8bf117ae11a409680388017010c0188c79014a002c606803704c6005201bc0a50016303401b803118f200445dd8b450b8e170c62b80490e3232448f685e3005a106c20b83172aee249463e864d061211a401c8b851062309c3f18870809300c463c802b23da055a01bc043006231e45a28243002a315c12b82530492324461f8c2723da00ac3ce401582de484c085935d037d002e0188c7900861204005824d049e30fc62b80f90959002e02180111776002c64884770e32315c00a87cb192a16cc4b48bf0802b00dc0188c79008612040088bbb008a01547f78b9f01a2) (ReplayFast.packedGroup 6 0x5461b091c30812080c16982ba81b31a4c06c40a79dee37ac6be85b302a23bc40538eec84c70c6c012859324e206ec261946d1cd9098618c9592805700aca2d408d8056023212fc02b0ec100c6015803080ff00ac03f425780560c1212ac02b0bbd094e015899284a300ac4fc424f8056298a126c02b1399092e01589b6849300ac8db424780562cea122c02b1605090e01589ec847b00ac559423b80562bfa11cc02b158d08d60158932846300ac497422d80562b32112c02b164d08760158b32842300ac56b420f80562c22106c02b1469081601588ee83ff00ac1e641fd805628fa0fdc02b150107e60158a7683ef00ac50141f5805628b20e6c02b1455072e0158a1c839300ac58241c580562a520dcc02b163d06de0158b22836300ac58841ad805629ba0d3c02b144d068e0158abe833300ac57b419580561bca0c9c2db050506463b38f5c827300ac51c8a6f148a2414480822680c7018c1cd8fc522ce04e42db825f088d060e0f789e0830300ac4f28181137e56fc4ee87671fd21c3c4c241818ece3fa437a90ff0002222c34995bf13ba26c44f183650d120b544c686752af641cc30989d1088a21aa0bdc02b13c905ce3b381971a7505be3b3816d831a34ea095c02b025501660158058816f148c05b41679f1a0b3a0b2c06b14f9058e346808e82bf19b419b415984a2354a0abc16b103d035e71380d71af21384772414d87c62a720a3c569025d05162e18685170505062928a66826b05c49f4402bab6e00aa08ec5112bba415a044c33b02ee07fa015c02b0d9901067628dfd0afa3b02015c0410ed216ecaf68769036a246c0da80412bda1da42da950917ee07a40f083c300562dbc04484b5137500ae09a8b6f2bda01043b4802b01fb07a42dd404192e208745b781350aee57b43b48733008201ac07e811d10d205ea020c14116de010452241418a22146caf68141144600640db8af282832dbc1ea801902821fd40db8a5a82831c5c4ff41358a0604d43b48147028a558c0a685b90ad20b344df402f894a197436b803b0ae60c0c31284e52ada05041ac802e803716ec2da8bad1ce605d400d41559d5212e468e414f9a3a3b0425c8ea8829b1da485781a91135052e6b08d171d4d051610e87690e8a26243b487452ac626643b48745028a022424f81b7133902263b48088828f08743b487452ac657b41c04145abda1da4395867d09321d040d7891a826b1da4ae6850282631d9c4f3410584e6023e1d486f71f4e22bc402838905d64444082902311663e3c8e8931311260db43f391cd05aa465c4518a83011e0dac06a81e30f8a1f1c3cd87bd0fae46ac0c081b712064aa433382110521034e1b48e448143405c3a8407186ee429a02dc2b500773cb4038803b0a5652dc7dc819f063622840c2942d07e2192432e865100b604c42b885730b5e148418180a12b2e0cf436384bd265d028623c8c8704c20afc36e820080e31d9c79694b70aba261a01dcf2d007656fca5b83f08077034c01d89b9067e52dc4e2403b807606147dc80a1285a034c0d280711de60784a5b81a909461b3479c89a71975034e3b3951880e3449c1ba82630352126a01dc03b0b6e4d34135857328ae39b47dc403b8b6e15cc2b894110e5e3ee47a28185297616ec32486510ed252dc0c8831b01a606b487281ab04f200ec0678071135e211429f8e2681a7332405086510c9252eca168f450e5e034c180803b0946313c0d78c53019e01c44d78d39185a352a069c1351e72034a09acf391e4626ac74c84b11d2d04c6a168f450a56562c2af93ad0b6904be1ec83651e3d016e02d93030b7104b60de8e41037d028e05d8375078a520c051412b93860eac1db8a0a82430bcca138217064e09745874117878a07c4a41868101760ce4089c279094d042e1b289b282130ef40d2810880a301446ef8de10a7a3772084c2f10ad9041e1e282de819b0f6c06640fd944601ac51740f785e6392a078d0fb017632a2042c2e708ae0e6c87084f30abe48b42db40838b7601f6021807d00860bc428f848f01e203fc1d0929b0b1a3cf2021c0430d6616cc04280f701063054288945f095d021604280f78a3616cc398818b2156215c0df408590ba146c0418511010a13ec4f3805d13c9021617885210a3e03a4a2880838ece020c03ec07d0b71020eb0b870f05e215b40d281270742488407e839d2156192c2c6929b010a3cf4247406f844a2c3a021d5bf01ee041c17880430742020c39880b702120c0c109806e82131cc405b82f107423dec154820100df064c03741078086042207bc2e9008703f407b809f06ce0fd40214085810a122424091491f020c9a021c27f2272065c07b809f06ce010c178823910ba146c4e682c481ff06944ab8263065103de07b915681fb0bc407c80f12b0903de03e808301fe0bc4193827b01da03dc1cc828101f903de329864b039a03dc2af887d0b661ada07fc09f06ce194c325808328ae0dec13586b70b66027c1b3808328ae194c1bd826b073209ec14095d529d9020e041807d01fe05cc2dc408380f6020c03e82f10e621a7c35686a901fe05bc0748169065a144408588731f5a44fc083410b82d2020413d827f1c8e452489f8f850abd04261fa8f7a820f13942af40ff824e24b203ec2f100fa0ca40bb832d04c60c0a03ec17106060bc40b880ff00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x17c021801b07d22642021c3b70092017402f8017074a2804053804300ce028c0c589908147281c58d80a322b1029e024805d00be005c58d86f714020bc41d2807d010607b405383db218e25d40d280ff116224b416f886306be3cc435e405f80be0edc02e80fb145102de0038f9080bf005c02f818b00ba0edc4c6405f80ba0edc0338a0707b21c0ca9888b110c6017c05b80170e96019c8ac90c705020edc02e8a070e6a19a46db84dd0032287ca01861307fd017e458886311660e9405b80170e96019c8ac81e9218e0a0413683b700ba281c02f8a1b1f7e240c00c85c1280601541c38a22816f0edc02e83b513fd019e1db8017074a3f4c02e898c80bf005c1d29221016e0bdc1d083a5002e3f4c02e805f0a22192c1db8017074a3f4c1ed874b00ba012404f836700ce45847d480191832456c5aa80b921ae110c0748926816f1d2c00b8731074a144405b809f05e2431c8ac865d03d211542db800508c2049c07740b78a220edc02e8a0700be028e0f485b70d1a051a02ec05d002e0e9427683b5022a045c08780170a1e09ec1d281790316028c089899a80bb045c08780170a1e02dca0f805c816f005c2878019076a045c05b810f1f7e28dc2cc8596822f012427c8016822b005c05b9421021d02de02480b70a05044e3348fbf0b322b448b48fcb0a4626844d28209133902de05b8017074a3f4c1da899e816f005c1d2810f0e963f4c5c0817907b6143c39880b10042006456880b713b9043e00b83b501f629c4a0f89e681f7005c072c0072c2d029e03e822e81470f3c1ec924d132d017e1da8aa280ab063ca0e4049a986005a01ec1971701005e0a481210256017c02483ab074a044c11b8017007a028c00c816d00aa227c79080a71636254c2c78a86814f2ab42d18986807b0e941d5804900be04ac0908149022608dc00b803d014e079400c40a783e224c405d833904c22dfa02ac66922d22b0201ec1f112620d7c0f481ed091e03941f98ef5193e16cc33a80551de23bac6bd84af09be188c55a8ab123262af200bc09f030e07bc34080bb2906028c00b8ba1022e00f407d81250cb2518c0e081e92a9e045408783490e2a12bc69280a71b8908de1d5812b23760064090814900be07960b689791581044e08981e5025601240a4812100e600644bc816c83cb017c548411383ca01241d2892702920484095805f022608da114c1ef0d0202ec00b8228846f061caa341e580920e944938121025607941d2805f046e10040a48121030e0fcc73b8e2b0d5e16c4777423780920e944938149024204ac02f8113030e0fcc74e41138cea02ec28d811283cb07bc34080bb002e09e411485b3094d061e058850282db3fac281414980be0eac1ed8ac0824304841e7805f074a555c06641218256017c1d58ac10242446400c8979214d048602f83ab158204ac024911900b62adc4ba88b310ea048455d8d7f03ca184c30f819f157a22745564121875604ac024873500be2b041d2814902420c6a0a4c6f705de052448e8974829319d439786130c2a2af43488bf30e2654bc29885330c1208dc13e83910c09042e1f6801a80bf01241d583a500361d9c095805f0032042c0f4811907d643fc2dc8d4d157a15a4a13831b2b7e585c65686f502922abc5619117150d052633480490756166493186130c2a35fc6848ab10b3e2b1202fc12b00920e9434080bb04f20c6c039805e80c31d9c0b6810a80930eac1da899900c201fc37b82510cea0eac1da8049074a0524520943d237602ec28d8b7f02f2061c52195f507b6080c25385a31f6210947ea821911661cd49d28a4a8293018403f86f707560ed402487371fd501861d583b5009256fc5238999023223dc521909504c9017e3b386930cea02ec28d806111ea5634114841f00bd04760ea948c80cb1684032410b803601e41f641098a220212067c7ad115e0ebc31d90051e7d0306011927d0291014613983e10d1a1d3a00dc7671fb5001e08583e90e1e1c343b380070b7244c4067870b01060dd40228cad1e720c52003c10b07d21c3c3869185019e1c2c00385110a3e16bc22f801b00830ef403e401b86ea3ce4028400782160fa4387870d230a1d9c067870b000e071c084811d06ea16d465689771c220c52003c1ed02e6042c1f487570ece1c3c385870d0dba432411790c706ea16d400d8007230632b406089771c220102003c11d216e001a117cdb31f42172a08ec7670a22328c2da410b8e1e0474085837528c2442480d410b8e1e1c2c08e8f610dba0a44121828b0ece042c0418f391d4635c41648e5482171d9c085411d8ece047419e810b82161d7208ec7670dba0a44121828b0e1e1c2c8968daa821706a48954083877a020a067c70d0e1e1d9c14783e9023a1cb43ab870b0216263c33a80cf0cae3c6414c822f1abe3984a3a8e68845f27ac11789b2853355847b09596823b1cb4386870b0ece0a3c3ab83e90216263c33a8bb50cbe0472147c10b0e1e1c34121828f131e1d9c387870d22120dd42608ea285231d9c99f428f87ae26ca145d10b21820e8a085c10b0487062c3b38c4482171c3c38682431366042ca83404980922922144d0f9076e0b54836428386d23b1213ac6ff14b109a637b88a5116243d439c426584ca05bc5544265ab7e2b743b3811921fe2a9455e81e90b3e11142dc8cad1e09) (ReplayFast.packedGroup 6 0xbc1ba8007002605ec00b803d0782024458d805b139d00d6017837506d2001c009817b002e1c8c3a586f7007a0f04048800b00a63a442cc89ad05c60f6401a943902a215e4897400780ae001c4c6954313cd015e017817b131a43e444f8f21000e54fc4d4403582f60f6400b887900ba22bc3fc88150ef205447a0898c805f00bc009c013137d00be0bd8017077a000c2058147005e00d4126850f00be227c7908056805f0ef40bd80a7113e3c8400b802f0005014634480de806b159405780b713cd00bea9f8130802700bc0098035131a0dfc0bd8131019e27448dd80b1176500be0178502802701445d7801280a3279c01a898d02f6005c00183c5003e267a017c05102f615dc0178131003f0b9400b83d5003d01464cf8577005e004c01a898d22320bbc1c6810b113e05ec00b80510261042e0bd801721023ca44e5401386fe0fb400d801302f6005ca0a89e6802705240bd8997021626e41f380131365042e1bf810a829326c40bd8017282a00d44c683c50262000a022c271002e0b5414982031152205444f8f57071210241708ba8806b05243b3817b0cd600bc01a8045128a27420a4c9e72aa205ea0a3c17b002604c2097c3770e7504ae28591bb00b104a6a449565025104860f495a88107507c174808303ce08ba08fc5a30ea9040e1778102822f1d9c59041158d2a274a089c7671625043e3b38a9682031d9c53840ff8ece2be206cc1e901b101561de805481f71d9c112404f85fa013a07cc017049d004632d801081eb005c39c403789ee00da077c0f9122d037e18f950081bb52342db40d9831a077206bca4914e629743178a78815305c43bf408b811654a405440b78ece02da066c5e70375029e00b873a81471a5406284ee810f0f4c1ed821080b7166474840578ece58744f34035805e15dc01a8057002e000c0da805b09a2093202dc65111ea093202bc05b1a6e021c7868057006a000406e8017000606a40d98e011b9a4d640ae87930f5247aa02dc1b500b5021e01a85af0d7a184c5d68e2d02ea15a402b81e1005e005c00181b509a2028c5cd898d01b206cc04340a38dea1bdcb0b89ce80af00d4254805b014605d42d786bd036a2fdc0f684bd00ad028e01a802f0b6a14444e88fbf0302279a01ac1e1005e0b4c00b80030366028c00c85990e7e12446e6889f1152214440a8101081e056c1b480351e1a1c6478986b10b6900d60d98dcd006a107c2d781b51e263c245fb8d3708ea120c06f811f050e1e9c6128e668147005c001851b01ea07ac0da84d12bea0c847394087802e15dc4e786f700262b740438b991b9e09a48f2915080c31d9c1e0800280bf43e40214053805e005c3b389f300a62744345805f2816004c257405f8cd6029a029c69500a619ac33489910de22722029c02f0ece27cc37b801700bd00ee334801703e60e0a017c03b02f600bc03089d113ba014c03cc9e7000f006cb0b8079000e0fb2029c6690d1616940294061893e140a02dc0170005014e00b940a807705ecadf801313cd00be281849f0032274428d867329fa474ca08817f21ce25da009c013007600bc02989b107b22744a88868b0b46033c45780610ef2143c87c898c80a7005c50989b513aa1c0c3458053282a43ac4c880a3138100be08480130076005c4f189b116e222bc3bc8b8b049a1cea009c02f05ce004c4f1402f805e15dc00b805b13a21a2c2d18dc7049a143c07d405b819e2742009c013002e09d2009c02f00261bfc2e18577049a26fc287898d0cd6016c4e885a309260d7202dc02f0aee016a009c6850dfe17bc2bb837f07aa004c0ce80cd131a46ec12640cf8aee005c2d18dc7049a26fc1ea8b7d07ee033c44f898d133e42040c140cd8aee005c4e885a31b8e09344df89e307aa0fdc0678881131a060c4cf405b97160932017c50301de1c5400b872f2822016c295831b1f72067c4ad81850c92065407f813b019a00bc06b85e9042a08641be898d1ab619ac37b83cf1f923ba487540d79f0a33242e4402f8cba14ac397895b05f21c542f0802f04024c3c92e40cd8cba00a4016942f0bc21532017c6510a561cbc4ad80ff0aaa3c5c32e82f9005a1d2c30985e104020fcc06690c1045600bc44880d713ad03fe328865d0e2a159c2b08571212646847ec40fba81619ac4c640efa96e005c34683db0dee549487580a79322028e334850f1391019e9ad87150abe120c6d040618ea63ea400c4043808628a41bb80a70a06018400b8f29003226340f4851b2946005c39c862d01461bdc4c6801706ee420479487391b7624ec31a83db2a722d7445988b11f1e210c431871b0c26006428d90750dee563450d89ff144a168c03385130a92287a051c01706ee1ce46db8661131a144437b80a3093a563422083db2a722d7c5ae88b1143e27fc431806680c3029c281898d03d2005c50380ef0a2201842db87390ad218b409740ef81de286c28d8a07131a07a42d194a3226903be50d8fbf0031029e4c694910dee005c34683db21d6028e334801880cf07a41ff90ef0b6d01864548815114a218c503836522aa0f64a12405f8e6e1ce2021c98d008604643b395bf2a2a2dd450381e911ee16e42b481a10032283484a8a0880bb22a445b8f3e809305cc030404382de010cb0789908087264450388e511ce089c1218a0e802f0edc00b804900ba)) (q (ReplayFast.packedGroup 6 0x694335894507a601140288127036603d40ba810d0d221c4c2888ebb0b6d06963358119128a0f4c08680510a22021407a41a1878a067e37b819d8d1a1914021419b878a0e940c180430cd629820cbd35708ce3caa0c8c4c51e5106367e98006830f527400341858a3619cc35a95c9017648220b2c577049206c209bc165026d03ee503916503ed018e016818500e6015c0c482ef071a09540c38031015603ec254850303460f540318bbf1165018e37b850322c2580c003825f0b42066403181b0831302ac0464187830a00b402b8073015603ec1e2838d04aa199437f81a30c2a0f5448e8fc680e700640398006830b01740168185003202ac02b83c5011a24c40f883030b75061602b83c500e608a2054c6a10dcd006e00d80a880c3006c03040878036021a06bc01b01ad060e00d8b1a82cb006c0b2414d80360532046c01b0119060600d827680d7006c035417f803624aa03fc01b00fd05ee00d8b6882eb006c4c3417380360ada0b7c01b1729059e00d8a9a82c7006ca34415f80362a220aec01b048d056e00d896a82b3006c564415780362cc20a8c01b14e9052600d8ab4828f006c54c4137803629e209ac01b165504c600d8224825b006c532412980362b52091c01b165d047e00d8a708233006c560410d80362be2085c01b162503d600d8b2481db006c1f740e59be656f46e640df86020162028cf8f02be014206ec0dd03bd0366090800681ab120c2ba85110d2a4e5428891bb093a585479d946f2a25033e07d81992be206c2065c6470c9e1ad205ed0e7070a146426a40b7896e006205ac3c5126102c631c863f05ca0e9c1ea8e0b071102a6122820f28620872041c2e5074e00b428185a3085501060208082814f4eac003409d87aa025e1388162812b0e9c00b80570345024e003808b84a2062c04a81e901160f3c0ee408b84a23f4c0458095002e024c04b81ad1fa222c43fe870303d2062ca1b9170812b022c12880bf012a001c7e9818b037a0274169946f015a46f4960957d04da04a41e78093012e059c7e8409d84a2022c04a8007013a4b04056409d831606f404e80ad237a1424abe927916a90276061818b013a048c0868447003a0e842db847d0b990276061818b2442013405691bd0a1255f42db8653015213c204bc01703f60ecc1064095838e07a4b02809b16cd024e00b8a07076607f2045c0e504a101b637d95e480c3010c106404b8df61c6c86880f4805b017401680499e5a001a016c02d00720c6c0128049278e56e400340498636009401680390b6e001c0c6804b03b100b6024800700720c6c01285b7005a0364025d2fb019500b6003949f0db61cbc02485b70daa055c1c5831b005a00e49a5818d0b26194478b865d0c921ba4a4881d506a208040258061037e4bec04a406183fe084c10d8323253a098a025c217025a0abc0664049809205ac9f44049800e00e40cd85b9004a4f1c06c800703a2164c32e85910dd249c40cd802918161d9c012804906a204dc100804b1f160c8c07b8302809706ec0de82af29d501261f78cd506360094a658197297a01b201cd56b000d00be8289584804f02ec0dd40238d962f045688018803756fc0038767032207a42dd8135000e1d9cadf81e92b32008c00387672b7e006c0f481bb03a616ec0e18027078a585c36e832b01da30bc1f58fad060207443858119032232b4017804b19e900be624802f1c3a374470c8cdf1b4d00be0f187c70f4e378c4a78db8804f001c3b38b752b7e006c0f48023037606240e981d10b76147c29081912c2e1c2c36788f702320fac1e780490d261cb43ff8139038607fc1428c49037605e46568cc5047e022c0138419087e018401785d1185e00fc30981e30f8e40b43eb8039124634046148d568117080c151957b0c2600e66108a8520ce2af2013cc4922364a74abd808b004e056401c408b9c3a374467b8d491c32369c7178be4807336b46188027160e576c66e402781aa078c3e3902d011633ac6788d111a3222e468d4023800e1d9c5ba95bf003607a42dd85212c2e1c2c08c8191195a1b7447b83eb00921a4c39692c12b32008c04981d1035e312419487ff013a025c09c8c39137a1ac41ef8039014e35947478e8d01aa009a053c139002e02861d381a28073320c01c8c7e813b018461c409386a606f484c82b08047024c05e802306a500be030802f2af607fc0e14079853a07fa02dc05b278e026c439406180c207fc5a34061853a22140e1405d83d2001a02dc09d09ce4f1a02bc057283e001a02bc0572a06001a02bc05700ba00f4a6b80b50dba016c1e7900f0495016e34687ff0dee3e9c45887fd10c61c7430981c5035a016c88294fb04a5016e0e281ad220a252c1159471036d015e02e94cb00b605b444f8f2100ae25d202ec225078209ec02d94cb1636166401a87ff06ea005c748405b8122006202bc3cf201e001a01ec27b006b5124003402faade1af4abd8e4e8027062c003c02f133e001c33a801304f61cc4017817b002e00d417b8643012245bc1e78369007a1a54288840300f250e420482d305761ae410c86130216014e8688bbc807b00d402b8007002600f40bd805305ee43240bc916f079e27444f38369002e1bdc2d1960701421a2c08f80e11c8a2d742928a4e80af004c17b94b9000d00d6003801302f6005c030803506d2) (ReplayFast.packedGroup 6 0x630985f9000201240c183010302184c30f801b112a1de402f80f500ae1be414d8118803757cc37c80f4800300b401c80210c260004098801b04761a2c06940018042000405781e9007200f41b480170c260c045de8191003e225400c87790a36563c02f90810d5e024405d84d3158900f601080af03d200e4180813500fa184c30f81570df205f400c81132b1d000600b80390c2600041b4806f02250006180800103d64cf414140018072184c180958f0032000435885bd0ad2022a000ce3d000242fc0708375267a05a419881331be900e6003803901fa00e401080530d6200040f4802d003214dc30983010b724da4845803d0035014e01c853728b100e601c802d00560064309803d8df605f201cc613005a00ac01c850f00da143c016808f005500e6016802b0a6e0084309830100721bec029803d00c1014e03f86af0d5a1a7430980f10176135405e84d3084a4f4c9b68c3d1e2e05fa01cc053005a00ac35786ad0d3a14dc0108613060200e407880bb1fbe135405e84d3074a10949e9936d187a3c5c3ff816700dd00e601c802a80a700b401586ad0c26197487d808f0073184c02180531e81008601c8019004214dc1808096811f018437d803d9e8228c445240398042184c01e80391fd60eb44524039804200f4309803903061c040be406d8e020672001c30109ba01fc001403d8042184c098870100da57ca010c03d011e00e401080d8811f0c0404780190ce651cc7f980b90146114c5c581e929c64d9c2b984bc8147006404bc12b0d5e19cc7f984850a221a548568f3b082e544c21d408f807a184c00b83010ffe19a439c8191114a218c0be940d02e604240a3403d807a1abc06c40558b32060a01ec03d00aa061c04786290c4e123c01c802b0d4a144430981130dee05f400c8ff301aa16da047c0390056184c003949d2c2a00640b688a510c62ef408540558a2236cc01a403d807a0c0402c80070d4a144434a861303d201547f99615066616dc25e857301a9015601c8019011e042402a403d8a221a54309803d288a46ec0478109007200f48dd80190c26015602a816d113e3c84055809707b63f1c5d98abc812f03d437c817c811f00e402a801902da22944318bbd0225022e334832e810b095c1d381f880fb01ac0914073a96237ca037c4cb1c8a2254316925880c72a3401540478ce65634a24818b07ca09fc0eb813d072900ae02a80570262001437b804703f207d4015952c808f04c437b802100aa0f6c02b8005000e5124a4e804504da1a34a9c88b311623e3c421886300c602fc16782d1200e0b6416b804703ee08140e68f271e1616842b5820a80c70f940c5877a80130da409886f7046a08c41ed868d1e1654e45ae8161116222dc431881500122ef202ac1a3000a06b438b813080430084046405182620b3411c4021800e008400c8057000a1ffc09881e907b60114028805503f2550c0fa405582621a342d1849100aa0b5413788a30cda102440a864080ab04c40fb81cb16ba1444a51405182621a340028057008a0f6c0c587ff06ea05748b087f311620b5475f8c6d1bf607d42bf80fa808b0e9404540218a36001c0f485b702620f6c00287ff0ad204c43468f1e801311dca7840058a06008402280050012018c0d18273034e04c4346808f026100de2d1849312c5008602280050012007405383bd05e219cc28d958d00c6001c0f482e900aa09fc1ca8afb00de03cc43b401d80c6027c098815d003212440d386f70d1a54c4336841d04de22cc0a28865045606dc2e094f30371002602283db02610016003801d008a455c0438021000a04c477885a3033100160f4813f0a6e027c26b86950a22327c7758e2b01ba16dc07180a305e60024002849519923b9c7718413032d007600383cf004214dc0f4804502620074346805101da00dc19881430b46124c1468e391be220dc271813280a307a41de818b00aa01f405692c104420d4c2db4037808a04c437b953911660f3c07682ef047a02a41c68073177e072200ec1e90d2a144404285b7023a15c42b9801d0316074c0768715006d00760ec8051018603141de801d01da1c5408180e904b208cc20a8125098d01460de81bf024a039c051821301ee097413382f304d621dc1004021800e07a4022813100a2025c0de8179004206c204bc131078a0ef40d38097034502a6098868d0396041411e4051808a001c09381e9026206c4067868d0d2a144486e85b7091a441c2ba4045800e011402880450336060a028c19f030501160228051002e02a40318061233a22a440a80c929f2043a064d19d0cd60bbc9d5811904e20f4c06440a980a2011404f873b114a227c4318f57015215a408b82ef27560cc40f48e210b5a3b54071811902f60f4ca528ecb260e04746f2417b9db616b476a8c8d01fe058c26c80051da1045e8aa810e815301440f48045034202a40ba807d0b6d02a639d889f10a203fc7fd81130926229c00581e905de24c49d5888f0286148c37087ed0b1601840bc867503e20e34a8e817b0606045c05482b8834307a428885b680a30144021819b802e018c0974051850a0c0400b868d00861b0c1ed866b00a2229c39c4051803209bc33582d50fd63e3c77c82972096401c052938f09a21e4c24687d90eea4c02022c19b077a068408c83bd078a01841d2919d114e))) (q (q (ReplayFast.packedGroup 6 0x2c33a8001005a00ac82b80570b460112006c02d0016015c33a8001001a00ac11690570012168c11e400d8006006401680aa8013002c02b80090dee2222005c301001601640168301001a000ca378ff90016000400f86511ce6130c14a926900320da40aa401f801a003c0058001003e172c01a401f8602000ca378ff90e62003c000851b0a421a8c35580ef0032546c429862506d205540188ec71caa2d4cae3400d8016003c000929b0069002e016800b000600ac18081ff003e166400c800d001e146c010800703d2512402392c124290086005800300560c040ff801f0b320064006800f1b6e36ec0c088a7113e1fac79080350006166400c851b000209b490a8877014a0b4c37b82972c06286a006c30103fe003c39880010dca374ca39839304fe00bc9f885f704b600349c98b548017003c0c6802b0042010c015815d1e82227c7ab800b02320094920400b80163d04453866b00061a3413788650af6556a010c02b003f060c0218f41113e3c8401189748007001c00f80290072000c010813103d2563c00c866900ed008601681830602003c03581e92b1e050c03380010252016433785e92ab22dcc10f956d24ae1dfc6044003805200e409880031c060562001c029060200e403f8131000e00b40c1801f03d20004ac780190cd237e401086950a221af40658e7300f2000a010c039005200840984029803e001c0078001006600a400f803b007e001c02480450106068a024c1e9001e000434a851125064c4482b82f5255a1af406585cb0ad20654a84867509422d6c02884230a9e0bea022d55f047900fe097803b802e001c00783a51fa60282014c01f000e00b4007800106021c0401483a51fa6094433a90570076149401f80872a5603e201fc007005a0c0400783a51fa6137401dc017010a08b2014c02d007200ec0118029007b557c116403b8b4200e400f8001007619d482b80652be21a3411e80b121b900ee01c801f01bd00e600f8007001e0004019d44907ca062c090929b23ce1dea00fc03907b6001c016802b003e018433580390602011439d88a9102a229443188a70fd6003ca8082d506d23be4019840f040e036c0ad803b004a5274089403b8df63c9c3cb83408073001c016802b0602007c022873b1152205401c807500c100e6003802d00560c0400f8045005325e439d402387b6060a00fc057003e008c012c3d30231008e1ed801f80ae00b40158001003e1a5428891bb279e006416990a712f2009200fc057005a00ac000801f0a3643ec73682d3002e008a012c02d00560c0403f80238e7622a440a95f6804301dc0a4401f805a00ac00c90a7113e3c844ba80ff002700ec08c40118a361aac3518852801f003c1e7801106021ffc02e80ed005a16ec01580570512010a007c01106021ffc1ba800f0046004c010800703d2062c0af8e9d1d3e3a646b3801f1f3e06bc5b04013801e0c040098025000d004e011800f0026004418087ff06ea0004960815f1baa3a7474c80b71a19008e00780110602008c07595270602004400780231ea200960f4944a804700843ff8375000e07a40c581df0b6e32f422c816b0ae20aac16d817503fe14ec00f40218ef6001a00fc7ff06ea3a7c74c8d671d16137c07c400f80220c043ff83750002135c34a801f001e192c32d865d10ee4a1c37581cf038e062c0af8ea11d32376c70b847502a6038c3e7400f803e004418087ff06ea0004010800f28e600640af95a2801f000418083750ffe004400f8021035e003c8dd86e504a2316a007c01f035606bc34a801106020dd4000802309420a940af800e80471a549eb93cf2379008634a873100ae1b9400c8021029612848de93d680431cc4372818f0d2a0084026927b035231042db40218dca1a5427886550cde02ca00fc69500220c043ff8375003e1cc402b858900420e7c1d186e505fe013c00c804d0cde461c27880b3237a052a010c01f0002004434a865d050221dc278928701d6031c0f481db0bd616da00fc6950022000400f864b0cb6197443b84f1250e026c37581e903b616dc0b59107022200a40c9401f805a0c043ff837502be3a7463086e503120062008c0110a2224dc18083750ffe004402e801f035e146c7278057000e00b401081d102be3a8c74580170055008602b80ed03bd007e01680110a36006418087ff06ea007c76080070316062200fc0070a360064016802b0cd21acc00883010ffe0dd40c580170e72007c4548cfd183e20542cc814d0811007e016802b002205e4180851b0316008c00c86690b5a05743ff837500021ce445287f7061a0c2c08d8203038605bc0af8e171d3e3a6c5e18c5d0a72293a008c05d00220084003830101990046010800700ba007c28883010ffe0dd40008039007a16e40ec84591f16155c9cf80ed0a42146c0de80110e62015c26194eb0db20094120803f1ae237f47628eb11a4e138470a403d8072001c02e851b007a015ca758049018205ac2dc4049800e017401081d8807b03b400f4039803e03b428d873100ae215a010c511258200e402e81bb000e007c0ea83010ffe0dd401085b91bfa387c6f18d1d0bda14dc5ab40218042007a01cc01f0a36006418087ff06ea053c010c02101d9007e02e801e80431444398805a803f0c04288944b000d006e29285848003184c00085f90261) (ReplayFast.packedGroup 4 0x17c4528863001e184c00a89150e36012c09186f9174a055a007c3c5000a05c40b5807b0102002eae480190156002c08386bc801b000408f80090ad21bdc0068019001e010c0318b9b0c260612007c001001a0064004801702e215cc0f580572376009c0bc83db01ae050401b8a5a801b1bdc00b87371e51002e00085ad00e63732004c1eb0012005c00685bf00323ca444f8f212a7e00040058009002e07ac00685bf00323ca44538835005a16f428884fd0006060c0969095277a05442128715027604dca8f8c0917490036000800b0012005c00680191e52227c790953f0201003628d81eb0b6d0026000800b0359000e0048003001707ac01680050b71002600081390002015c08f86f72a720004457877900be06b2001c0010ad2000c08f87ff0dee579a001c003005a0012001c003074a05c40bb89d902d607ac2dd851b005a000400c8189011a140c0ba859501c9000e0b8817703d6020461c89270652026437182f3038606f41528011086500061808001074a024c04a800180160004001851b21f639b416e805d0b6e02ec68782db02d60c0400784d5092e0f74151938d01120f3c2b482230016000c000851b21f639b4169805729420462001c02d0006006400480550261002600c800d001219a40344009805a002c02b8009007a)) (q (ReplayFast.packedGroup 3 0x2401594590032059409881ad036201042d081a307aa45844578fbd003a40d2004c0010006002400c851b28b2001408f8a6700c6168402180570176291426a88cb14d610d416d84d28013000400b80030156002c26e8fbf14ce2bbc00380050011002e00080ab0e7e227c4288491023e042c002801b000e058c004c1e90a224a0c08a857480070034004817102ee2764001800b0262068c04e81a6800700040058003016a06b2006c001035a002e016800902e205ac2b48003066201ec040800d126200141e28043001e1bdc5cd86130015003e0068003126200241778331078a010c33581771712027c0b885730ad2) (q (ReplayFast.packedGroup 2 0x7a4ac7813107b6140c0cc801d0b463c42002c00703d2000c01585ba8007002c0038003000a002402081e92b1e0064009810c8017001c0018005024100260008003023d001600080050201000e004800703d2000c00580190a36563c2db857100c6010c05d82db09a60342005c0ab00e100262818001000e) (ReplayFast.packedGroup 0 0x5a000400181ad000a001c001802b0a22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31112 : (runProg 6 (evenMask 217) (s31112,get4 s31112 0) p31112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h58 h60 h64 h78 h87 h96 h106 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31112 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z5080,Z859,Z859⟩,⟨(R u32 Z1618 32),(R Z6338 u111 111),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2648,(R (R Z7394 u64 64) u110 110),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z171 68),Z3803,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z5417,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),Z6545,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),(R Z7677 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4273 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z5727,Z1288,Z1288⟩,⟨(R Z2052 u48 48),Z6807,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3011 57),(R Z7822 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4706,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1450,Z6074,Z1450,Z1450⟩,⟨Z2308,Z7009,Z2308,Z2308⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R (R Z5149 u42 42) u106 106),Z908,Z908⟩,⟨(R u65 Z1703 65),(R Z6398 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2696,(R Z7449 u110 110),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1110,Z5498,Z1110,Z1110⟩,⟨(R u117 Z1913 117),Z6594,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2894 120),Z7703,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4368,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1330,(R (R Z5778 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z6847 u64 64),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨Z641,(R Z4943 u15 15),Z641,Z641⟩,⟨Z1498,Z6142,Z1498,Z1498⟩,⟨Z2413,Z7038,Z2413,Z2413⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u87 87),Z5328,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1765,Z6454,Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z7501,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4064 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u23 Z1134 23),(R (R Z5550 u42 42) u106 106),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1951,(R Z6662 u111 111),Z1951,Z1951⟩,⟨(R u57 Z2919 57),(R (R Z7729 u64 64) u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z535,Z4490,Z535,Z535⟩,⟨Z1368,Z5862,Z1368,Z1368⟩,⟨Z2196,(R Z6914 u111 111),Z2196,Z2196⟩,(R Z3205 u110 110)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4971 u15 15),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1534 78),Z6206,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7139,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3754,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z5368,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,Z6500,Z1817,Z1817⟩,⟨Z2753,(R Z7617 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4150 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5666 u42 42) u106 106),Z1235,Z1235⟩,⟨Z1995,Z6726,Z1995,Z1995⟩,⟨(R u121 Z2940 121),(R Z7768 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4572 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1395 32),Z6002,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2238 u111 111),(R Z6978 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3263 u111 111)⟩,⟨⟨Z758,(R (R (R Z5015 u15 15) u42 42) u106 106),Z758,Z758⟩,⟨(R u23 Z1568 23),Z6274,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2601,(R Z7245 u111 111),Z2601,Z2601⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,Z5104,Z879,Z879⟩,⟨(R (R u32 Z1628 32) u64 64),Z6354,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2660,Z7412,Z2660,Z2660⟩⟩,⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1087,Z5430,Z1087,Z1087⟩,⟨(R u68 Z1863 68),(R Z6553 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7687 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4280,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z5752,Z1305,Z1305⟩,⟨(R u112 Z2058 112),(R Z6825 u110 110),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3015 57),(R (R Z7839 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4905 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1469,(R Z6090 u111 111),Z1469,Z1469⟩,⟨Z2319,Z7020,Z2319,Z2319⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5156 u42 42) u106 106),Z915,Z915⟩,⟨Z1724,Z6410,Z1724,Z1724⟩,⟨(R u120 Z2705 120),Z7455,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3879,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1116,Z5524,Z1116,Z1116⟩,⟨Z1924,(R Z6614 u110 110),Z1924,Z1924⟩,⟨(R u120 Z2899 120),(R Z7711 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4384 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,Z5794,Z1337,Z1337⟩,⟨(R u57 Z2102 57),Z6863,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z681 78),(R Z4951 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1502 32),(R Z6158 u111 111),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2425 u15 15) u48 48),Z7072,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z5332,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z6470,Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R Z7521 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z329,(R Z4080 u15 15),Z329,Z329⟩,⟨(R u23 Z1146 23),Z5558,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1963,(R Z6678 u111 111),Z1963,Z1963⟩,⟨(R u57 Z2927 57),Z7735,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z543,Z4524,Z543,Z543⟩,⟨Z1374,Z5958,Z1374,Z1374⟩,⟨Z2210,Z6935,Z2210,Z2210⟩,(R Z3209 u110 110)⟩,⟨⟨Z734,(R Z4994 u15 15),Z734,Z734⟩,⟨(R u78 Z1545 78),(R Z6222 u111 111),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7158,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3776,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R (R Z5374 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),Z6514,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),(R (R Z7631 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4160,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),Z5675,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2009,Z6734,Z2009,Z2009⟩,⟨(R u121 Z2944 121),(R Z7779 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4586 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z6018 u111 111),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2242,Z6985,Z2242,Z2242⟩,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5021 u15 15),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1595,Z6294,Z1595,Z1595⟩,⟨Z2609,(R Z7261 u110 110),Z2609,Z2609⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z888,Z5113,Z888,Z888⟩,⟨Z1659,Z6366,Z1659,Z1659⟩,⟨Z2665,(R Z7431 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1097,(R (R Z5467 u42 42) u106 106),Z1097,Z1097⟩,⟨(R u53 Z1879 53),Z6561,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7693 u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R (R Z5759 u42 42) u106 106),Z1316,Z1316⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6832,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z3039 121),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4913 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1473,Z6106,Z1473,Z1473⟩,⟨(R (R Z2344 u110 110) u111 111),Z7025,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z941,Z5182,Z941,Z941⟩,⟨(R Z1738 u42 42),Z6426,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2723 53),Z7466,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3883,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1122,Z5536,Z1122,Z1122⟩,⟨Z1935,Z6630,Z1935,Z1935⟩,⟨(R u120 Z2904 120),(R Z7717 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z517,Z4414,Z517,Z517⟩,⟨Z1341,Z5810,Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6872,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4956 u15 15) u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,Z6174,Z1509,Z1509⟩,⟨(R u112 Z2499 112),(R Z7117 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),Z5352,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1799,Z6486,Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z7574 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,(R Z4089 u15 15),Z334,Z334⟩,⟨(R u23 Z1155 23),Z5572,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1974 u110 110),(R (R Z6698 u64 64) u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2931 121),(R Z7750 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4556 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,Z5974,Z1384,Z1384⟩,⟨Z2219,(R Z6945 u64 64),Z2219,Z2219⟩,(R Z3234 u64 64)⟩,⟨⟨Z743,(R (R (R Z5002 u15 15) u42 42) u106 106),Z743,Z743⟩,⟨(R u32 Z1554 32),Z6242,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2560,Z7191,Z2560,Z2560⟩,Z3477⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R Z5381 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),Z6526,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7642 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4182,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R Z5709 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2024 u111 111),Z6753,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2981 121),(R (R Z7791 u110 110) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4618,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1423,Z6034,Z1423,Z1423⟩,⟨(R u112 Z2273 112),(R Z6991 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3321⟩,⟨⟨(R u1 Z814 1),(R Z5034 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u96 96),Z6309,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2618,(R (R Z7287 u110 110) u111 111),Z2618,Z2618⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3621,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5137,Z897,Z897⟩,⟨(R u65 Z1692 65),Z6382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u60 Z2680 60),Z7437,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1102,Z5480,Z1102,Z1102⟩,⟨(R u117 Z1905 117),(R Z6568 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2844 117),Z7699,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z436,Z4314,Z436,Z436⟩,⟨Z1325,(R (R Z5766 u42 42) u106 106),Z1325,Z1325⟩,⟨(R u120 Z2068 120),(R Z6836 u111 111),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z3072 60)⟩,⟨⟨Z637,(R Z4938 u15 15),Z637,Z637⟩,⟨Z1487,Z6122,Z1487,Z1487⟩,⟨Z2356,(R (R Z7033 u64 64) u110 110),Z2356,Z2356⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z5317 u42 42) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1761,Z6442,Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R (R Z7483 u110 110) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3903,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1126,(R (R Z5543 u42 42) u106 106),Z1126,Z1126⟩,⟨Z1942,Z6646,Z1942,Z1942⟩,⟨(R u120 Z2908 120),(R Z7722 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z526,Z4420,Z526,Z526⟩,⟨Z1363,Z5831,Z1363,Z1363⟩,⟨Z2190,Z6892,Z2190,Z2190⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u78 Z699 78),(R Z4965 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1518,Z6190,Z1518,Z1518⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z7127 u64 64),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3743,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),Z5362,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z6494,Z1813,Z1813⟩,⟨(R u117 Z2749 117),(R Z7596 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4116 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z5653 u42 42) u106 106),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1982,Z6716,Z1982,Z1982⟩,⟨(R u121 Z2936 121),(R Z7762 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4567 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,Z5989,Z1390,Z1390⟩,⟨Z2230,Z6964,Z2230,Z2230⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z753 u111 111),(R Z5010 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1560 32),Z6258,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2582 u58 58),Z7238,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3797,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),Z5396,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z6537,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2785 117),(R Z7659 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4188,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),(R (R Z5716 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2028 u111 111),Z6784,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7801,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z599,Z4674,Z599,Z599⟩,⟨(R Z1444 u124 124),Z6061,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2296,Z7003,Z2296,Z2296⟩,Z3331⟩,⟨⟨(R u65 Z840 65),Z5074,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1611 32),Z6322,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,Z7344,Z2635,Z2635⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z5086,Z864,Z864⟩,⟨(R u32 Z1620 32),Z6342,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2649,Z7400,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z172 68),Z3806,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1070 u87 87),Z5420,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1859 68),Z6546,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z7681 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4274 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,Z5730,Z1299,Z1299⟩,⟨(R Z2053 u56 56),Z6812,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3012 57),(R (R Z7829 u64 64) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4708,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1453,Z6078,Z1453,Z1453⟩,⟨Z2310,Z7014,Z2310,Z2310⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,(R (R Z5151 u42 42) u106 106),Z911,Z911⟩,⟨Z1706,Z6402,Z1706,Z1706⟩,⟨(R u120 Z2698 120),(R Z7450 u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z225,Z3875,Z225,Z225⟩,⟨Z1113,Z5502,Z1113,Z1113⟩,⟨(R u117 Z1914 117),Z6602,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2895 120),(R Z7704 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z467 78),Z4374,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1331,(R (R Z5781 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2083,(R Z6852 u110 110),Z2083,Z2083⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z651,(R Z4944 u15 15),Z651,Z651⟩,⟨Z1499,Z6146,Z1499,Z1499⟩,⟨Z2415,Z7042,Z2415,Z2415⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z5329,Z970,Z970⟩,⟨Z1771,Z6458,Z1771,Z1771⟩,⟨(R u117 Z2737 117),(R Z7511 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z316,(R Z4066 u15 15),Z316,Z316⟩,⟨(R u23 Z1135 23),Z5551,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,⟨(R u57 Z2920 57),(R Z7730 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z538,Z4512,Z538,Z538⟩,⟨Z1370,Z5868,Z1370,Z1370⟩,⟨Z2198,(R Z6916 u64 64),Z2198,Z2198⟩,Z3206⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4977 u15 15),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u78 Z1536 78),Z6210,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7141 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z5371,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,⟨(R u53 Z2758 53),(R Z7620 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4156,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R (R Z5667 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2001,(R Z6728 u111 111),Z2001,Z2001⟩,⟨(R u121 Z2941 121),(R Z7772 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4582 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u60 Z1398 60),Z6006,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2239,(R Z6981 u64 64),Z2239,Z2239⟩,(R u120 Z3292 120)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z5016 u15 15) u42 42) u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u23 Z1571 23),(R Z6278 u110 110),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2602,(R Z7247 u64 64),Z2602,Z2602⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R Z5105 u42 42) u106 106),Z882,Z882⟩,⟨(R (R u32 Z1629 32) u64 64),Z6358,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2661,(R Z7422 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,(R (R Z5444 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u68 Z1864 68),(R Z6554 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z7688,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4284,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1310 u58 58),(R (R Z5753 u42 42) u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u120 Z2059 120),(R Z6828 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3036 121),(R (R Z7841 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4907 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1470,(R Z6098 u64 64),Z1470,Z1470⟩,⟨Z2320,(R Z7021 u64 64),Z2320,Z2320⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5163,Z917,Z917⟩,⟨(R Z1734 u42 42),Z6414,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2716 u124 124),(R Z7457 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1117,Z5531,Z1117,Z1117⟩,⟨Z1926,(R Z6618 u111 111),Z1926,Z1926⟩,⟨(R u120 Z2901 120),Z7712,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z493,Z4390,Z493,Z493⟩,⟨Z1338,Z5795,Z1338,Z1338⟩,⟨(R u121 Z2121 121),Z6864,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z683 78),(R Z4952 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1504 32),Z6162,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7084,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z5334,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z6474,Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z7522,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z330 u87 87),(R (R (R Z4082 u15 15) u42 42) u106 106),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1147 23),Z5560,(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R Z1971 u110 110),Z6682,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2928 57),(R Z7737 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z544,Z4536,Z544,Z544⟩,⟨Z1375,Z5962,Z1375,Z1375⟩,⟨Z2212,Z6937,Z2212,Z2212⟩,Z3211⟩,⟨⟨Z736,(R Z4996 u15 15),Z736,Z736⟩,⟨(R u78 Z1546 78),Z6226,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7161,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R Z5376 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R Z6518 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2762 53),Z7635,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4166,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),Z5696,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2010,Z6737,Z2010,Z2010⟩,⟨(R u121 Z2945 121),(R Z7783 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4587 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z6022,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u60 Z2250 60),Z6986,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3317⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5024 u15 15),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1598,Z6298,Z1598,Z1598⟩,⟨Z2610,(R Z7262 u111 111),Z2610,Z2610⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z892,Z5114,Z892,Z892⟩,⟨(R u1 Z1663 1),Z6370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z7433 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1098,(R (R Z5468 u42 42) u106 106),Z1098,Z1098⟩,⟨(R u53 Z1885 53),Z6562,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7694 u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4308,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R (R Z5760 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u112 Z2065 112),Z6833,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3040 121),(R (R Z7851 u64 64) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4919 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1475,Z6110,Z1475,Z1475⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7026 u64 64),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,Z5186,Z945,Z945⟩,⟨Z1744,Z6430,Z1744,Z1744⟩,⟨(R u53 Z2724 53),(R Z7471 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3884,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1123,Z5540,Z1123,Z1123⟩,⟨Z1937,Z6634,Z1937,Z1937⟩,⟨(R u120 Z2905 120),Z7718,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z518 u15 15),Z4415,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1344,Z5816,Z1344,Z1344⟩,⟨(R u121 Z2128 121),(R Z6873 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3158⟩,⟨⟨(R u78 Z690 78),(R Z4957 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1511 32),Z6178,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2500 112),Z7119,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R (R Z5353 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1802,(R Z6490 u64 64),Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R Z7577 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4091 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z5575,Z1182,Z1182⟩,⟨(R Z1975 u110 110),(R Z6702 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2932 121),(R Z7753 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4558 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1386,Z5978,Z1386,Z1386⟩,⟨Z2223,Z6948,Z2223,Z2223⟩,(R Z3235 u64 64)⟩,⟨⟨Z745,(R Z5003 u15 15),Z745,Z745⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6246,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2573,Z7204,Z2573,Z2573⟩,Z3483⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5382,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u4 Z1836 4),(R Z6530 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7649 u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4184,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R (R Z5711 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2025 u111 111),(R Z6761 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7792 u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4644,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1441 u96 96),Z6042,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2275 112),Z6992,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨(R u1 Z817 1),(R Z5035 u15 15),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1603 u87 87) u96 96),Z6310,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2621,(R (R Z7289 u64 64) u110 110),Z2621,Z2621⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3627,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,(R (R Z5138 u42 42) u106 106),Z899,Z899⟩,⟨(R u65 Z1694 65),(R Z6386 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u60 Z2681 60),(R Z7440 u110 110),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1103,Z5482,Z1103,Z1103⟩,⟨(R u117 Z1907 117),Z6570,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),Z7700,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R (R Z4330 u42 42) u106 106),Z440,Z440⟩,⟨Z1326,(R (R Z5767 u42 42) u106 106),Z1326,Z1326⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6837,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z638,(R Z4940 u15 15),Z638,Z638⟩,⟨Z1495,Z6126,Z1495,Z1495⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7034 u111 111),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),Z5318,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1762 u106 106),(R Z6446 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z3934 u42 42) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1127,(R (R Z5545 u42 42) u106 106),Z1127,Z1127⟩,⟨Z1945,(R Z6650 u64 64),Z1945,Z1945⟩,⟨(R u120 Z2909 120),(R Z7724 u111 111),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z529,(R (R Z4474 u42 42) u106 106),Z529,Z529⟩,⟨Z1364,Z5837,Z1364,Z1364⟩,⟨Z2193,Z6895,Z2193,Z2193⟩,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4967 u15 15),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1531,Z6193,Z1531,Z1531⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),Z7128,(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3749,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R Z5363 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,Z6496,Z1814,Z1814⟩,⟨(R u117 Z2750 117),(R Z7601 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4126,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1221 120),Z5655,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1984,Z6719,Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R (R Z7763 u110 110) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4568 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,Z5990,Z1391,Z1391⟩,⟨Z2235,(R Z6967 u110 110),Z2235,Z2235⟩,Z3259⟩,⟨⟨(R Z754 u111 111),(R Z5011 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z6262,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R Z2585 u58 58),Z7239,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),Z5403,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z6538,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),(R Z7663 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z387,Z4254,Z387,Z387⟩,⟨(R u121 Z1277 121),Z5719,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2029 u111 111),Z6787,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7807 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z618,Z4690,Z618,Z618⟩,⟨(R (R Z1445 u96 96) u124 124),Z6062,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2297,(R Z7005 u110 110),Z2297,Z2297⟩,Z3335⟩,⟨⟨(R u65 Z845 65),Z5076,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1612 32),Z6326,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,(R Z7350 u111 111),Z2639,Z2639⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z5087,Z873,Z873⟩,⟨(R u32 Z1623 32),(R Z6346 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2658,Z7401,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3809,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,(R (R Z5421 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1860 68),Z6549,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4275 u42 42) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1300,Z5741,Z1300,Z1300⟩,⟨(R (R Z2055 u48 48) u56 56),Z6818,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3013 57),(R (R Z7831 u64 64) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4730,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1455,Z6082,Z1455,Z1455⟩,⟨Z2316,(R Z7015 u64 64),Z2316,Z2316⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z913,(R (R Z5152 u42 42) u106 106),Z913,Z913⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨(R u120 Z2699 120),(R Z7452 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z228,Z3876,Z228,Z228⟩,⟨Z1114,Z5521,Z1114,Z1114⟩,⟨(R u117 Z1917 117),Z6606,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2896 120),Z7706,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u78 Z472 78),Z4378,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,(R (R Z5782 u42 42) u106 106),Z1335,Z1335⟩,⟨(R u57 Z2095 57),(R Z6853 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z679 78),(R Z4947 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1500,Z6150,Z1500,Z1500⟩,⟨Z2418,Z7068,Z2418,Z2418⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5330 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6462,Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z7513,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z322,(R Z4068 u15 15),Z322,Z322⟩,⟨(R u23 Z1136 23),Z5553,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1957,(R Z6670 u64 64),Z1957,Z1957⟩,⟨(R u57 Z2921 57),(R (R Z7731 u64 64) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z540,(R (R Z4514 u42 42) u106 106),Z540,Z540⟩,⟨Z1372,Z5914,Z1372,Z1372⟩,⟨Z2206,(R Z6931 u64 64),Z2206,Z2206⟩,(R Z3207 u110 110)⟩,⟨⟨Z732,(R Z4978 u15 15),Z732,Z732⟩,⟨(R u78 Z1543 78),Z6214,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7142 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3757,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z5372,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),Z6506,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),(R Z7624 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4157,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R Z5670 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2004,Z6729,Z2004,Z2004⟩,⟨(R u121 Z2942 121),Z7776,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4584 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z6010,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R Z2240 u111 111),Z6982,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5019 u15 15) u42 42) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1591,(R Z6282 u111 111),Z1591,Z1591⟩,⟨Z2607,(R Z7253 u110 110),Z2607,Z2607⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z885,Z5106,Z885,Z885⟩,⟨(R (R u32 Z1630 32) u64 64),Z6361,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2662,Z7423,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3837,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,Z5456,Z1090,Z1090⟩,⟨Z1871,(R Z6556 u110 110),Z1871,Z1871⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7689,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1311 u58 58),(R (R Z5755 u42 42) u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2060,Z6830,Z2060,Z2060⟩,⟨(R u121 Z3037 121),(R (R Z7845 u64 64) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4911 u15 15) u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1471,(R Z6100 u64 64),Z1471,Z1471⟩,⟨Z2321,Z7022,Z2321,Z2321⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z5170,Z926,Z926⟩,⟨Z1735,Z6418,Z1735,Z1735⟩,⟨(R u53 Z2721 53),(R Z7460 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨Z1118,(R (R Z5532 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1931,Z6622,Z1931,Z1931⟩,⟨(R u120 Z2902 120),Z7713,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z514 u15 15),Z4398,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1339,Z5802,Z1339,Z1339⟩,⟨(R u121 Z2123 121),Z6869,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z684 78),(R Z4954 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1505,(R Z6166 u64 64),Z1505,Z1505⟩,⟨(R u112 Z2497 112),Z7086,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3730,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z5338,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,(R Z6478 u110 110),Z1790,Z1790⟩,⟨(R u117 Z2742 117),(R Z7530 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z332 u87 87),(R (R (R Z4084 u15 15) u42 42) u106 106),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u23 Z1151 23),Z5564,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z1972 u110 110),(R (R Z6690 u110 110) u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7740 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z545,Z4548,Z545,Z545⟩,⟨Z1377,Z5966,Z1377,Z1377⟩,⟨Z2213,Z6940,Z2213,Z2213⟩,(R Z3232 u64 64)⟩,⟨⟨Z737,(R Z5000 u15 15),Z737,Z737⟩,⟨(R Z1548 u96 96),Z6234,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7169 u64 64) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3473⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1023,(R (R Z5377 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z6521 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),(R Z7639 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4170,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z5707,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2013,Z6743,Z2013,Z2013⟩,⟨(R u121 Z2977 121),(R Z7784 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4588 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z6026 u64 64),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u60 Z2252 60),(R Z6989 u111 111),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3318⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5027 u15 15),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R Z1600 u87 87) u96 96),Z6302,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2611,(R Z7275 u111 111),Z2611,Z2611⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,(R (R Z5128 u42 42) u106 106),Z894,Z894⟩,⟨Z1680,Z6374,Z1680,Z1680⟩,⟨(R u60 Z2668 60),Z7434,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1099,(R (R Z5471 u42 42) u106 106),Z1099,Z1099⟩,⟨(R u117 Z1900 117),(R Z6565 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7696 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4310,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5762 u42 42) u106 106),Z1320,Z1320⟩,⟨(R u120 Z2066 120),Z6834,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3041 121),(R (R Z7852 u64 64) u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4920 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨(R Z2346 u110 110),(R Z7028 u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,Z5192,Z952,Z952⟩,⟨Z1750,(R Z6434 u110 110),Z1750,Z1750⟩,⟨(R u53 Z2725 53),Z7472,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3885,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1124,Z5541,Z1124,Z1124⟩,⟨Z1938,(R Z6638 u110 110),Z1938,Z1938⟩,⟨(R u120 Z2906 120),(R Z7719 u110 110),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z519 u15 15),Z4416,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1349,Z5823,Z1349,Z1349⟩,⟨(R Z2131 u106 106),Z6876,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3178⟩,⟨⟨(R u78 Z692 78),(R Z4958 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1513 32),Z6182,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),Z7122,(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3738,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),Z5355,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,(R Z6492 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R Z7587 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4092 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5576,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R Z1976 u110 110),(R (R Z6706 u64 64) u111 111),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2933 121),(R Z7755 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4560 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1387,Z5982,Z1387,Z1387⟩,⟨Z2224,(R Z6958 u64 64),Z2224,Z2224⟩,Z3237⟩,⟨⟨Z748,(R Z5004 u15 15),Z748,Z748⟩,⟨(R u32 Z1557 32),Z6250,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2576,Z7205,Z2576,Z2576⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5389,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u4 Z1837 4),Z6533,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7651 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4185,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R (R Z5712 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2026,Z6781,Z2026,Z2026⟩,⟨Z2999,(R (R Z7793 u64 64) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4646,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6046,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7000 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3325⟩,⟨⟨(R u1 Z819 1),(R Z5042 u15 15),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1604 u87 87) u96 96),Z6314,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2623,(R (R Z7291 u64 64) u111 111),Z2623,Z2623⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,Z5146,Z901,Z901⟩,⟨(R u65 Z1698 65),(R Z6390 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2689 u56 56),(R Z7441 u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1104,Z5487,Z1104,Z1104⟩,⟨(R u117 Z1909 117),Z6578,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2890 120),(R Z7701 u110 110),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4362,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1328,(R (R Z5774 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u112 Z2071 112),(R Z6838 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨Z639,(R Z4941 u15 15),Z639,Z639⟩,⟨Z1496,Z6129,Z1496,Z1496⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R Z7035 u64 64) u111 111),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,Z5319,Z967,Z967⟩,⟨(R Z1763 u106 106),Z6450,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),(R (R Z7487 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,(R Z4052 u15 15),Z277,Z277⟩,⟨Z1128,(R (R Z5546 u42 42) u106 106),Z1128,Z1128⟩,⟨Z1948,Z6654,Z1948,Z1948⟩,⟨(R u120 Z2910 120),(R Z7726 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z531,(R (R Z4476 u42 42) u106 106),Z531,Z531⟩,⟨Z1365,Z5855,Z1365,Z1365⟩,⟨Z2194,(R Z6900 u64 64),Z2194,Z2194⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4968 u15 15),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1532 78),Z6194,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7136 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3750,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z5365,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z6497,Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R Z7604 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4134,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1224 120),(R (R Z5663 u42 42) u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1985,Z6720,Z1985,Z1985⟩,⟨(R u121 Z2938 121),(R (R Z7765 u64 64) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4569 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1393,Z5994,Z1393,Z1393⟩,⟨(R Z2236 u111 111),(R Z6968 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5012 u15 15) u42 42) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u23 Z1564 23),Z6266,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2598,Z7241,Z2598,Z2598⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3800,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),Z5407,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),Z6541,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),(R Z7666 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4258,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5720,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,(R Z6789 u110 110),Z2030,Z2030⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7814 u64 64) u110 110),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z619,Z4692,Z619,Z619⟩,⟨(R (R Z1446 u96 96) u124 124),Z6066,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2299,(R Z7006 u111 111),Z2299,Z2299⟩,Z3337⟩,⟨⟨(R u65 Z849 65),Z5077,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1614 32),Z6330,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,(R Z7352 u64 64),Z2645,Z2645⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,(R (R Z5092 u42 42) u106 106),Z875,Z875⟩,⟨(R u32 Z1627 32),Z6350,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2659,(R Z7410 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1082,Z5423,Z1082,Z1082⟩,⟨(R u68 Z1862 68),Z6550,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4276 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1302,Z5742,Z1302,Z1302⟩,⟨(R (R Z2056 u48 48) u56 56),Z6820,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z3014 57),Z7835,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4732,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1459,(R Z6086 u110 110),Z1459,Z1459⟩,⟨Z2318,Z7017,Z2318,Z2318⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z914,(R (R Z5155 u42 42) u106 106),Z914,Z914⟩,⟨Z1718,Z6409,Z1718,Z1718⟩,⟨(R u120 Z2704 120),Z7454,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨Z1115,(R (R Z5522 u42 42) u106 106),Z1115,Z1115⟩,⟨Z1919,Z6610,Z1919,Z1919⟩,⟨(R u120 Z2897 120),(R Z7708 u110 110),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4382 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,(R (R Z5788 u42 42) u106 106),Z1336,Z1336⟩,⟨(R u57 Z2100 57),(R Z6862 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z680 78),(R Z4950 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1501 32),(R Z6154 u110 110),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2423 u15 15) u48 48),Z7071,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z5331,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z6466,Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z7514,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4076 u15 15),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u23 Z1137 23),Z5557,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1962,(R Z6674 u110 110),Z1962,Z1962⟩,⟨(R u57 Z2922 57),(R Z7732 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z541,(R (R Z4516 u42 42) u106 106),Z541,Z541⟩,⟨Z1373,Z5954,Z1373,Z1373⟩,⟨Z2207,Z6934,Z2207,Z2207⟩,(R Z3208 u110 110)⟩,⟨⟨Z733,(R (R (R Z4992 u15 15) u42 42) u106 106),Z733,Z733⟩,⟨Z1544,(R Z6218 u110 110),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7143,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R Z5373 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),Z6510,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2760 53),(R (R Z7629 u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4159,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R (R Z5671 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2007,(R Z6730 u64 64),Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z7778 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4585 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u60 Z1404 60),(R Z6014 u110 110),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R Z2241 u111 111),Z6983,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1592,Z6286,Z1592,Z1592⟩,⟨Z2608,(R Z7256 u64 64),Z2608,Z2608⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z5107,Z887,Z887⟩,⟨(R (R u32 Z1632 32) u64 64),Z6362,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2663,(R Z7430 u110 110),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3841,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,(R (R Z5465 u42 42) u106 106),Z1093,Z1093⟩,⟨(R u53 Z1874 53),(R Z6557 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7690,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1313 u58 58),(R (R Z5756 u42 42) u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u112 Z2061 112),Z6831,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3038 121),(R (R Z7847 u64 64) u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4912 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1472,Z6102,Z1472,Z1472⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7024 u111 111),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z935 23),Z5171,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z1736 u42 42),Z6422,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2722 53),Z7461,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3882,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1119,Z5534,Z1119,Z1119⟩,⟨Z1933,(R Z6626 u64 64),Z1933,Z1933⟩,⟨(R u120 Z2903 120),(R Z7715 u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z515 u15 15),Z4413,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1340,Z5806,Z1340,Z1340⟩,⟨(R u121 Z2125 121),(R Z6871 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z686 78),(R Z4955 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1507,Z6170,Z1507,Z1507⟩,⟨(R u112 Z2498 112),Z7093,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z5339,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1791,(R Z6482 u111 111),Z1791,Z1791⟩,⟨(R u117 Z2743 117),Z7537,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4088 u15 15),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u23 Z1153 23),Z5565,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1973,(R Z6694 u110 110),Z1973,Z1973⟩,⟨(R u121 Z2930 121),(R Z7747 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,(R (R Z4554 u42 42) u106 106),Z546,Z546⟩,⟨Z1381,Z5970,Z1381,Z1381⟩,⟨Z2217,(R Z6943 u111 111),Z2217,Z2217⟩,(R Z3233 u64 64)⟩,⟨⟨Z742,(R Z5001 u15 15),Z742,Z742⟩,⟨Z1553,Z6238,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7171 u64 64) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5380 u42 42) u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u4 Z1833 4),(R Z6522 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7640 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4181,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),(R (R Z5708 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2016,Z6746,Z2016,Z2016⟩,⟨(R u121 Z2979 121),(R Z7787 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4616,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1422,Z6030,Z1422,Z1422⟩,⟨(R (R Z2264 u42 42) u48 48),Z6990,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3319⟩,⟨⟨Z811,(R Z5028 u15 15),Z811,Z811⟩,⟨(R (R Z1601 u87 87) u96 96),Z6306,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2613,(R Z7280 u111 111),Z2613,Z2613⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5132,Z895,Z895⟩,⟨(R u65 Z1689 65),Z6378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u60 Z2674 60),Z7435,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1100,(R (R Z5472 u42 42) u106 106),Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R Z6566 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),Z7697,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4312,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R Z5763 u42 42) u106 106),Z1322,Z1322⟩,⟨(R u112 Z2067 112),(R Z6835 u110 110),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u78 Z635 78),(R Z4937 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1478,Z6118,Z1478,Z1478⟩,⟨(R Z2347 u111 111),(R Z7030 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,Z5316,Z958,Z958⟩,⟨(R Z1760 u106 106),(R Z6438 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),(R Z7476 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3886,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1125,(R (R Z5542 u42 42) u106 106),Z1125,Z1125⟩,⟨Z1939,(R Z6642 u111 111),Z1939,Z1939⟩,⟨(R u120 Z2907 120),(R Z7720 u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z525,Z4418,Z525,Z525⟩,⟨Z1358,Z5827,Z1358,Z1358⟩,⟨Z2189,(R (R Z6880 u64 64) u110 110),Z2189,Z2189⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u78 Z695 78),(R Z4964 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1515 32),Z6186,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z7126,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3739,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),Z5357,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,Z6493,Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z7595,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4104 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5586,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1977,(R Z6710 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2934 121),(R Z7758 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4566 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,Z5986,Z1389,Z1389⟩,⟨Z2225,Z6960,Z2225,Z2225⟩,Z3255⟩,⟨⟨Z752,(R Z5007 u15 15),Z752,Z752⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6253,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R Z2581 u58 58),(R Z7237 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3792,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),Z5395,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),Z6534,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2784 117),(R Z7656 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4186,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),(R (R Z5715 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2027 u111 111),Z6782,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7795 u64 64) u111 111),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u68 Z592 68),Z4648,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6054,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2295,Z7002,Z2295,Z2295⟩,Z3327⟩,⟨⟨Z833,(R Z5046 u15 15),Z833,Z833⟩,⟨(R u32 Z1609 32),Z6318,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2634,(R Z7342 u64 64),Z2634,Z2634⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,(R (R Z5148 u42 42) u106 106),Z903,Z903⟩,⟨(R u65 Z1700 65),Z6394,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2693 120),(R Z7443 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1105,Z5494,Z1105,Z1105⟩,⟨(R u117 Z1911 117),(R Z6588 u110 110),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2893 120),(R Z7702 u111 111),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z464 u42 42),Z4366,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1329,(R (R Z5777 u42 42) u106 106),Z1329,Z1329⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6842,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨Z640,(R (R (R Z4942 u15 15) u42 42) u106 106),Z640,Z640⟩,⟨Z1497,Z6138,Z1497,Z1497⟩,⟨Z2412,(R Z7036 u64 64),Z2412,Z2412⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u87 87),Z5325,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1764 u106 106),Z6453,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),(R Z7500 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,(R Z4058 u15 15),Z281,Z281⟩,⟨(R u23 Z1130 23),(R (R Z5549 u42 42) u106 106),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1949,(R Z6658 u110 110),Z1949,Z1949⟩,⟨(R u120 Z2911 120),(R (R Z7727 u110 110) u111 111),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z532,Z4484,Z532,Z532⟩,⟨Z1367,Z5856,Z1367,Z1367⟩,⟨Z2195,Z6910,Z2195,Z2195⟩,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z4969 u15 15) u42 42) u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1533,Z6202,Z1533,Z1533⟩,⟨(R u112 (R Z2506 u110 110) 112),Z7138,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3753,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z5367,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,Z6498,Z1816,Z1816⟩,⟨(R u117 Z2752 117),(R Z7615 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4136,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5664 u42 42) u106 106),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1986,Z6725,Z1986,Z1986⟩,⟨(R u121 Z2939 121),(R (R Z7767 u64 64) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4570 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨(R Z2237 u111 111),(R Z6970 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5013 u15 15) u42 42) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1566,Z6270,Z1566,Z1566⟩,⟨Z2600,Z7243,Z2600,Z2600⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z5411,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z6542,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),(R Z7672 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4266,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5723,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2034,(R Z6805 u64 64),Z2034,Z2034⟩,⟨(R u57 Z3010 57),Z7818,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4704,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨Z2302,(R Z7008 u64 64),Z2302,Z2302⟩,Z3339⟩,⟨⟨(R u65 Z851 65),(R (R Z5078 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1617 32),(R Z6334 u110 110),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2646,(R Z7361 u64 64),Z2646,Z2646⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31112 ok31112)
