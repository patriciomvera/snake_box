import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s30087 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963857190602063902) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 98961281433652) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1022424878290599968) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 936838892513165334) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 131950321729590) (lf 1138699) (lf 1138699)) (node (lf 12684927117) (lf 1026938369496236086) (lf 12684927117) (lf 12684927117)) (node (lf 1761367) (lf 1130531062436134972) (lf 1761367) (lf 1761367)) (node (lf 17248755897) (lf 6789194540624220913696) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013756563) (lf 1144034161046044762) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 8486484170782192386124) (lf 64325255864341) (lf 64325255864341)) (node (lf 2072797) (lf 936857583540027404) (lf 2072797) (lf 2072797)) (node (lf 3178773) (lf 122059750686758) (lf 3178773) (lf 3178773))) (node (node (lf 12684894349) (lf 1080950779504345118) (lf 12684894349) (lf 12684894349)) (node (lf 499745) (lf 140752723214348) (lf 499745) (lf 499745)) (node (lf 132506789404873) (lf 792716001010696212) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490139) (lf 140752388145222) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 95666437537838) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 7896125296833490157620) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 114360216150052) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789224625) (lf 936852086652895254) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1206973497100812292) (lf 1026922978682372154) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3154468879) (lf 1135039055815114806) (lf 3154468879) (lf 3154468879)) (node (lf 122609976631447) (lf 14899871843) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 936852087323983904) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 1144046255808168048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655831) (lf 1135033558256894030) (lf 3825655831) (lf 3825655831)) (node (lf 193520221224992) (lf 936831195394785294) (lf 193520221224992) (lf 193520221224992)) (node (lf 3178789) (lf 936857585955946544) (lf 3178789) (lf 3178789))) (node (node (lf 2214846479) (lf 9372080983420424912926) (lf 2214846479) (lf 2214846479)) (node (lf 11953832472922519257092) (lf 140747018625038) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 614443) (lf 1044923081459761172) (lf 614443) (lf 614443)) (lf 3228009))) (node (node (node (lf 122887) (lf 1135002772669693998) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 9298140896832749518900) (lf 15637749925) (lf 15637749925)) (node (lf 12322920480632667160590) (lf 140754334040102) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023651) (lf 6493974574551758274586) (lf 2023651) (lf 2023651))) (node (node (lf 96217938927759) (lf 1080976069815566412) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703081) (lf 1144016568389845050) (lf 7583703081) (lf 7583703081)) (node (lf 14564384921) (lf 140753059471464) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619870) (lf 1153042461624074272) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14563877015) (lf 8043591150937750011934) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486385306) (lf 9298194960918998990938) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 107598678076771388835266596) (lf 1153009475066789902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 936857586492817464) (lf 3309881) (lf 3309881))) (node (node (lf 999887088878043278) (lf 1135002771930923054) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 127007083520195) (lf 118753900298260) (lf 127007083520195) (lf 127007083520195)) (node (lf 9224444023323630321834) (lf 882808885621522452) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 1080962875676033076) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1135009369000722486) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 1044959920468590648) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 140752387784730) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456911) (lf 981902375571374166) (lf 11879456911) (lf 11879456911)) (node (lf 3691405347) (lf 8855473085556978401338) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956933029675210) (lf 7231844329804901122060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 936857585150640164) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 837756397344473118) (lf 14698111123) (lf 14698111123)) (node (lf 483359) (lf 124803965157388) (lf 483359) (lf 483359)) (node (lf 9076870068535266394310) (lf 1153024868229808142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 999920076172525628) (lf 3391821) (lf 3391821))) (node (node (lf 12013838499) (lf 1080959575597367342) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 140752723296278) (lf 14027399367) (lf 14027399367)) (node (lf 2072813) (lf 6493947550754970746902) (lf 2072813) (lf 2072813)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 1026907585385365534) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1035926877187260468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 1044959918857977888) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 1153012774138593302) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033271307) (lf 139646903238710) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877965000868) (lf 1026940568519524406) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 47834326425623) (lf 1022425980218163268) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753998905528) (lf 7969786161343779700768) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1243006692703223812) (lf 1135032459349426276) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568025198314593337364) (lf 8855464088253328293964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699612319) (lf 1044949472155336716) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293461) (lf 6936804530807277813808) (lf 3293461) (lf 3293461))) (node (node (lf 103364831690892) (lf 8855401012569777553438) (lf 103364831690892) (lf 103364831690892)) (node (lf 4094107697) (lf 1022405085873045518) (lf 4094107697) (lf 4094107697)) (node (lf 16175145189) (lf 882790193923571732) (lf 16175145189) (lf 16175145189)) (node (lf 3440993) (lf 122060556337244) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 918829990555516974) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 9298077846437966217268) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 1022413883576811558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8892402629997261095088) (lf 1153030366324899862) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9731940491) (lf 1080966174210916410) (lf 9731940491) (lf 9731940491)) (node (lf 131403519221927) (lf 7896125300132025040954) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116066455) (lf 138004280246376) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 936856485370560544) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1253401) (lf 783713200205316126) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 8486484176279750525014) (lf 3825655861) (lf 3825655861)) (node (lf 811043) (lf 6493947546356924235790) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 990906279042711600) (lf 3309861) (lf 3309861))) (node (node (lf 2080563215) (lf 810743595673223214) (lf 2080563215) (lf 2080563215)) (node (lf 13758931139) (lf 124804636262420) (lf 13758931139) (lf 13758931139)) (node (lf 2056429) (lf 114360215437332) (lf 2056429) (lf 2056429)) (lf 3359083))) (node (node (node (lf 1171591) (lf 837768495663366196) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 9371972909123995729972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912656949392) (lf 1022424879364341808) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056403) (lf 8560009910810986151962) (lf 2056403) (lf 2056403))) (node (node (lf 783705509597364358) (lf 1144026464598868044) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686383) (lf 8855401027962940342330) (lf 16174686383) (lf 16174686383)) (node (lf 12765696388745191374922) (lf 720652908340871180) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249067249) (lf 936839992964333604) (lf 17249067249) (lf 17249067249))) (node (node (lf 972878685320454294) (lf 9371756724247253647390) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124085) (lf 9372081016405773746266) (lf 4094124085) (lf 4094124085)) (node (lf 1062977070778040484) (lf 999890386271125518) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 140751448506424) (lf 3547567) (lf 3547567))) (node (node (lf 2214846489) (lf 7896044228741662457902) (lf 2214846489) (lf 2214846489)) (node (lf 1035937878814244998) (lf 17181925396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194637) (lf 140750105313300) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 1646727) (lf 1144013270459334708) (lf 1646727) (lf 1646727)) (node (lf 11879669925) (lf 1026932871938015286) (lf 11879669925) (lf 11879669925)) (node (lf 14430134419) (lf 1022424880169648188) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 7231862355198526914592) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 1135024762902249558) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 9372026955618059157562) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 1153009474932572172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 140751448342564) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776339) (lf 8855274911780210950174) (lf 102815008776339) (lf 102815008776339)) (node (lf 1040439) (lf 1022407284762116108) (lf 1040439) (lf 1040439)) (node (lf 9076870067985174806694) (lf 1153030365788028942) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440975) (lf 936857587298123844) (lf 3440975) (lf 3440975))) (node (node (lf 1351717) (lf 8855401021365870575662) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1022425977399590938) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 1153006177068728342) (lf 8523751535) (lf 8523751535)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134993975837704197) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 7896044232040197341236) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 1022413883442593828) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792527921200) (lf 7969786155846221561878) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10403029131) (lf 918836587625283642) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877964951692) (lf 1144034160575987766) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12618104419007622332438) (lf 140752723673156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1024123) (lf 1153018272367902752) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 9298194953222417596492) (lf 101716973740197) (lf 101716973740197)) (node (lf 1144036915530088606) (lf 1153049057351761932) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227927) (lf 1153022671488221232) (lf 3227927) (lf 3227927))) (node (node (lf 120958896783500) (lf 9371927861033094037534) (lf 120958896783500) (lf 120958896783500)) (node (lf 1441184869865881632) (lf 1022418280012775438) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16175145129) (lf 738678302235164692) (lf 16175145129) (lf 16175145129)) (node (lf 3391845) (lf 17181688016) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106501) (lf 963865983540641799) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 1135006070466002996) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1130506871703568422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 1044949472826425366) (lf 974965) (lf 974965))) (node (node (lf 1187981) (lf 1144016568994218042) (lf 1187981) (lf 1187981)) (node (lf 792729753094504590) (lf 8855355991966666555450) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9076770979996205891734) (lf 17181925584) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606910140) (lf 1153030366995988512) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972893719) (lf 8486285987109820284958) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 9371972927815693402198) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859747) (lf 1153006176531857422) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 999920075367219248) (lf 3260711) (lf 3260711))) (node (node (lf 88521357582479) (lf 8855247898978539700270) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369576645) (lf 124806381305876) (lf 15369576645) (lf 15369576645)) (node (lf 2056431) (lf 882802288551657492) (lf 2056431) (lf 2056431)) (lf 3375473))) (node (node (node (lf 204807) (lf 98965106835508) (lf 204807) (lf 204807)) (node (lf 3154468875) (lf 9372080995515052818484) (lf 3154468875) (lf 3154468875)) (node (lf 1080978823225868432) (lf 124809469362224) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 1153018271965249562) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 119855827861582) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 8486484160886587736122) (lf 16174686353) (lf 16174686353)) (node (lf 12765696388194831515674) (lf 1044912086343385100) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 8560081973902582349860) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707979) (lf 963857187447685150) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 9298240002412830916708) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 999895883829346318) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 1153030368875036732) (lf 3260741) (lf 3260741))) (node (node (lf 10805829785) (lf 8855274920576303972398) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 1022413882503069718) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 140750776483860) (lf 16175177957) (lf 16175177957)) (lf 3375485))) (node (node (node (lf 1646725) (lf 9060335670) (lf 1646725) (lf 1646725)) (node (lf 11476967565) (lf 117653516173366) (lf 11476967565) (lf 11476967565)) (node (lf 14564352197) (lf 114361826566204) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 1153011675298037792) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638256168252850316) (lf 1144031962157006934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579237) (lf 1144026463994495052) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605901) (lf 1153018271025725452) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 1153018272770555942) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 7896125284738862252062) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959873583) (lf 846753702403866636) (lf 3959873583) (lf 3959873583)) (node (lf 62129454227529) (lf 1044949472289554446) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473751) (lf 972891882009591878) (lf 3473751) (lf 3473751))) (node (node (lf 10773348927598900822020) (lf 9298185929530488422446) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638143177) (lf 140752723329050) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 6789122477532624715798) (lf 7449927759) (lf 7449927759)) (lf 810734803405406238)))) (node (node (node (node (lf 1597573) (lf 1144001175697211422) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 8855274923874838855732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 1022424878559035428) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419347177) (lf 7231952421693516349462) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476885643) (lf 963872583899070522) (lf 11476885643) (lf 11476885643)) (node (lf 3288719399) (lf 1144039658134208566) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 1044959921408114758) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 936849888300695584) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 1144040757645852679) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101167217918116) (lf 1080981565829988430) (lf 101167217918116) (lf 101167217918116)) (node (lf 23623073880) (lf 5682272792713718054926) (lf 23623073880) (lf 23623073880)) (node (lf 3162395) (lf 7305793455477668479024) (lf 3162395) (lf 3162395))) (node (node (lf 18144022454287) (lf 8855473070163815612446) (lf 18144022454287) (lf 18144022454287)) (node (lf 13624713411) (lf 124808529559566) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 882793492458504212) (lf 909411) (lf 909411)) (node (lf 3424615) (lf 140752388325468) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155205) (lf 1035923580733145134) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 9298122882434240004148) (lf 12416524455) (lf 12416524455)) (node (lf 1504245711217672206) (lf 124808529756198) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 811091) (lf 999920073622388758) (lf 811091) (lf 811091))) (node (node (lf 43433863667727) (lf 981896877879017548) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 981886979388588090) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5973401673) (lf 140752723869788) (lf 5973401673) (lf 5973401673)) (node (lf 141304358953183) (lf 140751448309792) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3825475609) (lf 810734797969588254) (lf 3825475609) (lf 3825475609)) (node (lf 3959775259) (lf 9372026971011221946454) (lf 3959775259) (lf 3959775259)) (node (lf 57731139018789) (lf 7305631307199385174030) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 936852088934596664) (lf 3522869) (lf 3522869))) (node (node (lf 122606218076303) (lf 95662746550318) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 107758783856660) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859755) (lf 140749299908628) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 598033) (lf 1026919677798285319) (lf 598033) (lf 598033)) (node (lf 1400995) (lf 981886979388424246) (lf 1400995) (lf 1400995)) (node (lf 6107586627) (lf 846777891659677752) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 972891879056801818) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473613) (lf 131950455947342) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 8486529196882861523002) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 936831195260567564) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 936852087592419364) (lf 3416479) (lf 3416479))) (node (node (lf 10671579275) (lf 1080950779504148510) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 9372081023002843512934) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563297027211302) (lf 8560117990604973473806) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 1044949475376562236) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 9298077843139431333934) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1022425977131155478) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 127557308317716) (lf 16980484325) (lf 16980484325)) (lf 3473789))) (node (node (node (lf 1384601) (lf 119855827861558) (lf 1384601) (lf 1384601)) (node (lf 15906250917) (lf 131948912164918) (lf 15906250917) (lf 15906250917)) (node (lf 14765719762) (lf 122058407960636) (lf 14765719762) (lf 14765719762)) (node (lf 16577798329) (lf 936839992695898144) (lf 16577798329) (lf 16577798329))) (node (node (lf 1812127763) (lf 1080983766262743130) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8855401037858544992332) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810651) (lf 1153022669072302092) (lf 1810651) (lf 1810651)) (node (lf 3162383) (lf 936852087726637094) (lf 3162383) (lf 3162383))) (node (node (lf 14832378011) (lf 9371864810638310735902) (lf 14832378011) (lf 14832378011)) (node (lf 8523276335) (lf 124808529543180) (lf 8523276335) (lf 8523276335)) (node (lf 13282160193960214593576) (lf 1153042460416114702) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359067) (lf 140751448621126) (lf 3359067) (lf 3359067))) (node (node (lf 12148088997) (lf 9298239972726016966702) (lf 12148088997) (lf 12148088997)) (node (lf 6107553867) (lf 1022413883174158368) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 7969714098252183502870) (lf 16175194343) (lf 16175194343)) (lf 837756401169678366))))) (node (node (node (node (node (lf 155655) (lf 963857190736281630) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 963869282075590708) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 1022425977802244128) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 6936723451720333836310) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 131950455947318) (lf 1006739467) (lf 1006739467)) (node (lf 15906152589) (lf 1080981565829988406) (lf 15906152589) (lf 15906152589)) (node (lf 48934106587207) (lf 140750105632828) (lf 48934106587207) (lf 48934106587207)) (node (lf 15638143161) (lf 6936768493214165762080) (lf 15638143161) (lf 15638143161))) (node (node (lf 14161240211) (lf 1144034161180262490) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 8855419052257054507084) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353229) (lf 972891878117277708) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 1044949473900167206) (lf 3195157) (lf 3195157))) (node (node (lf 14832377997) (lf 1134993975838097438) (lf 14832377997) (lf 14832377997)) (node (lf 466993) (lf 140754333827084) (lf 466993) (lf 466993)) (node (lf 132506789404841) (lf 828744798566531092) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 122060287901784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 95666571755566) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 8043699249423435006004) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 1044959919126413348) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419117745) (lf 1153024868766679062) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887797105876965343236) (lf 1035930177802911802) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154436111) (lf 1144046255204073526) (lf 3154436111) (lf 3154436111)) (node (lf 118211661586583) (lf 15235530960) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 999902482107170848) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963853893275631750) (lf 1144052852743716988) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 1144046255204073550) (lf 31339772698647) (lf 31339772698647)) (node (lf 827491) (lf 999881590177972238) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 8560181059691454447664) (lf 3195173) (lf 3195173))) (node (node (lf 17044242358287) (lf 810743594062610478) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926681079912863791333380) (lf 140752723230734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133264657432618) (lf 140748226035732) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260777))) (node (node (node (lf 188423) (lf 1144009971790233646) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 8486529193584326639668) (lf 12416589993) (lf 12416589993)) (node (lf 132505178579145) (lf 1022418282294476848) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 7305631313796454940698) (lf 2023635) (lf 2023635))) (node (node (lf 96217938911371) (lf 1135019265209892940) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703057) (lf 8043744288718243676218) (lf 7583703057) (lf 7583703057)) (node (lf 1777865) (lf 140754334580840) (lf 1777865) (lf 1777865)) (node (lf 1148555360443678942) (lf 1044957170078908448) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416458905) (lf 8412526032412612132894) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 9371981937213971415130) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132933) (lf 936838891976294414) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 999907981276004408) (lf 3359035) (lf 3359035))) (node (node (lf 999887088878010510) (lf 1144009971319881774) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 127008023060679) (lf 15235530772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 114361826246676) (lf 1941613) (lf 1941613)) (lf 3473779))) (node (node (node (lf 1187975) (lf 1135006071070359604) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 1144016568389681206) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 140752723574840) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 1153049058291286042) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940559) (lf 1080981567239487574) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 9298194943326812946490) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029675162) (lf 7305631306099873546252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 972891879727890468) (lf 3211529) (lf 3211529))) (node (node (lf 12550627467) (lf 7896044219945569435678) (lf 12550627467) (lf 12550627467)) (node (lf 1040443) (lf 1022399588180606988) (lf 1040443) (lf 1040443)) (node (lf 9076870068535266394278) (lf 936856484162600974) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 1153042463503122492) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 1135002771931119662) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 140754333909014) (lf 14564270279) (lf 14564270279)) (node (lf 1941709) (lf 7305604289999667413014) (lf 1941709) (lf 1941709)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 1026907585519583262) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1080962874132054068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601153092) (lf 140752723378208) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577312605488510992432) (lf 6789194535126662774806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812062219) (lf 139647037456438) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280492531852) (lf 1035947767908483126) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 65426780905495) (lf 124808530001988) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255501242552) (lf 8117360113933724549152) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10182836929063844724740) (lf 1135032459483644004) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 9298185946023162839116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 140202699579551) (lf 140751448145932) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326229) (lf 936849889374437424) (lf 3326229) (lf 3326229))) (node (node (lf 120957017735308) (lf 9298122870339612098590) (lf 120957017735308) (lf 120957017735308)) (node (lf 4094107681) (lf 1022407284896333838) (lf 4094107681) (lf 4094107681)) (node (lf 15638241481) (lf 114359544266772) (lf 15638241481) (lf 15638241481)) (node (lf 3473761) (lf 1044956073788506204) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 95666437734446) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 9371864822732938641460) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 1022418281623388198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107209818288) (lf 972891878788366358) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1155211) (lf 1135009369605242938) (lf 1155211) (lf 1155211)) (node (lf 131403519221903) (lf 8043699252721969889338) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061571270) (lf 17181573219) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050138345532) (lf 8560172043696106668064) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677910037) (lf 6862972508620426952734) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 9298140915524447191126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876195) (lf 7305604285601620901902) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 1044949474571255856) (lf 3162407) (lf 3162407))) (node (node (lf 88521357615255) (lf 8043591159733843034158) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311491) (lf 124805307432980) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941707) (lf 122056796831764) (lf 1941707) (lf 1941707)) (lf 3391851))) (node (node (node (lf 1237127) (lf 837768495797583924) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 9298194940028278063156) (lf 1400875) (lf 1400875)) (node (lf 1080978823225868432) (lf 114361021259824) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056371) (lf 1153009475872096282) (lf 2056371) (lf 2056371))) (node (node (lf 783713206245908614) (lf 117656670355534) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132503030849705) (lf 9298122885732774887482) (lf 132503030849705) (lf 132503030849705)) (node (lf 12765696388745191374874) (lf 792710503452540940) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249050865) (lf 1153012775078117412) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 837756396002263070) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8855473108646722584676) (lf 8389107771) (lf 8389107771)) (node (lf 8707908163813707907236) (lf 1153012773601722382) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178821) (lf 140752388030520) (lf 3178821) (lf 3178821))) (node (node (lf 270367) (lf 8043618181331607306286) (lf 270367) (lf 270367)) (node (lf 8486466154191170060422) (lf 1022405086409916438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 114362363183124) (lf 8389501029) (lf 8389501029)) (lf 3449251))) (node (node (node (lf 1187973) (lf 102263641554998) (lf 1187973) (lf 1187973)) (node (lf 12685025451) (lf 1080976068271767606) (lf 12685025451) (lf 12685025451)) (node (lf 14698569923) (lf 891816086956720188) (lf 14698569923) (lf 14698569923)) (node (lf 2023639) (lf 7305649331493499338784) (lf 2023639) (lf 2023639))) (node (node (lf 11879587985) (lf 1144031961552699397) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 9372080998813587701818) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 936838891842076684) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 6789194543922755797030) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 9297996769550045495326) (lf 120407194820755) (lf 120407194820755)) (node (lf 385055) (lf 1022408384273760268) (lf 385055) (lf 385055)) (node (lf 1908841) (lf 972891878251495438) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 972891881875374148) (lf 3457359) (lf 3457359))) (node (node (lf 10773132748219717271556) (lf 9298122879135705120814) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638012101) (lf 124808529657882) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 6051252714582900473878) (lf 7584211023) (lf 7584211023)) (lf 783713199668314119)))) (node (node (node (node (lf 1138821) (lf 1134993976442454046) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 8043618184630142189620) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301387) (lf 1022418281489170468) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303419363561) (lf 8560081966206000955414) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403045515) (lf 102263507501114) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1035953265466703926) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 140754334285892) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 6936804522011184791584) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 1135033558861054054) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 9298239989218691383372) (lf 103916265447589) (lf 103916265447589)) (node (lf 139652943790238) (lf 720654007852498958) (lf 139652943790238) (lf 139652943790238)) (node (lf 3277079) (lf 936852088397725744) (lf 3277079) (lf 3277079))) (node (node (lf 120958896832652) (lf 8486529181489698734110) (lf 120958896832652) (lf 120958896832652)) (node (lf 1597507) (lf 846754801915494414) (lf 1597507) (lf 1597507)) (node (lf 8855486620552901755048) (lf 747685501624123412) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424613) (lf 140753059315816) (lf 3424613) (lf 3424613)))) (node (node (node (lf 172037) (lf 963865986829303854) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 8043744285419708792884) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 1022424878693253158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 140751448227862) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 112159112151116) (lf 13758505101) (lf 13758505101)) (node (lf 1071953480082866342) (lf 9298077849736501100602) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9076798002144061472918) (lf 1044959922616074328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548160517701820) (lf 972891879459455008) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214797333) (lf 8855220868584682405918) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 9298194958719975735382) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 6125039686479826386958) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1153042462697816112) (lf 3309863) (lf 3309863))) (node (node (lf 122606352326807) (lf 9297969756748374245422) (lf 122606352326807) (lf 122606352326807)) (node (lf 15369609413) (lf 124806918242324) (lf 15369609413) (lf 15369609413)) (node (lf 1958091) (lf 114361020842004) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 204805) (lf 963869285229969460) (lf 204805) (lf 204805)) (node (lf 3959775267) (lf 918836583665713206) (lf 3959775267) (lf 3959775267)) (node (lf 1728595) (lf 1044959919931719728) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 936849887898042394) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214731791) (lf 125353386082382) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026295952) (lf 8855419042361449857082) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610379350227) (lf 140746883760140) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227907) (lf 1153018272636338212) (lf 3227907) (lf 3227907))) (node (node (lf 10404224882845061103626) (lf 981871586225602590) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107381) (lf 9372026978707803340900) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 1153018271159943182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 972891881338503228) (lf 3342661) (lf 3342661))) (node (node (lf 10805829777) (lf 9297996778346138517550) (lf 10805829777) (lf 10805829777)) (node (lf 4899528773) (lf 1022418280549646358) (lf 4899528773) (lf 4899528773)) (node (lf 16980517101) (lf 118761215164436) (lf 16980517101) (lf 16980517101)) (lf 3391869))) (node (node (node (lf 1253521) (lf 117656670355510) (lf 1253521) (lf 1253521)) (node (lf 12684976269) (lf 119852807864374) (lf 12684976269) (lf 12684976269)) (node (lf 14832787653) (lf 124808529936444) (lf 14832787653) (lf 14832787653)) (node (lf 17249001689) (lf 6789149504627947126816) (lf 17249001689) (lf 17249001689))) (node (node (lf 1204243) (lf 1026940570734198874) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 8043744298613848326220) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369933) (lf 7231952416195958210572) (lf 8389369933) (lf 8389369933)) (node (lf 3260685) (lf 6936804525309719674918) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 8043699237328807100446) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523309111) (lf 1022420478901846028) (lf 8523309111) (lf 8523309111)) (node (lf 108807456308923179341512744) (lf 140751448162318) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211609) (lf 990906280519106630) (lf 3211609) (lf 3211609))) (node (node (lf 10773348927599102173188) (lf 9371972905825460846638) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1663051) (lf 140754333941786) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 7231844335302459260950) (lf 8523735119) (lf 8523735119)) (lf 86870478733342)))) (node (node (node (node (lf 1138823) (lf 1144001175831429150) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 9297996781644673400884) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323589) (lf 1022425978070679588) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 936849887629606934) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624369291) (lf 981886982274367546) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 1080990361923141686) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415303) (lf 140752723689542) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 999900283083882528) (lf 2089211) (lf 2089211))) (node (node (lf 118208171548823) (lf 1144040758250029158) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241173668) (lf 1080983764853276750) (lf 103366241173668) (lf 103366241173668)) (node (lf 193520221224992) (lf 5903633721598635327502) (lf 193520221224992) (lf 193520221224992)) (node (lf 3195163) (lf 936856486444302384) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 9298194927933650157598) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1022438071222370318) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 891800691847462932) (lf 909387) (lf 909387)) (lf 3457383))) (node (node (node (lf 1351813) (lf 1035923580867362862) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 9371909858729212428340) (lf 15637749927) (lf 15637749927)) (node (lf 12322920480632667160590) (lf 124809469280294) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 679987) (lf 1153042460952985622) (lf 679987) (lf 679987))) (node (node (lf 81604190059559036492267526) (lf 981896878013235276) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071952929991475342) (lf 1035930175722340410) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549287205854838808) (lf 140754334482524) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304358887647) (lf 8560262115688654241824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5972959257) (lf 6862999530218191224862) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 9372081014206750490710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 936836692953006094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178809) (lf 999902483717783608) (lf 3178809) (lf 3178809))) (node (node (lf 122606218043535) (lf 981880382318624814) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687948871) (lf 124807723646996) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056395) (lf 846777889042399252) (lf 2056395) (lf 2056395)) (lf 3506545))) (node (node (node (lf 335897) (lf 1026919680147488820) (lf 335897) (lf 335897)) (node (lf 1532075) (lf 1026922976333217846) (lf 1532075) (lf 1532075)) (node (lf 6107586579) (lf 1022420481854636088) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 122059750588442) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 138547391594574) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 8855464078357723643962) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066907) (lf 936833394283855884) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 999902482375606308) (lf 3514795) (lf 3514795))) (node (node (lf 12550660251) (lf 1134993975837900830) (lf 12550660251) (lf 12550660251)) (node (lf 2072765) (lf 9372081028500401651824) (lf 2072765) (lf 2072765)) (node (lf 131407277777063) (lf 1153022669206519822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 140751448539196) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 963865983540903982) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 124808529625110) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 17181573140) (lf 15906676941) (lf 15906676941)) (lf 3506557))) (node (node (node (lf 1646745) (lf 125353251864630) (lf 1646745) (lf 1646745)) (node (lf 12685025421) (lf 138546787237942) (lf 12685025421) (lf 12685025421)) (node (lf 14497235140) (lf 124809469460540) (lf 14497235140) (lf 14497235140)) (node (lf 16577667257) (lf 999890387479085088) (lf 16577667257) (lf 16577667257))) (node (node (lf 10403111059) (lf 1080983766396960858) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 9298122895628379537484) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853197) (lf 936852085981806604) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 1153024869840420902) (lf 3211535) (lf 3211535))) (node (node (lf 12684845197) (lf 963857187447881758) (lf 12684845197) (lf 12684845197)) (node (lf 8523276319) (lf 1022435872064864268) (lf 8523276319) (lf 8523276319)) (node (lf 132506789404901) (lf 140752387686414) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391835) (lf 1153040265150922822) (lf 3391835) (lf 3391835))) (node (node (lf 15369314469) (lf 9372080992216517935150) (lf 15369314469) (lf 15369314469)) (node (lf 13758980291) (lf 1022418281220735008) (lf 13758980291) (lf 13758980291)) (node (lf 17114734831) (lf 999887088273063958) (lf 17114734831) (lf 17114734831)) (lf 918821194328277022))))) (node (node (node (node (node (lf 286727) (lf 981871589111578654) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 981883680853508148) (lf 56628540203047) (lf 56628540203047)) (node (lf 981896882577490058) (lf 124808529707040) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1144046262788341934) (lf 936839992024809494) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1812045835) (lf 138547391594550) (lf 1812045835) (lf 1812045835)) (node (lf 15906349197) (lf 1135024762163740726) (lf 15906349197) (lf 15906349197)) (node (lf 48934106587159) (lf 140752723607612) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753999036632) (lf 7231916398394055458848) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 945853788618670227) (lf 1035953267547095140) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93089501971846011145191444) (lf 9298140910026889052236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 140202699612375) (lf 990906276626792460) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 140751448358950) (lf 3227925) (lf 3227925))) (node (node (lf 14832607393) (lf 1144001175227056158) (lf 14832607393) (lf 14832607393)) (node (lf 466977) (lf 124804099375118) (lf 466977) (lf 466977)) (node (lf 15638257865) (lf 114359275798548) (lf 15638257865) (lf 15638257865)) (node (lf 3375457) (lf 1044953874765250648) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 837765197262700590) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 8412634130898297126964) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 140752723410980) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464107210014928) (lf 936856484699471894) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1207006482449645572) (lf 1035930177937129530) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318524510351) (lf 1144052852273938486) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609976533143) (lf 16846143696) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347548) (lf 1153024869437767712) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963857191877664902) (lf 1144052852877934716) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3691307031) (lf 1144052852273938510) (lf 3691307031) (lf 3691307031)) (node (lf 843875) (lf 1153003977508569102) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 1153030368069730352) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 6862999539014284247086) (lf 2080595991) (lf 2080595991)) (node (lf 11953940559313576148996) (lf 140747018821646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958125) (lf 846766893925957652) (lf 1958125) (lf 1958125)) (lf 3309929))) (node (node (node (lf 319495) (lf 1144009971924451374) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 8855464075059188760628) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579089) (lf 846773493613166640) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 936836693758312474) (lf 2023603) (lf 2023603))) (node (node (lf 6420178585566483398790) (lf 1135019265344110668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 8412679170193105797178) (lf 11879702697) (lf 11879702697)) (node (lf 1777817) (lf 936826797213990924) (lf 1777817) (lf 1777817)) (node (lf 17249067261) (lf 140752387833888) (lf 17249067261) (lf 17249067261))) (node (node (lf 14563942553) (lf 8855247890182446678046) (lf 14563942553) (lf 14563942553)) (node (lf 1126002723126591642) (lf 9298239996915272777818) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 128108474179749) (lf 1153011674090078222) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 122059750834232) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 7527109347266800336942) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127008023044291) (lf 127558583386132) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194661) (lf 122058407641108) (lf 7584194661) (lf 7584194661)) (lf 3506547))) (node (node (node (lf 1253511) (lf 1135006071204577332) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 112155421147190) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 140754334187576) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 6125057710773940551712) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 1080981567373705302) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 9371981919621785370682) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029609626) (lf 936836692818788364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 122059750670372) (lf 3227913) (lf 3227913))) (node (node (lf 14698111115) (lf 8043618172535514284062) (lf 14698111115) (lf 14698111115)) (node (lf 450607) (lf 1022401787203895308) (lf 450607) (lf 450607)) (node (lf 8781695141208057757862) (lf 1153029266276384782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359055) (lf 140752388063292) (lf 3359055) (lf 3359055))) (node (node (lf 12013887651) (lf 1144009971320078382) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 846761398985261082) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 936833394954944534) (lf 1957999) (lf 1957999)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 1035914784774340638) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 7527109350565335220276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124496039062568972) (lf 140754333990944) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662171696) (lf 7231916392896497319958) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2885804043) (lf 918836583665713157) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877965000844) (lf 1080983764853276726) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12618104419557713788998) (lf 1022435875822960708) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753059381432) (lf 999895885037305888) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1243022085866012676) (lf 1144039658604183652) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93091568025198314593222676) (lf 9371972922318135263308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 139652943790294) (lf 1153042460281896972) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162391) (lf 999900284157624368) (lf 3162391) (lf 3162391))) (node (node (lf 120958896832666) (lf 8855419026968287068190) (lf 120958896832666) (lf 120958896832666)) (node (lf 4094042145) (lf 1022408384407977998) (lf 4094042145) (lf 4094042145)) (node (lf 15638241449) (lf 1044919782924828692) (lf 15638241449) (lf 15638241449)) (node (lf 3490145) (lf 140752254009436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 95666571952174) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 981883680853704756) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 846767996055027750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464106941382832) (lf 990906277297881110) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13758472331) (lf 1135009369739460666) (lf 13758472331) (lf 13758472331)) (node (lf 96218744414351) (lf 8412634134196832010298) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 17181728976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852565098911132447113276) (lf 936857584882204704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214797335) (lf 783713201815928862) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 9371927891819419615318) (lf 12416622761) (lf 12416622761)) (node (lf 1892579) (lf 936833394418073614) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 140751448440880) (lf 3211559) (lf 3211559))) (node (node (lf 88521357615247) (lf 8412526041208705155118) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369543875) (lf 124805575901204) (lf 15369543875) (lf 15369543875)) (node (lf 1941675) (lf 114360349671444) (lf 1941675) (lf 1941675)) (lf 3457387))) (node (node (node (lf 1368199) (lf 918833289090400308) (lf 1368199) (lf 1368199)) (node (lf 3154468899) (lf 9371981916323250487348) (lf 3154468899) (lf 3154468899)) (node (lf 131955422757008) (lf 124808529838128) (lf 131955422757008) (lf 131955422757008)) (node (lf 1859795) (lf 936838892781600794) (lf 1859795) (lf 1859795))) (node (node (lf 783713206178758790) (lf 117656804573262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030849681) (lf 9371909862027747311674) (lf 132503030849681) (lf 132503030849681)) (node (lf 12765696388745191309338) (lf 882782497342128140) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304291885296) (lf 6789194542823244169252) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 50031738740763) (lf 918821190502891550) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 9298194966416557129828) (lf 68723570860085) (lf 68723570860085)) (node (lf 1044961022799544484) (lf 6789194530728616263694) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195205) (lf 936856487249608764) (lf 3195205) (lf 3195205))) (node (node (lf 270361) (lf 8412553062806469427246) (lf 270361) (lf 270361)) (node (lf 1035945575462789254) (lf 1022407285433204758) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693645) (lf 114362497417236) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 1253509) (lf 112159112134710) (lf 1253509) (lf 1253509)) (node (lf 11879669901) (lf 1135019264605519926) (lf 11879669901) (lf 11879669901)) (node (lf 14698569875) (lf 1022425979681292348) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 936838893184253984) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 1144031962022789206) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 1080976068271784012) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6241869901) (lf 6789194529629104635916) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 936845490656772134) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776331) (lf 9371783745845017919518) (lf 102815008776331) (lf 102815008776331)) (node (lf 1040431) (lf 1022413881831981068) (lf 1040431) (lf 1040431)) (node (lf 62129454243941) (lf 990906276761010190) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490127) (lf 1044949475913433156) (lf 3490127) (lf 3490127))) (node (node (lf 10773348921001831055364) (lf 8855419035764380090414) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564335817) (lf 124809469181978) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 6125039690877872898070) (lf 7584210991) (lf 7584210991)) (lf 783713205641134110)))) (node (node (node (node (lf 1204357) (lf 1134993975837704199) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 8412553066105004310580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 846766896543399972) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363537) (lf 1153018271696814102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476787339) (lf 102263641718842) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 1080989262411497526) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748119) (lf 124808530018374) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 7231952427191074488352) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 1135033558995271782) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163571364) (lf 9372026965513663807564) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139652943757470) (lf 114358738911246) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293463) (lf 999902483180912688) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 8855464062964560855070) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1022425976594284558) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 792721498568917012) (lf 909421) (lf 909421)) (node (lf 3457381) (lf 1153042465382170712) (lf 3457381) (lf 3457381)))) (node (node (node (lf 303109) (lf 981880385338818606) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 8412679166894570913844) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 1022425978204897318) (lf 43435743043599) (lf 43435743043599)) (node (lf 974947) (lf 8560262110191096102934) (lf 974947) (lf 974947))) (node (node (lf 1679501) (lf 112159246368844) (lf 1679501) (lf 1679501)) (node (lf 8781442908838841073806) (lf 9371864826031473524794) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798001593970114710) (lf 140754334449752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 122059750637600) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 9297942726354516951070) (lf 3825410069) (lf 3825410069)) (node (lf 4094124075) (lf 9371981935014948159574) (lf 4094124075) (lf 4094124075)) (node (lf 59930430971973) (lf 6493974567954688507918) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244331) (lf 140752387964976) (lf 3244331) (lf 3244331))) (node (node (lf 122606352326799) (lf 837765192095285294) (lf 122606352326799) (lf 122606352326799)) (node (lf 8412634141899923931268) (lf 103360737280020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 990888681219162132) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 204817) (lf 981883683739484212) (lf 204817) (lf 204817)) (node (lf 10994520702000933650442) (lf 102259816349750) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 140752723509296) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 936852086921330714) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 126452897726542) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 9298140900131284402234) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 5903633720499123699724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 936849888569131044) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033136959498) (lf 1026907583170396190) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548475) (lf 9372081021903331885156) (lf 1548475) (lf 1548475)) (node (lf 108203214782563847118798918) (lf 7231952417295469838350) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 990906279848017980) (lf 3162439) (lf 3162439))) (node (node (lf 88521290481808) (lf 9371783754641110941742) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286983) (lf 846759199962005526) (lf 5973286983) (lf 5973286983)) (node (lf 16175177933) (lf 120960238452756) (lf 16175177933) (lf 16175177933)) (lf 3416479))) (node (node (node (lf 1384593) (lf 117656804573238) (lf 1384593) (lf 1384593)) (node (lf 12685025445) (lf 125351037091894) (lf 12685025445) (lf 12685025445)) (node (lf 14832836805) (lf 972880880249536572) (lf 14832836805) (lf 14832836805)) (node (lf 17249001657) (lf 7231871362397781671968) (lf 17249001657) (lf 17249001657))) (node (node (lf 1543675923) (lf 1026940570868416602) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834789) (lf 8412679180088710447180) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832853197) (lf 936849886958518284) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 936849888703348774) (lf 3293453) (lf 3293453))) (node (node (lf 10805797005) (lf 8855355976573503766558) (lf 10805797005) (lf 10805797005)) (node (lf 8523309103) (lf 1022424876948422668) (lf 8523309103) (lf 8523309103)) (node (lf 13282128667113555558440) (lf 1153040261392826382) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277145) (lf 122059750948934) (lf 3277145) (lf 3277145))) (node (node (lf 12148056227) (lf 8855473078959908634670) (lf 12148056227) (lf 12148056227)) (node (lf 5302231115) (lf 1022407286104293408) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 7305631311597431685142) (lf 8523735087) (lf 8523735087)) (lf 837756396002066437)))) (node (node (node (node (lf 1204359) (lf 810743593928343557) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 9371783757939645825076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 114360215953444) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419314385) (lf 8560117995003019984918) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7453250302387237781643) (lf 981886982408585274) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719375) (lf 1135033558256894006) (lf 3288719375) (lf 3288719375)) (node (lf 119311441649815) (lf 140754334302278) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 8560118000500578123808) (lf 2056411) (lf 2056411))) (node (node (lf 118208171532435) (lf 1135039056419192944) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442524836) (lf 1135026961187029070) (lf 103366442524836) (lf 103366442524836)) (node (lf 23623073824) (lf 6493929531958414721038) (lf 23623073824) (lf 23623073824)) (node (lf 3244315) (lf 8560172052492199690288) (lf 3244315) (lf 3244315))) (node (node (lf 18144022421519) (lf 9298239963929923944478) (lf 18144022421519) (lf 18144022421519)) (node (lf 14161600707) (lf 124809469083662) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 114359946969108) (lf 909355) (lf 909355)) (lf 3178857))) (node (node (node (lf 1613957) (lf 1080959577006932014) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 8412697181293080428596) (lf 11879653541) (lf 11879653541)) (node (lf 1504262753983479822) (lf 1044959919260631078) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 111830139851395718072385586) (lf 140752387751958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370651179753903570950) (lf 1035940073541779532) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 1080966172667134010) (lf 1450033) (lf 1450033)) (node (lf 1777879) (lf 127558584352872) (lf 1777879) (lf 1777879)) (node (lf 9445881521099734106334) (lf 1153040262600785952) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805780631) (lf 7527082316872943042590) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 8855464095949909688410) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 999887087736193038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211577) (lf 1153024871048380472) (lf 3211577) (lf 3211577))) (node (node (lf 720663361889681550) (lf 1026916379263418414) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217785703672605851654) (lf 124807857881108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056363) (lf 114361557778452) (lf 2056363) (lf 2056363)) (lf 3359091))) (node (node (node (lf 598041) (lf 1035926879402246196) (lf 598041) (lf 598041)) (node (lf 1400971) (lf 1035930175722176566) (lf 1400971) (lf 1400971)) (node (lf 1761491) (lf 1022424879901212728) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 1044949473094860826) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956877) (lf 138547525812302) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 9298185936127558189114) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 6493974566855176880140) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 1153024869706203172) (lf 3547567) (lf 3547567))) (node (node (lf 14698143899) (lf 1144001175226859550) (lf 14698143899) (lf 14698143899)) (node (lf 483383) (lf 138001326563388) (lf 483383) (lf 483383)) (node (lf 128108608413863) (lf 936852086116024334) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 999917877149237308) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 981880382318821422) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 124809469149206) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 140753058463764) (lf 1941733) (lf 1941733)) (lf 3539325))) (node (node (node (lf 1646761) (lf 126452763508790) (lf 1646761) (lf 1646761)) (node (lf 15906349233) (lf 139646433083446) (lf 15906349233) (lf 15906349233)) (node (lf 14765670596) (lf 1044938474623098940) (lf 14765670596) (lf 14765670596)) (node (lf 17248887001) (lf 8560036935707285307424) (lf 17248887001) (lf 17248887001))) (node (node (lf 12013723795) (lf 1135026961791287386) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 9371909871923351961676) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353229) (lf 1153024868095590412) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 936856485773213734) (lf 3244303) (lf 3244303))) (node (node (lf 14832328845) (lf 981871586225799198) (lf 14832328845) (lf 14832328845)) (node (lf 499769) (lf 124809469067276) (lf 499769) (lf 499769)) (node (lf 15638257893) (lf 1153049057485979662) (lf 15638257893) (lf 15638257893)) (node (lf 3440987) (lf 999920076843614278) (lf 3440987) (lf 3440987))) (node (node (lf 15369412773) (lf 837768490630168628) (lf 15369412773) (lf 15369412773)) (node (lf 14698520779) (lf 846764697520144416) (lf 14698520779) (lf 14698520779)) (node (lf 16175194287) (lf 8560009908611962896406) (lf 16175194287) (lf 16175194287)) (lf 918821194462494750))))) (node (node (node (node (node (lf 548871) (lf 981871589245796382) (lf 548871) (lf 548871)) (node (lf 88858040197222780681601030) (lf 1026919677798301748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 124809469231136) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 999890386807996438) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 138547525812278) (lf 2885787659) (lf 2885787659)) (node (lf 846773498378748044) (lf 1144031961552699446) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 48934106488855) (lf 140754334220348) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999036600) (lf 936845490254118944) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10182836929063844724740) (lf 1080989263820882020) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 9371927886321861476428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610245099679) (lf 122059750473740) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277077) (lf 1153040263003439142) (lf 3277077) (lf 3277077))) (node (node (lf 14832607373) (lf 8043744273325080887326) (lf 14832607373) (lf 14832607373)) (node (lf 401441) (lf 1022399588314824718) (lf 401441) (lf 401441)) (node (lf 15638257833) (lf 972859988789870612) (lf 15638257833) (lf 15638257833)) (node (lf 3408225) (lf 140751985573976) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 918829990421299246) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 8855355988668131672116) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 140754334023716) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107210014896) (lf 936857584211116054) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1207006482650996740) (lf 1080966174076698682) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 97318524477583) (lf 918836583800078394) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653068439) (lf 127558584238184) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 7305793446681575456800) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191810515078) (lf 6641611579735509680158) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 8412697199984778100822) (lf 1515577) (lf 1515577)) (node (lf 811075) (lf 5903651735997144842254) (lf 811075) (lf 811075)) (node (lf 3260709) (lf 972891880533196848) (lf 3260709) (lf 3260709))) (node (node (lf 2080595983) (lf 7527082325669036064814) (lf 2080595983) (lf 2080595983)) (node (lf 13490495683) (lf 140754333843470) (lf 13490495683) (lf 13490495683)) (node (lf 1941731) (lf 882795691481792532) (lf 1941731) (lf 1941731)) (lf 3342697))) (node (node (node (lf 581639) (lf 98965106638900) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 9298185932829023305780) (lf 15637881001) (lf 15637881001)) (node (lf 131955422757064) (lf 1022420481317765168) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056419) (lf 999887088541499418) (lf 2056419) (lf 2056419))) (node (node (lf 711647915559436422) (lf 1144026464464650316) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879702673) (lf 8486466146488078221370) (lf 11879702673) (lf 11879702673)) (node (lf 1794139) (lf 1152999579327774732) (lf 1794139) (lf 1794139)) (node (lf 141304359002353) (lf 1153049058693939232) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14564139161) (lf 9297969747952281223198) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 9372026973210245202010) (lf 1548349) (lf 1548349)) (node (lf 1062977070778040516) (lf 936839991487938574) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522881) (lf 1044949475108126776) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 837765193437495342) (lf 1318945) (lf 1318945)) (node (lf 963880284776317062) (lf 17181728788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389533805) (lf 1044938474622779412) (lf 8389533805) (lf 8389533805)) (lf 3539315))) (node (node (node (lf 1384583) (lf 1144013270325116980) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 963882476215304246) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 882808887701962812) (lf 14430134467) (lf 14430134467)) (node (lf 2089207) (lf 6493992592248802672672) (lf 2089207) (lf 2089207))) (node (node (lf 11879456909) (lf 1135024762768031830) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 9298239979323086733370) (lf 12148170899) (lf 12148170899)) (node (lf 9224362949183415074970) (lf 8560009903114404757516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 1044949473765949476) (lf 3260681) (lf 3260681))) (node (node (lf 14698373275) (lf 8486340030305348829214) (lf 14698373275) (lf 14698373275)) (node (lf 450591) (lf 1022405085738827788) (lf 450591) (lf 450591)) (node (lf 9076843046387410583718) (lf 936857583674245134) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408207) (lf 1153049060572987452) (lf 3408207) (lf 3408207))) (node (node (lf 8338730055520019054755) (lf 8043744282121173909550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1022424877887946778) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 999883789738131478) (lf 7584211047) (lf 7584211047)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 1080950781048127518) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 837768491972378676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601153036) (lf 1022408385884373028) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662138928) (lf 936845489583030294) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9597722763) (lf 918836583665713159) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877562298508) (lf 1135026961187029046) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12618104419557713788950) (lf 1044959921273897028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056315) (lf 8560081971703559094304) (lf 2056315) (lf 2056315))) (node (node (lf 1243022086067363844) (lf 1144039658738401380) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 103916265447603) (lf 8855473095452583051340) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610177982622) (lf 140752387670028) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211543) (lf 8560118009296671146032) (lf 3211543) (lf 3211543))) (node (node (lf 990895282853200012) (lf 9298140884738121613342) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 3825606689) (lf 1022413881966198798) (lf 3825606689) (lf 3825606689)) (node (lf 16175145161) (lf 140747823333396) (lf 16175145161) (lf 16175145161)) (node (lf 3514795) (lf 127558248693864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 963865983540641797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1026919677798498356) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 1022420480646676518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818463007429755056) (lf 122059750555670) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13758472331) (lf 1144016568860000314) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 8486421110491804434490) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 17181573243) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606910172) (lf 8560181050895361425440) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3825410071) (lf 8043564129339985739806) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 9298185951520720978006) (lf 12416622745) (lf 12416622745)) (node (lf 1859779) (lf 999883789201260558) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 1153040263674527792) (lf 3227943) (lf 3227943))) (node (node (lf 122606352326811) (lf 8486313017503677579310) (lf 122606352326811) (lf 122606352326811)) (node (lf 13758963909) (lf 124805710135316) (lf 13758963909) (lf 13758963909)) (node (lf 1958115) (lf 828759092217905172) (lf 1958115) (lf 1958115)) (lf 3285391))) (node (node (node (lf 1630343) (lf 98964972617780) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 9298239976024551850036) (lf 3959808043) (lf 3959808043)) (node (lf 131955422724240) (lf 1022438073504071728) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859763) (lf 936845489851465754) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 119855693643854) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 8412697184591615311930) (lf 16174686377) (lf 16174686377)) (node (lf 104576584816600607743361050) (lf 114358604693516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 936845490522554404) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 86866653528094) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107765) (lf 9371981942711529554020) (lf 8389107765) (lf 8389107765)) (node (lf 1062975421309026468) (lf 936845489046159374) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227973) (lf 1153029269363392572) (lf 3227973) (lf 3227973))) (node (node (lf 270353) (lf 8486340039101441851438) (lf 270353) (lf 270353)) (node (lf 1035945575395639430) (lf 1022408384944848918) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 972886377069330452) (lf 8389501005) (lf 8389501005)) (lf 3219847))) (node (node (node (lf 1384581) (lf 8926117942) (lf 1384581) (lf 1384581)) (node (lf 12684976293) (lf 1144026463994478646) (lf 12684976293) (lf 12684976293)) (node (lf 14832836819) (lf 1130512370738184252) (lf 14832836819) (lf 14832836819)) (node (lf 17114783959) (lf 8560027928508030550048) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 1144031961552699399) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1135019264605536332) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 936845488911941644) (lf 8389369947) (lf 8389369947)) (node (lf 3195149) (lf 8560081975002093977638) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820747) (lf 918821190637289502) (lf 120407194820747) (lf 120407194820747)) (node (lf 1040415) (lf 1022418279878557708) (lf 1040415) (lf 1040415)) (node (lf 57731273498665) (lf 122059750490126) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424599) (lf 140751448604740) (lf 3424599) (lf 3424599))) (node (node (lf 88255274414891845003001860) (lf 9298140893534214635566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 1044959918455324698) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 6493974572352735019030) (lf 8523735143) (lf 8523735143)) (lf 810734797835190277)))) (node (node (node (node (lf 1335429) (lf 1134993976576671774) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 8486340042399976734772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 1022420480512458788) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 6936804516513626652694) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624270987) (lf 963872583764852794) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 1135032458745249846) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110881991) (lf 124809469542470) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 7305739403486046912544) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 1144040757645852677) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366442524850) (lf 9372081008709192351820) (lf 103366442524850) (lf 103366442524850)) (node (lf 6241853473) (lf 140747017977870) (lf 6241853473) (lf 6241853473)) (node (lf 3326231) (lf 1153024870511509552) (lf 3326231) (lf 3326231))) (node (node (lf 18144022454295) (lf 9371972897029367824414) (lf 18144022454295) (lf 18144022454295)) (node (lf 13356277955) (lf 114358739558414) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 828750296124751892) (lf 893003) (lf 893003)) (node (lf 3408231) (lf 140752388292696) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 1026916381478387758) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 8855401024664405458996) (lf 11879653543) (lf 11879653543)) (node (lf 1504262753983479878) (lf 114360350171174) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 974931) (lf 1153040261929697302) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 963882479369502796) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866318) (lf 963872580610670650) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1777753) (lf 140752253116508) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 1044949473497514016) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972893717) (lf 9371729702649489375262) (lf 5972893717) (lf 5972893717)) (node (lf 4094124059) (lf 9298239994716249522262) (lf 4094124059) (lf 4094124059)) (node (lf 64328477483045) (lf 6789122473134578204686) (lf 64328477483045) (lf 64328477483045)) (node (lf 3424565) (lf 1153049059767681072) (lf 3424565) (lf 3424565))) (node (node (lf 122606218076311) (lf 918829986595913774) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 124807186710548) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 1044931877552914452) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 335889) (lf 1026919677798285317) (lf 335889) (lf 335889)) (node (lf 1433771) (lf 963872580610506806) (lf 1433771) (lf 1433771)) (node (lf 5839151123) (lf 140754334122032) (lf 5839151123) (lf 5839151123)) (node (lf 8389566517) (lf 1153024869035114522) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 131950321729614) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 9371927876426256826426) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 6493929530858903093260) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 8560118002699601379364) (lf 3326211) (lf 3326211))) (node (node (lf 10671579283) (lf 1035914782559354910) (lf 10671579283) (lf 10671579283)) (node (lf 1548469) (lf 9298240003512342544486) (lf 1548469) (lf 1548469)) (node (lf 108203214782563847118798886) (lf 936849887092736014) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 122059750867004) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 8043699246124900122670) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 1022424877619511318) (lf 7047028807) (lf 7047028807)) (node (lf 1974509) (lf 14899871764) (lf 1974509) (lf 1974509)) (lf 3441021))) (node (node (node (lf 1646737) (lf 119855693643830) (lf 1646737) (lf 1646737)) (node (lf 11879620749) (lf 126450682937398) (lf 11879620749) (lf 11879620749)) (node (lf 120960776290500) (lf 990895278759051324) (lf 120960776290500) (lf 120960776290500)) (node (lf 16577798361) (lf 7305658338692754096160) (lf 16577798361) (lf 16577798361))) (node (node (lf 1812111379) (lf 1035947770123173978) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834773) (lf 8486466156383682871372) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980353243) (lf 8560117989505461846028) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 8560118003799113007142) (lf 3326221) (lf 3326221))) (node (node (lf 12684894363) (lf 9298077834343338311710) (lf 12684894363) (lf 12684894363)) (node (lf 3691372575) (lf 1022425976460066828) (lf 3691372575) (lf 3691372575)) (node (lf 13282160193960348811304) (lf 999920073085517838) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342681) (lf 1044949476047650886) (lf 3342681) (lf 3342681))) (node (node (lf 15369281699) (lf 9298194936729743179822) (lf 15369281699) (lf 15369281699)) (node (lf 6107537483) (lf 1022408385615937568) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 936836693489877014) (lf 7449731119) (lf 7449731119)) (lf 837756396002066439)))) (node (node (node (node (lf 1335431) (lf 810743599364210734) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 918833285265195060) (lf 1384489) (lf 1384489)) (node (lf 130306960662733) (lf 124808529739812) (lf 130306960662733) (lf 130306960662733)) (node (lf 141303419314353) (lf 1153022669743390742) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1155085) (lf 1026922978548154426) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 1144040757645852726) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415255) (lf 124809066971224) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 1153022670414479392) (lf 2056379) (lf 2056379))) (node (node (lf 711652314142883974) (lf 1135039056553410672) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825655847) (lf 1080990361923141710) (lf 3825655847) (lf 3825655847)) (node (lf 23623041056) (lf 7305586271203111387150) (lf 23623041056) (lf 23623041056)) (node (lf 3277083) (lf 1153029268558086192) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 9372026940224896368670) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1044959917650018318) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 972865486348091412) (lf 811083) (lf 811083)) (lf 3211625))) (node (node (node (lf 1105927) (lf 1135002772535476270) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 8855419039062914973748) (lf 12416524453) (lf 12416524453)) (node (lf 1504262753983447054) (lf 140752723427366) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2056439) (lf 6125039693076896153626) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044522893318) (lf 1080976069681348684) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703087) (lf 1135009369000886330) (lf 7583703087) (lf 7583703087)) (node (lf 14564384969) (lf 17181728990) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619886) (lf 999920074293477408) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12416393367) (lf 810734799580200990) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486450858) (lf 8855473103149164445786) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 107598382910851810972958756) (lf 8560009904213916385294) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277113) (lf 936856486981173304) (lf 3277113) (lf 3277113))) (node (node (lf 999887088878043286) (lf 1080959575597170734) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 98531217821732469624815622) (lf 15235416084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 140749836845076) (lf 1663147) (lf 1663147)) (lf 3391859))) (node (node (node (lf 598057) (lf 1080962875541815348) (lf 598057) (lf 598057)) (node (lf 11745452195) (lf 1080966172666970166) (lf 11745452195) (lf 11745452195)) (node (lf 1794259) (lf 124808529903672) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 140751448260634) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715087) (lf 139647037456462) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 9371972912422530613306) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 6789122472035066576908) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 936856485638996004) (lf 3383707) (lf 3383707))) (node (node (lf 12550627475) (lf 7527109338470707314718) (lf 12550627475) (lf 12550627475)) (node (lf 483375) (lf 1022395190134030348) (lf 483375) (lf 483375)) (node (lf 135805189808295) (lf 999902480899211278) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 1153040264479834172) (lf 3375437) (lf 3375437))) (node (node (lf 11476967587) (lf 1035923578652573742) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1044959918186889238) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 5903651740395191353366) (lf 16980484301) (lf 16980484301)) (lf 3359103))) (node (node (node (lf 7379454317793767374980) (lf 126452897726518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906250893) (lf 981902372551442486) (lf 15906250893) (lf 15906250893)) (node (lf 14765719748) (lf 1044959920737026108) (lf 14765719748) (lf 14765719748)) (node (lf 17248886969) (lf 1153012774809681952) (lf 17248886969) (lf 17248886969))) (node (node (lf 14161207443) (lf 1135026961925505114) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 8412697194487219961932) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810637) (lf 936856484028383244) (lf 1810637) (lf 1810637)) (node (lf 3260687) (lf 1153030367398641702) (lf 3260687) (lf 3260687))) (node (node (lf 14832607387) (lf 1026907583170592798) (lf 14832607387) (lf 14832607387)) (node (lf 499761) (lf 1044959917515800588) (lf 499761) (lf 499761)) (node (lf 16175145191) (lf 720658405899026452) (lf 16175145191) (lf 16175145191)) (node (lf 3473755) (lf 1153042464174211142) (lf 3473755) (lf 3473755))) (node (node (lf 8412526037914533249156) (lf 918833285130797108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 1022420480244023328) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 1153009475603660822) (lf 17114718439) (lf 17114718439)) (lf 86870478929950))))))
set_option maxRecDepth 524288 in
private def p30087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32064528363123530c66618c410aa63272391d09f0c8e18fc2d88723211a42542c486270c4a151c3438549048603bc01e807f1fca30c434f8c8718df0d3c1a581fd109530c62d886470c7e158c027869f122a22b4618834903fa2192618cc811862154c6375095a13e16c484b90952143090c2c88626a13f18fc2d8858f0c4a42761f68684a12b423439185bd0b624254315909d1212242c03f80e90519427634f8c8718ae0d2c1c688a1113e303484cc0ed00fd425684687230d3e4264643834b1142227c84a5099a11a24244859094a12f1c8c31f8687190e31941c4909718ad4246058828ca11b1c8c31f869f11e6321c846868918ca05141c58c0ca11b1624197908d15ba0d24523508d865e162465dc34f06962852479c63f0d0a051c34347238c7e1c8c344909911e6051460648f3a13218fc39186870b1e1644848908d181a32c447981851975426631f87230d0e319484c8cb0a13712f428650998c420e3c62b48f38d3a13bc479844509e62bfa7e5c4c50d1123ce47a88f300fd32d67e986e28e471c8c2bf9091196a426462b82c904ea309c1108fcb1881426611182291882309c1898ffe996b1c8c341858f2122426465a8c0d030a426a65acc5701b632d409d85b10c56426c5e48033196a192423d803d08320ed41cb8c9d02fe011c1ea8bf300c203dc373c6e702121ebc383509b8c9211e284cc723212f1884658509585a201fa391c63f0b62181c31386250d0a090c07783ed028e330c13d82751706309c018822d212a15e43cf87cf0e4607cc1778330a12b0f5c1ed8c9d1926013c01e807e8e4b1f243925093921a243c03f50918c8e16c42c4862704ea1522847c0e300fd423634d8b550d3e0d8c56e508b828e01fa844c465073a0f1a843c22903d5421683284e70b8211b4235825d21070964017508181da075403d844ea0ff056c7d4c3551f5141f617582e907f541ee34d86030d7d41e634d866d0bfe1afa7e3c51d1f8e1de283bc69d09ee1aba129c25303d53ec634c8fb09f3b03ac0ea476f8f961dba3c7c45f1f391db63c7876ca0eb051c121907381de01fa3cdc7b90f3541c622a84c8829b1a5c0a684cca0df1d84836c7d50f0d41ae3e887658fc21d922acc5250ab141a632d85ef0d6d419e07080c6a0cb16dc32684e6a0c70eec2aa5061875200ba82fc3eb00fd41761fe845f09ea139a7d2c69f1f460d0c7d282e905d640c238cc7cd0e31400e80180609f471a7c2df826504ce3e8a3a0c7830e81123e22a848ea0b7175431247ad8bd21ada2d1c7ad0b4541662fd86bca0af19bc35e505587763e02817c69f0ca20ba4175902f09d1414e34f84e30ca20d1236cc6d90fa51b7e36f87d10d4d414613085c0a09f194423c504d8d3e0984301833f0c8a1b0a824c5e32091412e12d8355209302d414647df8fc21de23c6c1cb0a391dee34887df0fc61b7c36c87d10ef6412236dc6db0f19412626684cb0b2e18cc352504781f6049a822c5e92087197c35b504188c2118c017503f8d3e1b0a259c7790dbe1ec430644ad8966190c256503d847608d42a4503b8a5a14c410b47a98dbe1ea42d147818db61e0281cc5cf09e240de349844d0d4a40d63e886df0ef21f7c3a3444d87f217cc34986310c661adc22684c8a0671f543bd5031880640be200802e87f70ffc1fd802e889b11343bd502d8a5e14c4017502b8cba1ada814c7d90ec71ee43b1502782d205b401750258fa61f543d950239f561ec2810c45d0961407e2f18feaa03b0fdc34987e30db21dec3ef86df0fa213c435286330991403634f900ca037098415b5019816a0a2a804d0090fbd405e3e587988f571eac2d14559877615623b8c79b0f721dc280ac0e705a5404e2d1877f0f721eb2808c0b5051d1ade34986b6a01f132420787790fc21d7a806c15b0689402e3bc90098fc21f42803c2150c020862802c04d042a18047e750038f5e1b9a800c39707910aa6026855b0552085a7ffc03b046a07740ff4ffd88ca138a7fdc2e3067d3fe67fc8e8104663a3a7fcc22f04623a727fbceb307ba3ada7f7c04f1fdd3fd6295852f07693fce7f585c10d3a05ca7f6cfed1d6d3fc67f88eaf07a63aaa7f8c3d707b63a9a7f7c39b078d3fb61ed8ea89f3f3e7c1e683df07c210a27f5c69f04b617027f4c14707e23f92732ce651cfa08847374e65844e08b47324fe7844608c473e4fdd809a3f72733c231045a399a7f2c04d047201fa7f1c4dd0b813f8612b85e31fbf0ff42e04fdd843200b41e54fdb87c2113a7ecc04f07ca01fa7ebc52d0d3619b43294fd586360cc27e9c7cf0e453f3e11a8fce9fa3050c0ea4fcf809a077410c4fcd81ce03a47434fcb809a08dc10d47558f9a1d520b7c3ef00fd05ae0b5816f005d3f263f087429f8f1f843c2444d8db21f8a223c44700ee11327e2c3f5081d3e867d084e89f870b8c18d4faf8d323eba7e0c5e10d320d6c7d74fbf8a56151a7dec7110f921bf27ddc69d07fa139a3a3c6930be60fe435b863709911b7636e87469f730fa43424fa78d323e9a7dbc1fd1f6b14ac1d9854e9f671a7c12d83429f6314043574faf8a021aca7d6c6930ef21dec36f86d90fa21f8c35285950d6d1eae3ea87aa9f571f843ef4fa984b60d027d3c5e10d653e96273865106853e8e2738fa188d611b40174f9f87360f3a7cec4f709c13e6e1fa83bb086d) (ReplayFast.packedGroup 6 0x1ede34a90708f5f00d484347a78bc640423d1c3ed089114ee291853a8aab14942aa41f1806a07c20f6c03503d907be01a81ee83d700d40f543a3806e0e8a1d0c03707410e9601b83a4814b00c405240a180620282051c0310145029e01880a68233010c08c41178086045a08ac0430229042e019810a8177010405d40bd808202f205fc041017d08260228208841701141054207808a081a107c045041d043e019810e83e700d40f9420d808a0832086c033021904260198108877b011c1de43bf808e0efa3b0c7d50ec11e463ea87908dd31f8437446d58f5e1b523a8c7af0ea11cc63d787308e4f1ebc39346f38f5e1bca3d0c7af0f451bfe3d786fe8eb31ebc3ac46d38f921b4a3a7c7c90f411d263e4874e8e5f1f2439747118f921c42382c7c90e091ce63a487388b471ee42d147938f721eda39bc7cb0e6d1d4e3e587928e8b1d143a947a58e8a1e9a3bbc7450eed1d763a2875c8f071e0c3d247338f061cca394c7830e511b463e786d08e9b1f3c3a6471b8f9e1c6a367c7cd0d9d1cae3e6872a8c7b1f1c31e47358f8a18f2375c7c30c791ba63de863c84ab1cd412a40618dd60182371c6e900c11b8637180608daf1b8403040118dae004236ac6d500211b4e36980108da31b44008433b8d2e0cea352c6910d491ab634886ac8d571a4435544cd8d2a1332268c69509a1132634a84c889971a5426544cf8d2a133a29ec5230a7914fe291853e8a83148c2a050b580924402852c04b214942ce34d90b2a1631a6c85850678092419a825c52d21691a662f1904a8d1f1a643475089809e42227d4c69f1f5141fe34f907ea0b31a6c82c50578d36415a154c2370551401611a9004a00f0134803503d8a5640f2800c04f2001411e0259046a22f17cc8154ffd8d3a3ff27fdc69f1ff53f360728fcc842b013410a4217809a085a10cc04d04310876026821c8797013c1e543cf809e0f3a1e4c04f07910f1e02783c6879b013c1e646c18d361b0235fc69b0d7d1af634d86bc8d871a6c361421b809a086a272c69d09c9138e34e84e2868b1a7c1a244e98d3a13a2270c69d09c1139e34e84e68f1f1a743c741e78a62079a064c0490191033602480cc8ad314b42b4412180960482091c04b0245049e0258126824b012c09240cb8092032a062c0490189031e02480c6823f012c08f45498a5615222a6c52b0a99159e29685668acb14b42b245638a5a158a2b0c52d0ac107fe01d81fe876b00f41da433f8d3e0cfa1a0c69f06810d0e34f83428a9714ac2a5454f8a56153a359c6990d651ac634c86b08d5f1a6435751078092441a87ec69121f943de34890f6a0bb1a7482e50db8076436a855c5d1215543062eb90c0a0cb1a74832503b809a40ea7fac03d1fe91b3e3678010a22b031404a8097812e1702083c061020e1c0c3715113879614bc1ce8652a223194c082910aa21f16e413382650ca644362338469005d442e2dc85b7013a40b2884cea51e7a0e3c78b45578bde155a883c0e32201441612b80e301d20ad47e7828aa20719043425101812e031a87fc049009a0ad287ec6950d2e2b5287dc52b0a921a1c11f90e0a1f3162434250f78d2a1a4c5a450e7a1ce43d602784aca1e714c42dc81ff051543c61fa843c9f733d2c1c78ec48a8f3ee42a350ef8cd612f434450ed8bea17bc4fb50eb84b60d540ba828ca1d312f425650e78cd612b4257839d0791439622e847aa1c7050409f8688a1c31a1434381470661437e2398652a1bb117c32950db80ce007c0ff506d89861a1236fc6910dbd1f4e83687d2a1b319542e586a78d221a9a868c52d21a1434e86090d2a1af199c83d50d59dba372417f8f3ca18700e41a3818890cf00ec8618866a1a7434c1b6882186d22082869c68f216622241b288428d531a4435450d18afe19a485a50cf84d61702866c57f0ed717e431347438f721daa36fc6df0e85124e2498652a1971a0c23d50c98b7e10c2863c2ed0ca5431601d90c385c60d4c18d50c1807200ec1648257051542fe2da862aa17b194423d50bb844230f2620cc4100c142e61528344a16f018462080a6a16b17e42b150b38cce42c62fd86bea15f00f423d847d096e13ac28c50ad88be13e423e47798ef21f843c28518a15714ac85547998f321f2c3b450ab8b12151a479c1cb1d891a3e658868f007200ec47985bd0c420a2a854c4bd09551e563dc87948dcb1f2437280608d1f1a3c6584cb580c232d40f5509f8f261f2c3eb5097827e01fa613cc3117c61a22386c7cd0e192f8e0a18c268f7f1f543df863c8e4713bc81b468f8e46425c479856b213e2f8c32a85cb0a461a3c324847b08f20e7c275853b0f261f2c3eb86a48dcf1b9c03047038f9e1c0a632c0610142310637786e297c718843418be301da31946208c5697c71a0c310859118ca315c5f1807f028a31061c78c0c97c716c402485bd009a0ad40258c6518ae2f8c5d38c4106460a6c41150a781ea045a852c141023d324e6498aeb21470db44e94c9386c6324a84bc69b0d3e327484acaeb211b0d745524cc38cb21f063e587c10c791be63e686f8993b0d8c1b48a608ee3198424687710aa9324e1af89fa8ddf1f3c3774c31828a309e075807e91e71c8c84f85b10c4e1894479803b007a330c6138539192523ce077863f0d0e090c479807f1fca16c4323863f0ac6013c34d869f1862)) (q (ReplayFast.packedGroup 6 0x488637786faa43f042c8fa8116a43b01cc224521b85ce00ba90cc0f902aa045c388871ca42f021405081550e321bb290ac08f01ba031a909c23d03fd484616b8329060d483e0758fd0a0bf00f482f4b33958e0d2c599520da08211ea905d09f0a75482607c8114a40f03540698e869b4f00cc01b80351b4d481639486e28af31b8c3c18578a21b44342575203820a00ba80ec3df203948060ec81eaa3ff13fc23c51fd84b60d028fdc13d024947e606f80caa3ef042c8fac7030e1d47ce1169002a3e33ecc1a086450b6a1afa8f7c6f30e0d47b603982d2a3d709841a251e9a0061dd425d51e78b9e1aaa8f2c0fb024147460ca91d0a39709848e5914ea3c7096c1aa833ea3c312dc8c051b9a3720cea8efc2570519477612b82b6a3b7035c05351d98c061b0a8ebc1fd063547561a98ffaa3a713ac7e3515986a64562887c2e3221e3fea8e8c3670299473e11e82d2a39b17fc2b451cb82fe0d128e4c33d0ca5167e2cf84c8a38f0d140bf833ea38b199c36051c3811e00ba8e0c6690ad146fe16b86570cc546f60fe831ca297173c8a551bb83fa1522331c5250cc61f028dcc5a1099946de05b82b6a36b049c82380fd1f6546ce37487d0a36302e42fb90f0a31716fc146448f82261994247516187f202e42fb843ca2bf0504092463d8e7218f24acc239043505364ac916122be05328c4c45d08f1461e80584cc9efb38e42438f7ca2af0ea423b44f5816a064a0a6caa1029a461c27a845f09c20ff42238a6b09e63e2227ad18715422a34277895909ea46bc541918909de46c48c59156a363072c2779196a35f117425e8478a30f13e48c351ad80e611428d5c2e3062d461e4ac8a8d09d62a840e584ff14d60fdc2e791ab0c66195c32a84c914162a543c087db230d46ae8939197a32e1f6a8d4c3551f65469e09e811ea33b17cc8ce90f0a34b1c0c37051a383fa46862ee854e9f4b059c7d2517b87fa3eb2359c35b0d6505368bd814d1542457e36284f4829b05348af8958a33f096c19f519d834214728cdc3fd09f6139a8ccc2e30ca5457e8af84f314d641740b3836114bd457e0e5915f232e1f6c35486ab0cae19542e185cf14162a547db8a6aa32f1b6c28e51958fa6146a0a6c14d0a25464e2e586550d49053627a814d0d8a2a82066c0950199464612d8ffaa31f09948c6c2672081462e32a8a9520e20ecc33e847ea31329ac89b911f0b9e1e0432b86550fb6282c54a91878d560d1c1a581fd1f86297a0a6c14d12b146160fa8288a2eb19a48ba513587fa44d23c7c78f0b5641da35ec66d0bfe1af27d6c5e3016a10ba2cdcfad0992165c2cd86a520121ada8c1cfab0992166c35b51818ad61a128bfc56b076e15828bac57d0ac2159c2d28601207b40f48ba8214a2fb117c23b44f589ea45ee551836f12b145e680486a6a2ef18042b0517583ba15228b9c397078d45c62799127220b44143ed44f5a0f213d28b7c4f309f23e32830c2e520c211f28b6c5ff0cda0f8c1f88560a2d7117423b516988ba194a8b2c23b04292a6e1cf847a937f40cc26444f5953629e427a89bf22ca2a0c1dd8f8107c23e428b3c3a10e8a01827ecc5d90d5d3af61f183e50d0913d627a8aa1137e01ec03b89590bbe111c0ea81cb1d7113d64df807b15364594541812509863af4551851120d21f8c36c84f514d613cc2e7915f0d5513d622f83af09ea11da75ec4c300fa01ec03b888112b2199c8368fd903aa072c75e8eb1090e37fa8b2d165137d151e2c58546a2cb19ac25f845d20da0fac23d512385ea14f239ac7810e69437604980c4a0af03ec82ac13f023d26fe891905512b2448c8b0895920ae29e44df90dd017201cc0658d7aa2c7091c2c9512392b2448c8b0c36f1545457e1a3834f0696282c52f816722b30b8c7d95123a24625642828a8d22b22a842ef8a6b09da111c8aec5011f19456e1a98342a2b314140a6ca8d09de29e41fc81cb1f8e05342668a5f02963ea28abc5e30d521a941a3834b069e172c52f8a0b152a02d412d81fd051d4556121833084bf0adc15c825f0431454e246876f0ef9454611386e4a29f098419f514d812603327dccfb91e69452e80586aca293117c27a83b308ed451e36886faa28b19ac2608688a287024c83351418126031a89fc603227b199c35e513b896e1a3289cc3fd09ea138289bc4ed07ee1eda89ac4f52267117c27050578c06415a82aca7915362a0c1e69054a26313b4879512f8bc21aba896c52b04ae44ae2ee85c0a253095c2e0512789e644962e786a4a0e3176c8385123953629e454183bb079a25640e58eb121023de2890d00b0d51447e2e784f12202447680586a4a237038c06551198e861dfa88ac1990a39441636d85188bbf177c28186aea203115427890f387ee132286ec9bf12b229e405c8d7b0196033406f802301263b1408f8e61032e38f285ccd41033e349285bc2450b25429e1fc84c8a10f03ec08f508587ee1332838c3b31f7d1da63b4876f0919418e07080caa03b0e5c1e550118bc23ec2807c6cf0dad3e8601890b69f3f1a748424f9b8d2a403a5f1c04922291f8616391048fab14ac87947718a4a1dc23e7c69d1f41151e29585468f9b198483147cb8b8e40723e4c04f1f3d1f1e2f88f9a8827104c22445578a4a155a3e2c69d21b91f0e34f90b88f7b010c85347b984862f8a129c03504a5) (ReplayFast.packedGroup 6 0x6bc0ea538f828a03b40ca81d4a71b16242e88626a7174a3c09053898cf6194a9c3c673251d4e160a38fe4a7071b24859537d8dde1d349be538188be138a9bfc81b103201fa9bec409074200340515253808e494a9bdc015003a01fa9bcc1e105d94dde009801b00fd4dd61888652a6d706dc9b5537380e601d41878330a6e30fb40768448a6df0e641da449787da125c1e34725808e0e548b341ed80be48c40f687250e4e1bc438380a1001204229b6c31103fd48b6099922ca6d712649b253698a8a0ed29b3c2a301751b9e01986e6a6cb05048f2536388ba12d29b0c03901ca01fa9afc3ed08a10aae3a68756854b0a9415585c0a6bb03dc944535b836e47929acc487022d1b8e07b82ff0215082e02283d70aa61b8c399820aa6af00d4098804307ba47ca9aac4a101fe04829a9c3cd079e01dc01380c8a6a308840ec81eea69f117425e847aa69b113c224934b8baa10c29a4c095054a03229a3c3df22e505be077816ea68b0a9c10b802501914d0e04580ba988f4d0c623838f18b54d0e1c5838d18854d06049902ca67716e499d533f8092018c15d82d29827072c49d4bb7976e304c62d830317654cf60698b98a6770a3c995828ca6730bf409a810aa66f04ac994c0f502294c9e9938ca6a1774ca485d8c22a66b0c0c90053338e0e0422998c03b00720a3a997c0d7265b0214050532b8a5614c49094c17836a0aea5dbcc17176e0bec5d64c1785fa0bfc60b5329845a089c607532787b6322a65ac1d9196931b62a98c6ca6474c8c370532581ae2de291bc6e50dc21bc43819236a6471c0c0875321806600dc5dd531f811e0322614cc2918a6088c61e4c298462089c614530d87c64c3298ec62122c54bf6295853125f94c6e29c8c00a63304b408b5317808e010c5ec53158c821934296852f079212c2989c52d0a620862988c52b0a6209040ff530f88aa132a7fac5df1fe94c36296852f092e0f2a985c41926130f9c1da530798462f1417f8c60a60b0f9c074841d08a14c0e609853918b949ce0749272a603051c03f8243047e0a2a97fc0e908913af63208ebca5fb08fc0ff52fb97f62fd417f8baaa5f3302c631838f18a94bde1648626a5eb091c19852f380f601e42c9529387de18843bac0ef089d1d660b28161005d128e02184a31a49157e2d285ad056d157625d87590ee9128e5d38ba3008e01146b48d4b094615742af86850d0e127494952f183c60bb289dcfff1fbb17747df44a3808a352c0238d69174e2e8c89d82190052078c2518fdd024548d60a09234a277011c6b4807d00f244ec6ba849d079600ac091513b808a352c11c823b22754bbe22e8463024512a63a887748947128c2548652a5db354c1c78d5a9fbb01ec03c8fdca5d708e410c52e98cae19544d652e783fe3ffc1208562a5cb0ba4132833ea2cb15a48b28560a5c7178c14752e18cea194a96fc0e5085d4b76025804903894b6e2bb87830e1140be328902e8f9f16fc13282670f9d4b6622a84d0884b11ec2128478a5af197422a862ea2974404278914aa2f345e435b52d588aa4b52317c4ef0b3518b631785a50c591f3629287cc89a7194426984db1f460d1296ac4ef20171a9480590a6a5a70e0478a511587f217ac2e384ef0d4a1f643e887db0e861f7c36d843d222a1332968c5050d854b3e74383831d314b360e592cb822637ea964c13f02494b1e3ec87930c1140be2748403205d4b161fa8436a58715ac304521b84b2097490d52c18ce2158231ed21105ae18f295fc64308c21a1495ec3eb07694aee1dd91170fce4ae63a18436a56f13bc85392b58f021f6c355477187761dc2959c3b321554ac62b59070a55f077410a518d8ca24a2c8c683429f6f178c7db52ad87fa10041da52ab83fa177414452a98f221eca953c3ef089d4a960a292a381da07523e5c5e90f961ada950c2e7062d4a7e148828d03ea0974017529d88be13e423c529b8cae0d34353529982ce41728ddc5dd2375443e34f910ea047408c30452978546081a94ac2ff03d54a4e09f867b2523048c947c0ff01fa194a946c0290362469a8e0c0f5021510ce8e08592885710cc2d5842aa5170ba41328342a5130f4c1ca810924b60e82943c55304114a1601683b503ee4a0e2ee8548a5030004051527f81ae00c402180f50dcd49f62d685bf085d1c5e3ae8716a4f717fc361527986da0d7c1b28a62a483490439052778e8a1bda93ac0ef08a149ce2108450a4e303a422751ed80f247b2007c115001e081a937c0ef24db0fb4227526b81c6113a934c2450d0d499e37d86ef014149961698243048a1a32931c45f09f20574271517b89f645ea930c3e50799497e3218478a4bb16942d9842ea253178c894525b8e8a1c2a92cc1372459495e03e8075089d42761f7909ca4ab0814782525387ae1b92928c0ef089e493e03e82d2a49b171c32b834f0d4d492e20a84230b8149261158035008604bc801524780aa015c3a0832aa48b11c432952438bc610c2920c72b041148fe20e8448a47b1c1437e41018202194a91dc0f5021148e60f081fe8e5312f41e546f580ba016402f81eb0e521c2437a923782160024050523180ba0164005800f246148d624e8122a4671bc40505231814247bc084522f83b207b2916c0f702111cb6377872ca45712941e352298f7a489e38792258e060422911c7290e11))) (q (q (ReplayFast.packedGroup 6 0x53062e894c0a9a30fbc22454cf84ae4aaaa66c15d09d1532e11d821aa99313aca5554c785b20c2aa62c0b70575530e96885b327ad53062bd8626a97f17dc1fa87a8a97b143c36054bb8b6a0a32a5cc5d11f7d52de2eb828aa96b175c14654b38b6a4122a14c4fb285152c60c68193012205ca9a2c237268952be06f80c6a95b078432954ab82ba3ff2a54c66f0ca51b1e2e986c70d5d3ff62838ffc89d3119428284e8a94f00ec18d52d18cde4b42a52c69d0bfa3f82828c5fd20a150762fe941ca9470f9425654a18d36180c828549f8cde1414360524f80ee493aa4ec69b0c063f82a4dc50b0d8152660ad850e884f14240b88426a92f1424a0cc15d2831453e1718353229d5256164949384ae4122a2fc0f50256517aa48d43522c9523e0e3818aa91b096c3d3548b8bfe1582a1ec2bf2879522633786032909521e3c9878aa9070afca4154858a161b0aa41c5ed0c19520601e803b0a9d51fe0e38188895719bc255547d8162064aa3dc2bf0bda12caa3cc3fd085d51de04f818e8e731ce43ee5475a06216dc329503185ca40c2a39d07d0ca551c636786eca8df00e40c5546d93220d9c548515b85c6456aa35c6450d1551a61fa85a294ef17ac53b5467809a013c2b454658b7e0a2a41bc54d106d518e10387318e621c4aa30c3f7081d517e8fb8114a8bb2b648dd8a168a97176c2a550c7805600b48634e8b870a3a2aa2dc79b0f9949f61ab80b524fa4122a2cc5eb0c1150961729424a8af17fc3368562a84b0964a1254558b5616fc1475453807600e414354518b921714585544da89a25ac1af8934a89f04040b9544d86c20dac4e94fdf8baa3f7a825c6712095512e0fa828ea8930e64202544795420afc4e04d5f833a357a8c8c351232151162f5860ca88709841a04427868a16d42df86c30c8613a220bc417084e1702a20d055062d50fe2d285b3085150f62f6860aa87715f4a1cc6690ac550de552836513f550d602783c5005d50ce11c8216a86316cc274542f8ada2d62829c04b0092070a272d0530b7e1392833c2b320ce0aea817c93706ca25723e7c7cf205e0d124dfd02b08aa26fc3f1542d8f521ec2a15c5d70c55461612c91848a7b172c32a853ca0631944173903109d14f862f693e089c311ac3ac846d89c613942368403005d11ae235840109c150a61fe80b52485461e1fb84f1230e464aa13c02f009e420aa12c1f503cd508e0ad9158a843175c12d8288a83f17f412b82c90bae0acc7ff8288a83b095c2eb85c0a5c70f941e352138bc64b8c909828c8ee704dc3b9472587a61c92081c12f0205082e113820aa67f019c99f52bf88e24afa889c04f22253e6e1fb8f9a89530f5425453e18b8e4f829bec0d726f949fe096927ea57717cc95d47d58b4e1f52841c5ff210512560a08494a7f704d49fd509980964262371c1350dc54d660989358a66b088499a534581c24d12850c5d72141505e0998108a50f089c943529584564a52281c5db0a0550063369416893f050424f53f1848250029b6c23f26d94da61f59368a4030884900533b8b4e4cea3e6c5f10f9948ae1f0922a8aaf196c2ab47bd82561ef2957c235255d128e02084a2a63f037498f527b8cda49ea347c5a90d1d40160ee9004a0030f7c80050838cda459283ec2e727e11ace1fd907d02be0d0a281c5030d650eae05a852b07fa3e7c21885c102c205941d59082a3bf0b248ef50598cce4162a0dc1d303a201faa0cc3fd09f613921acc3590d61505e285927aa117090c84544a982620e5424383a5095212ea24fc49f0245125624a8122a82b1d343cf541387c20f3293bd277014d50463388566a81f01f403d8215281b00a4091540b808604c4372522f844e14e4917534981c203249a48096a81319a42b0540784c60abc04b540581c6500e0dc9140a80315140ff53ff8bae18a23a4c0370e921b9400383a0a1bb038486e53fda4621bd29fdc2ff021d4fe60cc9342a7ef16942da828883db017402c81eca7eb00841da53f3828a03b482f416f848a05ba04dc09b013217029f8c2e5005d4fbe0778448a7db038c22453eb8baa1702205c5cf07ee13c42055099827a42629f4c66f216141663649058a3331a7c8cc4feba3523fac9f3c16302be40b25f1c2a501c22f8a9f2c3f508154f8e812860ca7c30afc30553df8c861a2215cc3e107910ac615c85b505614f7629285e70f514f6e81683970ca60ba401753d98fb21e542a05355a6aa4d6c27353d788ca141427053d58b8e4a6a9e9c4e7035e13829e8c7851f56445a9e7c5090d814f3638c8700a44f03d491353cb825648ea9d9c28327654f2603c807503a94ca637e934282070cac99481148203040c08053c781064f1a7dac5db1f694f1e06880a2a78b076410353c387c601fa9e0c1b303a94efe0dd9214a77b0f841e353bb836a48529dcc75d00c14ede21092fea76b181c22353b187da4ec2148c3f124490a1e14385ad05214ece13885c0a7630514076937aa41b008c00e8015005248329b0c6790ca51c5e38b83bea44b05149b04773897648943b953af87ca0f2a9d6cfdd03fd4eae04180a0a753180c83c92eb05654e9e0d5811ea74b021405153a3848e01fa9d0c4f9273f117c273539d828a4e6e06f81d4a73305140ea53298e821c52913c12b244e4ca29cbc23906614e560d591e4a727037c0d69140a723) (ReplayFast.packedGroup 6 0x1a423685030b2615b4a2c8f930f661a0436c944f1e8d1596450806700d21594458846d0a061b142e988a90b2615b47c945d38d8a11b428185d30d8e17ec312856b0be212dc25e84f71132227422a87708acb22842b2914921361fe40328063009e013433e86cb282222a40ea8503039615b475b509ba292141c84d5149809e013444c91170cfa1b2c33987e70ace22a43c985030b8a452284dc6b52135159635a804f009a019c03484bd0bbe2264286889120ee0fd42d285d30866159495d850288db17fc336946682d711ac0b5846ca87715fca04430b8e720c2aa18c04b009e12d28a3c8d911ae00ba05ed147017940f6a1d85dd0afa40f2213c171084e19143289430a787013c9e1555982ce3ea2274c4e90b664b42aabc4f31f19531610094c4aaab04fc9ad555389fe064aaa8c4f12249553e1fc909f22321102aa6c3e1079515663308558a8e71a742db840328e551d634e84650a0a19bca3a84e88dbf02b4218433b8dbe0ceaaa5c5410ea61f5c86c54618b9e13c4a3055498b8e1a9a1cdc5690ac60e6c971426585d209941a255479c4606746b045598be215622cdc4550cba166aaa2c091005d456e0ad915aaa7f1c143698051021554ee6ad8e1f033a3a7aa9bc0451969416e2fd905a95a3172c2798ad0a86350c43615533a04a516280cc5e32031477e2eb91dea8bb0b0c37053ef8c4a4fbc31347d38fa61472a2dcf1f0a723b4a3e9c7d32325513e1be90d8a3071f7c8c153e18a1247628fbc0f5025647da39fc7270e7d4e8e8f68f9ca71b550489251b1a8b61dfa8a4c56d28b144768d8878a91470fe445149e58bd617b44f251158fb21e4c9f050fb80f601e42c9868c8a8f17ec3338546a1230f8c1e550758fb62b9636d851e95c70ea4a144ae18bd2408c3d646378b9e13b431b8631223a44c256cc6572229151e2e88589271a43e42a3862520ea1a1a568c655232e1a92563c5d72121297625e850e92cf026ca2745038a06259c1b38a5c957747bc9e54aaf812605ca50bc3ef2745273e6bd819d1c79228e2f989be8d8319743d645039f822b8c4e78a17155e173c28187d12326228c3528ad915c2195c2c4945c8a071b045728503158e3eac88b8aba942f2b8c3608ae50a062b1c4528ad125ae195c32a8a171f6e2b627ddc45f02ba3eea4e7c4f309de2abc56888a582ba4172360cae30cce1b0457086c920b254cc2e185cb15b216248dd90fa8d83171ca9986c09147228c452924d23264522360c5c70cce1b0436186031576273ca41953f0f662abc3b086d909e654dc9f255338a062b1c45188a50a122aec56884ef08aa4adc805834f0caa452650b921b15b1140e2818fc115c5140e55d9545155e140c572953322921f443ef8fab0e8e2b4423285072271452625e91932a8e2b64226914915a154cea9d84ef2a65551e8c986a515b2171c9598ae0aa8b551457285038a1641642815545957640e4a7d8ad0aa6313bc8c954cd8d96174c7d841e583ca0bb2281cabb15c2140c55784470b920fd4285866f15761b0c2d99489139e54c4a4187b12a8a533456855458eca1a54650843d05421ea2281d5450b8a171c56c850315c555162859489139e19bc360953f8d8a2b8ca4187b30db254fc277913515a1550e22e84bd095d54de1cf9536aa831f643c99482aa7f464ca9b83b315b154f631986a4aa7713ac2778ffd15a154e636291c4aa6f464c9268ad92346285aa98d53115c217a42f68ae52912273aa98d531139e17d457295358a164162a99c15d15a154c6a448ae50be62aeaa97c6670d8532d61108cb4801f1c44397800eaa5b020c05d552b824a047c335928eaa530fa401e804901c2422a105c1d90415549e1aa9522aa4b0bac1a24107826e03dc08347358d2a44dc22a87348e3f1b5438f8152aa4709840ad83408d67178c12d83550f4e02d41d981f70d6610c28d5c3532355427e22a90a68a7b14f484f9192aa430f64205521b86ae468ca9091d7075a486aa4dc0f50dcd4aae12b82c906ae4aaa7d7c5d31f5d428616790a0a483088492050518d3e41427efc69d1fbd5146337949a892b171ca2840ff81fe12529b6c1e126d94f6e02793daaa4317741ab91a303fa0a3c8eb83ad015641f2a8fc3f709da103aa8ec5d50c4d546e09986e6a3631d0c8d8548b8cda522aa8cc5d929010eaea29869d09f60eaaa8bc79328b141be28c906f27c954563c38518a433022c90c521f81ea487aa89c5c92889544684f86a4aa1f0b249ff550d86920c1aa85c39707694bde2eb85fd25ed48660d19218aa1318e489855078b921832a82c5e90c113f8634e852d0c023f82864d0c9209151a62e79468aa070ed423e55018b6610c2a7fc3e908f90d662f08358a9fb400425854fb89f252aaa7cc3dd0dc953de12b85fd05920acaa7ac5fd056953ce800847aa483076492081eea9e3095c15a54ef8b5616cc31354ed8ce218042b154eb84d209e42e054e98bf215922c0d3470ac90f0e2c086710bf20f0c2b046e9876e10da170c52905c21ba2a73c601258153961cf93e4a9c717e4338857b0ac1538607e8126a983175c31354b38bf253021d5d4b30755537e12c93f0a9bb171c35254db87ce113a8d9c5232366464aa6cc04b009206f2850c23f27ee4282a6bc3f522ff18248bf8436a9ab01d4060825e8b3f1f5c3e887c10fbe167aa69d28f024d)) (q (ReplayFast.packedGroup 6 0x169c2978feb0c514f663668b4702da309498e85b90a56169c2978c9b2126188c7f5c3e71fd60ed29bbc0d91f414c2e295852f2615424e653855318713fae20e828a993705b4326852b0a5e326c1da8c95083211e264dc16d07ce3252617cc25263a19042d7864d0b7214b40258049009e246c6368681096223c446f83bb186a0aec6174c6daad633025a3c6410c9e05b463683e90c8e14b425e911308ea2d1c7e0803d184a4c746608c3f1972326c2a9891b2abe2d62636cb47263a440a5a3c23f0d023f0497e831303d205b41cf8c25263a16bc2d3852d0d9a0cbc5a38feb212624945ac8aa518da0f9c31482c913f6081461c50938b9619549ec91929fd719342758478968f14ac11f8fc125fa0c4c0b68c25263a14b44878b4f16aa31b47f583df168e31fa646c3db07ba3232612c52d0a624baa0b6c64d27ce05b2358cc890a72306a0b6c6b1263a169c0b685af0c4e09d431280ef0486190484e852b2ae6051c61290928d6355cc0b6931d0b5e169c34086b107da1892358c14727fe05b498e85af0b4e14b4298852f0d02189431386b1048603bc10c937b26ee434c01793c3123655ae61f855319354ffe98e8cc126371a04ab94c6d8b4e16e499885af00fe0b449ff956b051130be445891b040a21125a3cc6d185d05b67e0931d02da1b34660416d8a5605b47e092fd062614b47e7803b263a1904326864f0c8e1b3423e84ff09f24d3c836911326362d4c5ad8b15168e2ce4a17c655223d4c6e2968ebd190a30fc64d834b0aa6246c1a185029d7b14ac296942e82db05b436685010c9a1a0423b4c259982324429c8c2482db05b429685310486086498e852b0a5e33046488c25187e14e45a7855319363af41e449f3a63630220b6d31d0c8216bc29585a70a5a14bc6608c91184a315429c890d16a62d3c15f9103195a27cc0a3909d0fc23f9461f85530792326a0b4c16902da40b21a1c5b90c9e0d0aabcc35d115d4c76abc867f0a5a14c412382190b5e16e429582b3195a0fbc98e557b85323152abcc67f0d06091cabd83312afa55e449bc9c306ce24daabed0272afa49e2813c5b90c9e14c42978843138621141ae89d5204e0d12abec5b9048e1a0c33f957b22b60cc2abdc64d0a5614bc03d8cad08f211ec20c83b4aaf316e48ea9278aaef0d245755575869e0d2c50e4425884a0ed2ab9c64d08f555c6189828caadf19342dc864f0b4e14c4297828b015605ec901556d87f21332ab5c03b0b72169c14681f901d201faab4c41d0769559e326847caacb14b4297849d0795558e6078539186555862e784f30d55557ea188b429fd714ac487890d0b5e16dc32785a706963fac56f555d885e039c84553e78d0211ea1a1d3e706854c6e98d8bf4aab713b45a4542fa85e2d52583c4ef09e62c1a5a1c4ef168550c6298852f28615446a88853aaaa301c403486410c9a193c32381792221529e03b80750b25513e195873f240150c63ac9064a823193c18c53d1988e2ffc5fd838917f1318e6428c630716302a9a0c3e908f146de0049416a2931a241f890b6a21f03ec9a050e98d12426e1f88592a11f16b42da8626a0b7529c8874fbb87da423a758c5c7206d228625e868491230d2c355478f8f8e1e643e646c78f661d9c2f5951321e20af48db44b58b1e164403f429f853e018c03484b5115a1b1c4589059089e1b147c846c7896a22b414f84b70d8e226445088910f1e19cc758478f809e012c71e8f810f1e122444e913109da1de2758c29f00c6013c02680690d9619f422885670a063dd41dd889491431b1c25a88ad0bbe19f483888a122922252363c29f009e012c87444b5853e013c02586c7113a3ac4232866b09693ac6363889d1d6222c414f84b7113244d444884f3112a4f4428c4eb1853e018c027806908da41642818895089e1dc444c8c6f87763dd23b8c66f08ca50c2363c89509de0a7c25b851907f2013c02587870f0a40cc7d590a70f6e1d1c2298899116219bc25a46af8cde1174a1845d989de1594a8a429f853e22522e9d0690a05159681986d9226218ccaa8429f853e12dc2ec88ad0ba618cc31884bd11321abc28c87890f0a1dbc7d5848d222e0eec2b246af89e61b1c44845d9853e013c02684b70bb212f444c877109d61abc33e86730d8a41c42b388b11122140c3c8c3f525751dc628c87870f0a40cc7d5909f222e227445886c520ed174e14f84b722e222442e986c78bb6018c03484eb09de22741fe92b30766113c21445d3896e45c4448829f220a176c35286a90b8e22a42c48c6f0a911596458846d0a050a7e0318069053e113c2b288ad0d961594456806900c60a7c2ef84488acb15940318069053e113c450804d21a2174c28145659142172c32a806300d20a7c2278065009e0124025846d0a061b2425e8899077635a471492d5113a14243fc819d03aa3ac214fc8a10aca22b414f804d21a2140c2e986c90caa12dc8b8889120b617542b586c70f2e1f3425e88988d8f172c32a87910db214ec8c9839f09d613bc21483fd1139174e32a84b7116241a48b887e311221b648c984eb09de12f444e8fbb0a290a7e4508565115a172c3488523009e013402488a90bd6174c45886c70a0619a42b385690ad619f430094591ae63de478288250f6610d414f87aa8d8f172c834856d2a2e1f9a2e9c8a90aca22b445085cb00ce) (ReplayFast.packedGroup 6 0x323c2969001007a19042d78c9103aa06543ea8191035e056c5ee8bc30d860a7c913837302d11f56033852b0a621f541ab81fe8fab193423c80ed009a113c3ea868321764c7425e9321a706143298ec04117ba2df464b8bc3197a03441eb9148a6370c8c91347d58c9e0c6432080670faa3fac3118686a21704ac90f4c918c9a11e40a280b7007a1904327864722222fb648c81d486eb0f9c076844f028a323c9858375035607521bac52b0a5e0ed4203803d0b6e19342738c9116fa4f1c37686f90e3203440418c91016e012c88580f3028a41640b481d5032a54b45f6837502a532460d98c90980f3014603852b0a5e0f9c1da8407191e2d9c9e386f10e0a4c2c3268bab08f2062c9e5936b179524660ab8918a4a71bcc05051c38a5a40028d2c6410d154526095949aa207051423c509382ee0a32813cfd11f960752812c5b71f593fae295852d1fd540360768fd09fd7188485b4ebd8a5614bc1f58cb989fe0ed265ac64d0a5614bc9a083b49967181c2c94c9b9f822c72648c4990a1d323e295852f07ce55a2645c6550b9654425f3c13d27292eee02580fb17cd081e1038bba98d303e408b4c5d91ee13bc48a4c49864a208a619c049238530663119274980314b4297954c840f081c6454be78a6214bc01c954497af08dc153903a840f3244327820716eb0d5c18b4207840e32cc60042079922317409a8b75040e30bc6194b7597ae2f9c07b8c9118ba04d460c810b0e0e1bcc6248c6919122dd2634cc49192231740c0838918d1322604280d9014130665eb8be71922317464d8135006614ac29685310a5e0bfc17e8c1918d22a7c0ff93110502312403e8c8f16ea036499686f124a60f246444bd799662f5c6004cb399220e1462e4c9b8a5614b410f8233045e323c624862107de164a648d31b1921323638193ca98b708c49294bd78c9a2f5a629c18308f924de07b893697af05e423e4bcf833a54b25c7c1b103a91cfe02282270dc1081e18f8207183207641128b8f06561cfc0f54207840e0a4c11e8c9101d60b4c3118c8a8e77002c05047218c46113a103c327153e081c1918bd71776306417f8135264201143908c91196a14ac29683d10e762934647473b87a232341eb95651911081e5dd8135044a30640ec82ff040e1cac39d832a971f0bbc9958c1905fe2eea390c225171e30640ec87210e560c7c10347218e422e3c60c81d9252a2eea5c7cb8f1892036c06c838918022dd40c08c68971f0c9c54fc64f04ea0c5c9954a4d848a187c2c949378266042a48cc15920590ace1b489b482db034c06d8b8e82d32a7c0b6852d0a622f3c48c8937056605a410c8c2f00fa01d403c81d5149a4f420b4c5af0b722f3c48c89370576314c54f816902da193c1b386dd103225241a28329221e2f4c1928c2a98a716bc2dc8c3e92332f3c2d785b9204e246461fc049009a0aea159c5af0b7214b47e7932b056524660b48c3f2af22f3c8138a9f1f8205b42d785b90a5a0d7450e8aeb069e0ca462d891905660adc6218fcf070e55bc0d88bfa987f16e4327900c979f0d940b44a9f82d20d9454f9027126d2d3e25e868a953f3f042d785b90a5a2d3c7e782b305921b3461f49198a562b7c7e08aeb0caa172c2968503057a0b24574856d0bce182c81295488dbb0d9c1ae896c82d324647e086dd02d22f3c4e149198dba05a464d89c28dbb14b454f852b153205b436e891918a615b45518cb30d962a92659c5af123214b42958a9902da16e40b489c305663f3c3208cb3068e43643ed86db0d1612dc75e8c43070a32e275ec16d1232190434584b70a562a6429685af0b7205a44e182b31f9e32cc1a390d90fb61b6c1c38cb999721482629cc610706314a48cc5af0b722464159816913851b7629685311d7a087436e89c29d7b05b432085af0b720acc48c868682d3222444585b90c9e49e41b5834502d2257265cc889111632e2660cfc1154932e627584ef28622a42659c5b90b4e0a2264dc2c9187f05b4320852b0a5a45243434c2f8a5a14c411b8218979f0b243664b4f82da50425a3c10f1687011c1eb91a4949b16e429585a70a5e0a2c0c380b5076a559a394c3e30e5124662968531122f08ec10c47dd979e2f7c2a98bd88f4b3f045ac46ddaaf630fa2bbc07b00fa0cc21c8cc0717862df493f8bdc82db3f040b68c25263a14b41c88b590aee0f9c1ef9093192915de0b6852b0a5e0ed427f816d263a0e4449286dd0a7600f4295852f08ea0fa42bb83b48dbb2d6c3668ebd198115de2d785b70b4e15dcaae862887234c742d785a707221e9436e86810c491b760b6839107d211d4617803d184a4c74320864f0c8e14b436e47a58a5614bc0b6839107d20ed423a8c2f007a309498e86410c9e191c29685770dbb1b3465c84bd222650c46368b428aef16bc2d3844521161a043134391a63a440c0b6852d20020e4229dc64d08f1109665383dd193d0e46366931d27b23fac15e82430c4610941c88c9b07ae0f54659442582da1934295852f122e0cc403d8424872314ac0b6852f07220ed403d891706610e46296852b169e19542e586cd0c0e309498e8b47217605b41cf85b70b4e10bc27591930fb21f743ca86dd0a7615dc3d28391122f14b454f85b906ba475428143919232245c1938331149a04a41a78061039e0e427f5c52b168e05b498e85af0b72)))) (q (q (q (ReplayFast.packedGroup 6 0x11d41ba8b850e1e169c65a85b7085e0724203852d0a762eb407a93cb033a1c1c98c86f309024f1c80e8b76975b081c03083e9175a325cab28bdc975b4c345ec936b17d12ea614f820700c211d41ba8b85196a07240998033080e011c1db86e107ae1c845c88b870de21c149e58b9d0cfa2fbc65e936b17bd2e7665f8be126d62fc25c3c29f040e018423a8cb5080e476c390cb810cfa2dfa1bac29f03920e44103806107d2323c3909565177632545f58047245a1c1c626837519591c861038c8f170e1c1c14f839100c231345ed8ca3195a010c9868c9506eb0dd414f81c9026600cc33f8ca70e423ef25c3c1c927962f6a5c2c20700c2072414f8703245a11d465a8407149a4f2c5c28c8f17d62eec5ed4b8580c22d945b1936b16f92936377870320491c861c8852d0a62087c10c8c288ddb0e4414f80db1899072603081c9261a2f0a0e4cbbd177e0a7c1c88061176207245e28683071e2eca372c61d089d07261038061191e2d84018829f08ea011c1c88bb101b632d4203823107ae29345d98c250e422ebc0718b85278e0a6c37886ed0dca1be40e4952c949b0e445d8838f053d1c861eb8391040e01845d88231191e2d8414f8475008e036c65a8407038e00f43908b8500923e840c5812d221e2ea2390c20700c20fa40a3803d1fca2ebc2a98b6108ea0e445d88cb5080e16bc2dc852d016e4f1c14d82b50de220ec397807f250e08fc0ec8bac8a770184103852d0e42400429d8be88e432e549868b9c8a7714b48009405192d0e46103806107d2169c23a8cb50b6e14ec2178feb053e071c01e852d0e4201248008bd72a522a7c85d8b87280a443c65e8c9707ae0e42390c721149a2e1a5c8c0d7245a47bc9d24b87840e018423a853b291e0a7a390c5a7040e018423a8cb50b6e14ec21780ef07d21c8465f4a4d949a081c03083e90b4e11d465a85b70a7610bc7f580ef053e00f4986936b19722d7c5cf8b95170e0f5c93f8233044e2e449c28b8c99732934103806107d2169c23a8cb50b6e14ec2178feb01de101c14f80d319724f1c3788705089e4f2c3118be099734c5c5bf8b7716c60f5c8a48227185e2daa526c5a7040e018423a8cb50b6e14ec21780ef07d21c845e3453b840e323c5df829f040e323c65c933d026614ec0bd827700c20fa460f8b9917d601046518cad261a293464a8ca7045a0f5c6484cb9853e04cc29d817b01ce081c647806107d200f4326864f0092023c5eb902d01e604140a0956500fe301c64a821f048a32e437383d7194d14ee0738277040e323c03083e9007a14ec81d95292116013c025829f0266193c18d852d192a307c6398b9917b60c0c0ce921f10ba0eec428503b853e081c6478c5c9f7b0f5c8014cb9839e0a7a62ecc5f071631ca29dc207191e2efa030c53b040e3af40308c5d044e081c29d930b187230948d24c118b72169c608957125f9327e7de933698bb081c29d930b194d0186103853b2616327c14f81cf053e4694103853b2616109462e8ff5027640ec01980610eee32e425d503b840e14ec9858bbea04b46dc0514ff5984a301a65cc481053e04ec103930b192a011c2438ca317b604fc9ad8beb19222efa62ec20718ba14ea648c0f70dcd3176295852f07be32e2628c24720bd30d606d80d716d9301e02380451869300e10f903b21750dd61c78c5e853f081c1ba8c0318ba0a7c603853b01be051462881d497bf2f7c1eb8bd898a30514024803d01be0fa403f821f196a16dc2d3852d036206d4648842f20024c5c2278623192e2f7465e8bc316fa31441eb80d92291301e6018207261611d414f8c0700f6037c3eac1d5036a328a14fcc5d18060a7c10387d526162e625f6c321244d1f565f6902523861f525f6c64d22051f565f68fc10fa92fb67fa81d5007a1904326864f0c8e2fb48328181222206cc5ce50658322323c5cc50259fea00f42db864d0a6214bc83293d30eb201940ea4ff58a5614bc03b8ff498bb081c1ba867d18b9300e1ba829f040e19345c48c03180a4c2c8128478949b14ac2968a4c98073014601862324d70f9c9354c03991e300a901c3630a05300e6018c098b72169c1454c0398123014024803d0c9a0f9c98580e3180608fc03f814708f1300e5fd82330a5a400460183d7008e14ac29783e7076a101c6478b6717562a7c09a937717f10dd614f83751815409664783e71fd62d9c5fc80d90a5614bc1da84070d062eac5fd8135014e1bc4382810f05de4c4497d4ff5876a16dc2d380ed25bd3246298852f0092023c648437586ea081a648c02f0c9a193c0d881ad020931761f58c078c9a14ac29791ff07690dd61ba8c070c9a4c2c23c4c0786ea03b40a281d506ea00f4296900107ce4c2c7fa80ed089e301c3418145032a12d40258049009a2e1c5c28b9126362e32603c14501da19042d785b70c9a169c31381d527a61f545cdd08b0d0d1f562968049009a2e545cf8b9b171a154c62e4375807a16dc326864f0b4e14c4297837508ea32d42178ba30092485404781b1035a480a1bac52b0a5e0dd41da864d23fd0dd603b807b174607540da8cbe853f081c6038207053e328c05b864d0a5614bc1ba847909fe060c1da955100ee01ec9e043758a5614bc1f48475204a0ed214fc2070b6e193498580ed08f2051414f93d303a90a7e326930b08f20dd41f380ed028a) (ReplayFast.packedGroup 6 0x21ba42ac01900e20f1a429c80909d6464c2808884903319548934813807a4d3c3e88fab002a202443990c10d822202404c369002920061fb84f1137d1e0e275847e89fb17cc8bc4015807a42b400a448f80d600e401e807109f90056247890100d600e401e8071111200544638783124613f627e85df08561b2c2274783891e00ec7da890d007a4d3c476866508aa1a54277865523660d7416b8867115d00562478901091e00543c18922802b123c01e934f11da44dc3c087db09da00542e791e71122204c45746c78a46330a00ac48f007a4d3c4768819002a01b4090806b03aa072c5b1851125962222247c6030cce2d8c247907b27061b1436347fb89da3f1c89b46c780d601c4227803d269e1fec47388fd11b6247440088c3226e40cc12b86c6900300e401e8b648ff720143fd88cf04ae23e44008855218a21dc1ae889a900317ac01c803b249a1f6436c87930d8e183445c82bd12091fee402803d269e20044048813218a1fea402c5c30b96171ca4089068ff7005400980170032214c32b87fb228e4b5447147fb8cae49343ed86db100a232c3fd92b6900b01ac038844f007200f48a5880490a7213c429884988aa4ada409c3472a45202601e8893114e225c2e392d50cae195442491a3113d20060358071089e00e401e834b100220165b288b3116e22fc22a85c7256d20062e784f107ee22443e887db0fbe1b6c26487fb88a642ba247cb63091e201401e934f100201b403581d50ff6204c36290d68ff7123c01d803d09de1fec8c991a110111fee2778455091e1f443ef910109961fec0a584ff28dd2db62e386aa96c3068c6fd4b5f8ca211f2455c64308f9123e0ca803d269e199c83d848f08be11ec33e8b60891f01b403581951156075401c848f06aa064a247c8ab16be199c83d86c5007a13ac8e584ff0ca211ec25b81cb091e0d9c442448f891e0d9c43b448f8a361e243c3876f0aca123c4364b5f807a4d3c1b38872915700f40ca806d00d607545af86c90d8a0d8445588a70396171c8568015002605cc44d90c316d713bc5b3d1970d552d9627f842a96c700f48564b618c06004c00b801900de01c41e385610432095c8334b5f807a44fc856803d269e065428749f3845a264e1ed927e920b178c14547d590f6546444247c381060344933952c8f070d6c12b85e126611ca602680490b7e16cc15d472187be542a38bd2950dc7488c37146ed834e4d0a358d00723ba08522dbc36f06c227520b6c16900c20e7c326816d0b6e314c5e545b782da01841cf864d0b6e05f423e45b782da05a402a8061073e193432781050b6e1ac45d58b8901ea03546028bf904ee0a7c6178bf513e62fdc103818717fe0c0c085922326a11ac6326816d00c20e7c62945b7807214c42978c32895f30f41918c6082db14d4257816d01a22e640b48c05028a033c3ea44af819e01841cf85b707da12bc9b884ff269914ee030839f0a72558c9818323179912be1f6816d01b205a40678bf9089e188c605416d82da2ddc257930d16f230041f09314895f05b45bb86410c9a14b429784af18022de2257c729095d14d6030839f2ae505b60b48b6716fa05b45af81b50a6a01841cf864d028a11ea29ac16916ce033c0ea416d80c22d8c1cf864d02da11f40b48b6701aa2db45b0805502f206145b28b73034e487c177830326562da20b6cb7901aa2db414f8b7f02d22d9c5b080f500c20e5402a8059073e1934244847d09d605e45b281a701164f2c94487010e0e1c643a88155074a14d47cd416982d2035c3588b6300b24c940698b5f02da2f5c5b5829f16fe14ec5bb85530e422d940cb86ed00c20e5402480cf0c9e14b45b08717090e2dec1f6908b153e2dbc18c8b6905fe0c8c5044721a80a2df238bc7170f791ac606b816902da4c9414f8b7f01a62d7c5eb8b6b0a762ddc2a986ed0092443c35846ed80c214ac296803b120a14e45b446b181ae05a45b2816d28fe09d40b480d702da034c5af8bd716d62da40309325053e2dfc29c853b16ee154c295852d0336264c0dd8b7c82d305a40b6827b070231ca0b4c16d185e034c0b4853b172a01840b6829f173e09dc5c5853900b2015c5c685530aea1e7c7e9922e8723016402b87830ae905a60b4817d040d0dd6030839f0d62154cab14169809200e4047902d02da2f5c13b80cf0c82193c29680c90f860dd429d86ed277e0e448ec8c0f183605a42a992028ddb193432781048a7714b429782b887230dd40b693bf1786023c0308539009200e481680f317ae0e44181827b18f50e4602a810b0e0e1c9c9a88c3a86eb05b40478049007240b40798bd7053e09dc02a8c3d18462f141ba810b0e0e1c9c9004375978a09dc611830304f631fa14fc3ef1fd50726a31811482db036c326864f02da30d46268049011e00e481681c902220a7c627817d02090a7e275820780c20e7cab341c980c20e7c3268bd108fa012401c808f205a01841cf85b90b4e061c6238289027e08fc7dd920c80c3081c14f839100c230d464786ec80c30a7c103806108ea0dd465a81c902660e44203852b0a6214ec5d4821f0e422e445c28b870de21c1408793cb05de2e740ff867d217630949834b85846208cc1168c1118851c86030839116da08c4390453b86ea0724103806108ea32d4203829f0a762e445be930d16ed14ee14f820700c2)) (q (ReplayFast.packedGroup 6 0x4c94f4b8b8026463a5c4c01323192e1e009910c970b004c8304b7d8026309a5bdc01318611ee600987b896f3004c7d14b7780263e7a1fdc01307f52dce009904096df004c7f24b6580263fa2017c013005d01fe009807e96c7004c1a19198949b1a6ca544a178436256411d868c93cb004c8c78651067d1efe291865905ae1efa324c64d0c861924a69492380260d441a182e30d3e22848d5938908f1247630185ff042d244e00983ed20e5243685c81a9034237fa484c12f0229241e019953e9203173c9c648fd81ae293247cc2e320b523b601a953691af195446b485f808e217a36ec3690db90e6e2d9839a91cf04ac8e0401787c6005a110c2212789238e06993f891b717a44f2477181a254b22edc5050ee10eae2ed83aa91af1a448d9459f8d2a167a467c2d92a19232e1c18e8a8e4b00dc39248c7809a4cfa461c01307e2091461848bf9d8a06846bd48b39d4a0e1479e48a1802645641a881631f8607d482046df8bba0ecc7da81f708fa004c1d9846320820fec36f48898a221ff6027804b0cd612f4810446591121194459845f0ffa22847c447fd8ffa13cc7e088169173145489a48b7834206a46fb48b39112117c89c88a191421452457c12b2511229e8bd88b491270194031889288cb2224032806303aa072c75a851508ca2282449c89303aa3ad2450c04f009612f433584b0913f121c7c148898a26222244dc1a1033e348a44bc06500c60752444c06500c63f040ea8f891d6a2224449c049009635bc0ce8e2e9113201c2778816910b44dc88c87c68e2f076438b48818932457a43ec0df1fa121ee09f811f024a129c94748779a060f54680476b886249ac21745838b061daa04ad1070196031c2278449012a17f49f548638026285a42fc3d70529215607a9358907f17142e38a96907b08a414c93c490730e541e983a48daf00c406886d6906f117433590a88aab1554415c799086d209e1f68c189043035c9d2481f806600c466446a78bd61e4c3a194d68d4b0f9c23f45f79f821b322a5cfc113f5112e33588a088770e1c1c18e9e87970f641d0435b8bc60974057828a852b00d48f941df85ce0c6a038c13d00df03ec9d3406d8262045a035c287051a077c0ff403d802601fc84592688077004c077816f173500e62e885890a910066009804b212d005e24e923500560f2a00ac5a50b6a0a3a009c82110ee0054035806f05a6004c1ab945280270d6c00a801700de21ec4108013003215ac01c891d1186152c484856d10fa244a01cc013007221ec45f8015104e171c40f95412499006643d8013003200e445f40198032004c40f835b00da230c01cc01500d601bc43d82d3007200ec01e80710bc60a2c2df844f085901b688a924c8033005443d881f06b620fc41e882b0b8e54cc9264013802a004c415887b11ae17b41ad88db0b9e207c92682bf27c5004e00a887b002620f42f5835b107e173c1fa806b00e2101c2258821103e005c01d806f00320a543ec87430f2610dc30483b70ad601b4a4582171072154c764401990f6208440f803b007a01bc0388edf1b960bfc79f80190cfe41e442a85928033208400a803d002e01bc7b6887d002a005c00c803d00de01c410b83c910723bf42a98f68852b173c32b86a70d4a102421d406d802a00ec01e856b0a7220da009c87b052a207c0358071080e112c0098015019201b403785f710be345417f83311aad217e14a887b06b624742e7881f0cae1a440358071080e112c14e82a110be52fc3e8912690bf21ec00a806b00de0b4c62545f790f60d6c48e881f0cae1a442fb806b00e2101c2258013002a032401c803b007a307476f8d4319d6102489287d9054251a214ac06b00e221ec203844b00260054064803b052a217c60e8c211a86172414e82a12a2652fc3d8485f90f6217c00a806b00de0b4c15f8db290bf207c43d801500d601bc17f885f05a60afc785485f90be21ec1ad801500d601bc16982bf10aa3cb4484867f0a723caa42fc87b002a01ac01e806f05a60afc78d42958b9201ac038887b080e112c40f803b007a1a4432b82950d4e1a9421d84091dbe0c0c6e5443b807200ec667830319d50a562e485f707ea01ac038887b080e112c4108013002a032400b806f0fb21f443a187930c1a18242b5885f08762e5c1db94bf29160a5410b8d4690bf172400a801700de0a5c14d94bf042a30da421c65729b9208643d801500d601bc1698821002a210c1af88af007200ec1aa8286909f06840d48dee903f21ec42f8015103e0afc035806f05a617b41ad88630b8e1a440098019007a01c4064884f089e520c6a78c4b0f664d3c1e38f21086a0a843d5487d842a515a43dc82110f621dc1b2888890ef0d6c43b487b802a0d6c410884310ef1b242eb90d290e71afc2d28fb086b70054035806f06b6514c7d782d290df08142ac482186da0054410454b807600f42a5486d8cba45e2433c5f92875202616b86c6900b1eb43ead00929b9123e334857f21c100562478809007a4d3c00a803b10f61f54439854d215615ac44088050bd2408c3604855807a00ec8d0485380864522409c6690afe1a12247c813002a00f49a7880910e61974429847f08fa12dc229845f10ee215444086c10fc640cc898886d091e221432a862e90ab0054439865d0bfa2154a1d887d20d21f943b7848d0776) (ReplayFast.packedGroup 6 0x13fc2758151099e0d2c1708b0d0b961242267cab5285e2b7a248c4eb09fe0b6c00882f908a60b8495b8af082a3468c0a8957505c1054655a8be11456195c16c815086a70d2c17042f9829e0b6c27c82f795ae0b761ae8a9082a3167c354414f80220bd416d846f08e6117423186430ca2114c27f850109f205444928b171716053c5a491370efe1e4c3be8aa521ee0b74528835322b651044d0851125990b7616b86c716aa30dc8558b5916b61b342f385c917fd054616d84f902a22a4432891a902b60d9c4c8415185b619440a882dd05ee206a16ec65105ba0bde0ad91a885c3173c95a913685bb054400882db09fe25e488f8657114225220a8c01105b611cc22e84ff0a0213e40ca81cb0a2219240a8814f25963b1453786cd223e42ac32a8a9882a30654031806511160754965414f830a05e45c4401185b6117454384f905b6117459684ff15fa0fdc47888eb11de140459d82f521ee11bc239845309d60bdc51d82f90fae1f443ef84cf029630ec56682dd05c20b7c0a781510f82148c29386d500221c1c3a2810d17722f04186c3d907490b7632a82dc85f3173c22e88f11122228456642f787ee173c22e88f108a6195c16b82f7166a198c3be87d7099e1ab40a58347069a2e2456642f785ae235c598857d1fb90bd616d845d0a0213e417b82f5165a199454842f79676199455242f589fe117416d863715fa199453742dda3462cc216dc45d09fe13e43b68c3305b60b7432e8a210c6e28ca16ec2db0eda30cc239845d0ca213fc27c84eb05ba28cc51182f5147a464c3e88fab0d6e17d44d591cb06c6284a17ac5cf215628fc2f486c10fce1f8c3f487930db21b6c30686ab071a147216ec45308ba11cc3b68c3305b618bc32a82f50f960b7451b90ab14690bd622984eb23061f4423984ff109a28948558a270b8e1aac1a389e517c10b7622984eb0eda460c3e8862f0caa11cc61982db0ca2173c40087cb0d5617d41a382dd148a507c97442dda15626c48e58a1906e6282a16dc76d09f2140487b846f08e61174321865108a613fc16d82dd0cb6197417a863715ee30dc57a42f5965230dc59342dd8cae13ac31782dd05e20bd489387d70fa23eac35b85990f820b5c54690ab15110bd657f90ab16050bc63ea86c085bb195c3178af3224e1f443ef82f106e60b7216dc76d0cae1174328845309f213ac8c987d11f560b6c36082f50c5e235c16c82f085eb13e427f845308ba1db427591930fa21f7c7d582db0d82197c16ec2dd14fd0b6e3b684eb186613e428090f708de11cc22e84610c86194422984ff05b6197c32e8a7f23261f443ef82dda262299a16dc4eb23261f447d587d70ede14cc32b862f11ae0b5c16c82db0d160c9c178906905ba1adc2f28a8b0ac2158c1db8fff09220bd42888195244e0d3c6e08dc70a72369217ac2f705ea0be46e242f79b560bdc76d42dd89d6464c3e88fab20d2172c32b88d705ae18bc3eb876f0e6e0d1c0c3818502fe0b74186886d0bca2a2c2b083b70922489c0ca81a5033e144472342f1930e2b0a16ec2dd05f214f429c8d99199a0bc46c4453d99a236346d082f181ae066c90b42db89d6235c16e82d905b6464c3ec879517d21f5c2e586570ad614f46458c4105f20bc46218187030a05fc623835515a5311e2bf93af188e37446698da31b1e011c1ca80d7265a0214a384c478cfe18746de4c439b9219fc6dd4c41a2461b1a61bd0ab0afa30da619c76d08ba114c27f84f909d630cc318865f0cba299c89287d10fbe44c453f4c338eda30cc27c836906c6464452c4c338ca2114c317865506ae475c1b483632322296a3b6c50109fe13e422e876d160a2bec2758c330f02427c5774c3b86a62e223b6c4f90a02114c321845d08de1db461d91310f021fa462090450d822a12620c369154130ee5958b450cba17243d687e70f2654142b58c378d9a1a123b6c4f90a02114c22e8c330f021db48988b2b163a17cc3e38c35a58a2d041db88669867117428087e918660da45424c338cba1adc83485e50ca2140461990ed2396480a619c6430ca21404a338c9d1716471a4c3cc33130e0dec53f4c3382b647ac1b689e6800f001c4838b7302b202ac0c84907a9fe11e2003cbc328fa01fa002c23f050d000e003800500060004483923298630c541728214984f03d499c47cf8062036480141c9834e1f0a05dc0f903460552007c1670f9d0026111800f0dfa02ec004800b0391308e1f093ec984319a425e83c5096206dc41b4c1d89de30661a58c1898370fbc228435186a20b8c8eb4c198b8e55043554c0f816a51547d64c019d5a145c7b94bef8cae2fba5ffd2c30d092fa601a80370b962fa25fcc5ef20552fde2c491ba97eb08fc1984bef806a00cc1a694c697d319542a04be1869e0d2c5064bdf81f206940a94bdd8646517a5edcc411911246699a83030e4e1c1c47347698cc20eec2f883f908aa1da421b4013802624625ecc0131f750d0e0098342896b004c25a4bd1802651d25e6c01328e52f0e009941a977b004c9e147cf80261f3a0b5c01302d52eee0098fa48a8f004c2a346b380261aca5d8c01324352ebe0099490975b004ca1a44e1802613825d4c01320612e7e0099426973b004c84c4b9b802641f25ccc01321152e5e00993da8eb3004c3ac416f802605ba5c8c0132601134e00984d2971b))) (q (q (ReplayFast.packedGroup 6 0x4fc6c680fb08ba047c23d81b7280218da5a3ceaf194e1e840c9831308f2117423f841d05de4d1c5a38ff71d5a37dc6ce8a7f1d652d1e06d9009205a04cc5a3810f0e0e389c7b893571dc13abe3d0847908ba062c7b48ca68f4310743d08eb91d5e061c1c68f5a9d5f10743d08c019d723e1c28b8f8c8f4310746538607204608c43d0818718023abc6fb8ff7203e3672757ceeb1fd1300628086cd0d36012c09f903b20491e868118eaf083a329c23c847f08c2118c22e832f024640c43d08df71fee3acc53f93471d591e860c68313065e40c4196823105de04cc5a3810f0e0e1e843938c01009e0f7c80e807f0aa202cc0548721005e14cc0eb857503de0f7477150319b3a40b66ea85171ba5408e20e8ca70c0e408c28081870d9a1a6c818804b027e40b481dc45d0cde11ec1cf8061149a4a3c08f850b09560f7c1cb8b9b01522dbca2b9000a0633ef47f28ff70582325a816c501204b04fc09182e7241a0e7c0308fb4a04710747f5d0091d6d3abe0be817b012211e423084631f863abc118847908ba11fc9a3841d194e0bbc7b48feb18020f5c5a38df7203f0b0c4294b47806608c406d8133168d30066008f709d5f10747de847908ba11fc9a38ca71ed23aba804cf8b0a2e3e12775c23101b60e347a98eeb1c413fae6ce8fe9871a370a557c1b9155d3abe7578fe5871a3d627e1c04d1d753ef606d8eb69c6b043c47381371c693eee196807e9f6b1b3433a869b21bd339e67380d91f5d046607a8118883b0d5c20e4faf9cde37f4673822927fa214a7d2c3d710a53e8e9a383c7073a11f27cfd1d901913da609f8d8c883b181c20e8ef789fe111a777cdfd1a7e339c06a8eda9dd70f744294edb81062aea75dcb9b005e077418d4df9826e04ac6fc4d87825a04ec6c34dcf87ba0f5c6e74b6382e64b945b98b629d5f3f9c75d8eaf07aa325a74dd42501562dca20ec607083a3a6c763c6071d6b03b49364e9b81da536c23f4e8b81da536c340847e883b181c0c980e9083a0fb4729c0b508a13336763838d1ecd10760c9847908fe194423083e7083a475c1da4ca785de181c1c18ccd09fe394c0bc8183030a0c5c3288cbf194e36f2729c35707060e1c1bf8e92999b0e0c1778ccd1b7a3a2c74d818102ee329e67a8e5301b2329a74dcccd07060dfc79c4e8b87063334739c3871d3136960238fbc999b3334076860724da36926e8ce951b7637c257ac13700030f740878af50e0e00049294dc781b6036466f4dc59a16322472f4dc1a70e32f2666c607199936ee1ed88529b5715c40f94da5a4be1a2a6c7c3891d41363607d8122997f03b465f4d898c861a1a6a3c3891b85334e18b8651120e3346076844e999b0d5c18b8651199932fe2288b31197d04869c38120999b064c982847c998749cc9828cbf87da11ea65ec68b098a12f40914127894a049a65cc183120e489423c432b86460caa65ac08515752e3e09e80df171d329e99680f70de21c140864c979b42214c6fe4c958f7a47d49e54c8f806e459a63dce9b1d1a0e247514c73808a01046994c5398a631cc11882231ded31ce6298eeb044e3c3a629c225046608bc7774c4f844e08cc7394c4b9cfa089474e4649a4b620e2250c4a10c91311e5de83f122ed310e33884b09883069c0cd81a51a35002614d8008946b391c51a8d3c987f0a74192800894bb4e7c52e4abb957602820e4ce4f1dda0a8c0e44c3b826a1b9a61bce271c3636147128cd91bca38b409a840926b930ce33386bf0a1617fc1e64c319a8624646ae4c1b8b4a1afa5ffc07506611f2e7968d0b1ae61f2c72f4be98d8a40425eccb19057e276a5e6c5c9049e17b415f8afe97831a5c12785ed285a520a17cc24f05f12ee64338502896717ac2e384ef256e429c1bf84b2971317ac1fc84ef086e41aca6e4b618f6a516259ac34b256d2cc61f38450965b11548a9909e8a8f1b242a34b29877610fa593c3fb203d218e0a180ed10c52c36295912a95ff1a541fb860d0f6640cca8487aa95fb01245ec473b8cf64db492241f191ce1c1c379872703e607c402b873a95ef0f9c93a45618126026415b449f828208e45de8219200e127c2b04af5806648da579c04d03c628cc10a82c70b0a01fa3aec0e907ce48fa372c3ef0dc91bde3ae86f6952303bc3108c1a85530774154804d07d61514a7583fb26dd2a2e1e3934708c211ea53fc487147703d43b9423ba55e08ec6184a3583322d82493c9ab0a12249a477c02511dd28ce0f18218944304d409c8d7e89ef13dc83b85ab273d282e070807e93cb036406d80d519ca06d466249df999e03646d949b1999e035c6ce4991873e4af403090c6930f4b740e281bf01be01fa477c02305d923ae026823b00fd235e2f685eb0bce277a426d34f0e4220da39ac6650e69206e3359542900319aca5186848fab16b42d28c3e8f970a740e4477d805600b417645798a720f6c2bc476d94260b5c52c46a38b2e18cc35184c88d8f1004201802e8d5b1424931466382ba4e7a278c40117990d4e27883528c6f4004255462f873e01822cfd2b90efd166633393e08a7b01cc19844cfa2ca158c39090ca85eb0bd410a4491874e130c23d42f98bda1ea217ac23904761a1a16dc667216241e4874868682a301ec8d6414f8482091c18c40118a020b6c008814f2129004617c814f00220bd416d847308a6) (ReplayFast.packedGroup 6 0x19e4341847908f63af41f591ff253a002c303806f00561ff424f81891762458c42692bd1842144a24fc283065e0004123868308f60fac058807e8057002c14180010cf21a0c23d84791d7a01bc1f591ff065e0af4303802b093e0a1c2a2937503ea4abc8b185b1099d127e23c847b253a330c0be80b118a253642888f9080df0bbc187818702fe437c5e48c0d17062fcc06d806f126d00ae33c868308f211ec75e919907d647fc94e832f048e0af4a679163257a1074015849f00fd0a0e1418b758ca22dd2141c35705052f6e86c865524152cce2d88432856b36746c2819d1a290a4620e85928507000414183f100160af4303831725420c743228241098a43bc09182b5237a164c5a3807f0522033c5994b478042519c2d285b5051a41240c195029667037c35849df9b7a33d46ab8edb1c351ac62b883891b9233f47118edb1ac115c66df8e1f19f23b6c6ad42b580160af415a449f8162095c8248189088e03c404980c102e510763009466856b44241c683891d3d0a0e00582718d1219145ba40ff9e920e3c75c400b800219fc005409b81362dca005c3570015025e13180970569002e000867d0c0e000418e83170ca2002c27f84f90a020904172864f0c8a192c95091ab01fe0af423d83eb0a8a4da439085930042009c13880730d9a420c2ff8433050654ac111428381821ac2138c3eb0c0e164c390807f0d9a420c2ff81ab178604f4111c4b10a1e54ba0f6cd471b7906ae0c4814902e606dc8ec40ff800219fc07f410d83ea2dca083c0d51a7502a60548b9a814f19f405340ff86ae000433e86070002029e18e83170ca2002c27f85010c960904327847b0a8a0fac9b7859304e20a0c2e085ff0d99002e33e847880030bbc20e800b014e397c0008ddb01ee043438386f31b8901be38386f32659000620e800b014e397c653800102860bbc0c1818101ca088c1188ddb006603dc08687070e4e01bc719812b01fe041c11f8bbd1a223de2083cf5b1bb60c6c0f68ee881ff088c053841d1bb601bc7198043006608c40058e5f05de3e1c1ee82c3020d01be17780a7083a376c0058e5f01ee04343838727000206040c180e5194e012c03781ab047e03fc65c41ab9eb6376c18d81df03563ba20f6c651266a241c5b78f0483570b9499a849f1e09029e0058001083a329c17786070446029c0f68ca90d0206ac4ef93cb0e0e1bcc2b88d03191239622b8d3cb0e0e04ac021823107ba214c3e780cf1a0e27947e841ed814e088c0008ca70016107417781910626325c5a38681046206ac4ef901f07ba15c468181ed1dc5277e0218231057a277c6c58ccf1ba600c41ee813117b506ae1188d8519b203640d540a7994e1a0400081830c0e329c05380e50302088c1188143083a11e423f8651063608fc57a8ccd166600cc09593cb0e0e339c7b88d1185863692673c23107ba214c06a8fd114fe359c0da8f749667060c0c080e508f2194418d823f1f82050c23f8af508ba370c6e98dcd090e3f446e686cd2916508c7e78b330aa636b2666cca70002050c072818308fe060423c8651063608fc57a8231001610746c28de51c56389c019813707ba4964023870328b918be23d862f0ca532a628086cd0d36199c196868102862d1c757847b023e048c0e981b315ea20da64bc68108f12d1e0a192ee95eb013c1ef807e814f1a040534223801610741778e5d1bb203dc08687070de6088c6448d088447107411180008f5f02ac7e1422383020dfc7ac40a7830601be0a192ef08f1002e6538001028610740ba800b1f2608c46ed8d0b01b201bc719885315760f441eb857101063de40f68d73009e3ba406f823f00fd002e6538681014e002c000807102ea05e420e847908fe1174161823105de06ac42983dd07ae4d1c7b841ab9c562bd466c40a7801608c40008ca700e2107415e868102ea333c0188d8513be374c1ee940b0de202840418d15035a21f2005cca7083a00046ec817502ee05e40a182ef195234247c581ab01b238c49e58abb0e0e020400580830de61c9c3d78d71014e3b9c02480df081208fc03f8f6d07a2241c1d3885308c63aec1118f02835705e410381ab2a55000620e8001070e3ae23d0ca331f9e0c6a212c23f063500060008681194d000620e82ef0f422d1c00084251d72325c0bf8e5f1a2208c46ed8d0b1c663e1c1ee927e992f3ae466682311bb63e1c1ee8ddc884b00045a385010f42107465382ef192e0624189830f084a3fdc6738fbd1f5e3682212c60705de036c71a82311dd604cc08787070de63bbc42983dd084a0f6c7da8f6a9ddf33649978de49dd708c406d8d8b199e374c6c2803107ba502c378932e9c6b376471a87070de639749978d08992f181c6538b470a021b3400087a1083a05fc7758ff7192e339e1188df719ca367406c8852992f0bbc7de8da11dde325c673804901263f9c1888fcf03ba2dcc7eb4eeb85de3f941188fe91bba0f741c68f529bbb04cc08787070066036c429900300063362000cb470a021e8420e8ca705de181c31b8eb901b63bac72f80011a2334446ee89370e0e1bcc9974eeb883a181c65387a1168e140431b8eb901b60bbc77580018462376c6858f8702660002775cca7168e05fc30387a10a02333431bc13f0d9a1a6c31b8189061e199c75781231d6745a4317934e9d5f4834317928e8c6f)) (q (ReplayFast.packedGroup 6 0x1c1c0198ccd10ee2f246b88da51acd33364298b7500823482639cff71cca31cc6fc8b748733193c34d9015237602ac136827f0c0617041cc936f00d22e6a627c0d11ae52dd6019932285532dd423d427185220aa41384c4b8c8a1a22618d23d11c50aa6148800709fe140430386cd0d36199c3458357062e4a8418e864f0ca211ec1f58545055242dc39091cc98231a6ca95850b0245077e0ef810103d230425f3c2a30f852dee09a8133025637c22b8cc4f18950a4630380071dee15c414886810e7f00047964571800e0a442b8818509f2181c34080eb19ba0b4c25e867b20f601ba148c291000e15c40c280010e7d230e6d98f2b1e363c2c5f38e0e8e7f3c2c1be8f128523001c2b88185062e191423a860701d6337416991a30e7e0fc414888c28e7f181c00385010ae2061418e83170c8a337434386cd09862dea2b8c0010ae21a0479683570e7e062466e85710d02051c25e84c31b1a282c6a38bf31bb60bbc099810f0e0e1bcc1ab8cdd028e282c3408d0b275635ca39fc35719ba181c00384750ae21a0c340814705de05f40588277202a2ef418d8da703be0a4c3229177146612f4261803d0246282c01f8cd31bb63334099810f0e021c1c38186f91c66339c39f80d318623c12673cd7d11c6398a39fc2950e7e3b2a669cda31ce239fc75289191bfd15c61ab8001062e4a8418e864503f2334c1f8867d097a3f2c0918f2d04ee282c6a3857117e634646738e331db635ca68cc38b1b912fce6a08ce901062fca669ccd300023462669c357063a07e418b86452542001c23a82ef04ee130c2628cbd1a8e282c4ef8d5719a6358e09c810f0e0e1bcc67f80a1010635c46b18d210466264a67fcd0919fe2f9c66c4d579b3a339469d8edb1bed282e0248a0a9a8f033c610804900fd346660d8e8699f3013403f4bc997921dc2673ccfd071633e2669c38b1b852f9e1198dba979306540ce850f1c5d28d662081a1033e3462212c325244d053e0e58a34800f053c1ab86071aae001c6698e8b1d8e497c34240079aae053c8dd83570c0e2f2423c847f1b161944230842506360c5c0a181f506ae2f9c93e83b500d201dc00381d497cf07d41ab8f9d04d2001c463806924ba0ed25e4c00117923cb45f38bc91aae05140a791bb06ae03ac7ce8ce7032206bc7c84ce786ae02d413b8ce697cf0d5c0fc832d06392f266ab8145029e46ec1ab8fc100020bbc30386cd0d02351c8d784c30ce60c5c18e819117ce19440fc847d16f649f439083b529160084519807f18a6037c5e48cee96f7051407582d316f63e741348603009a305c8ec4d57829e46ec1ab8607032602d40588d8b26be355a6c5c0ab016a0d5c23c847f08c2118c7e183b500d23a6a6abc357032602c405a814f237600046a38d5719ce09dc7964d8387163c42673c31b063a19440a3847d120e339a6abccdd1e59351e05880b506ae1a0426184c5062e0c7432881f908fa339e9fa807e999b3e4c1eb8f78979336cc6968031199a1c1c6a78ce7080e1c847858135179134b60688d4e9a2308cc4294d07a796043c09b8e1099cf4f1c3788705199a36ca66ec23d04860c72666d3cb021e04d47054cc5865a1a2a65cc0d11a29329e0688d2c99133a1c06b8cee984330846444c97916e34ea644cce501a234ea610c0d701a6331260dc3851e1530367258d41034637fa5e4cf2b1b4a3c825cfc3851aad2df611983d70dcd2d1e6b9819d1c652a2e09c812d1b0524de9038d4e90bf3a2469a8cdd1b2a37bc7478e6707ba03444294425884a0c5a33bc10f10be1c1a24fd0290815053e0008607235e0d5c545819303222f9c0a7868307e219f42628677237a0c7418b82410ca2164c24f88c300fe033c06f8db91c2a33c455d80831aa5127e1ab8063168e1074169414f86ae2a2c0c9847908fe497c49b865107d60ecc0a7831722c6127c33f8b7d01d610749324a8b86ae02d405889370d060fc426291bd063a0c5c120865100fe11f401092bc926f11e423f865108c24da418d4679880e4f1a308c5171e65183e190945e8507145c797402b8c221654307400b9e220e1474840018c0e0af4000800b0506091c33c868300560d5c24f84ff03060a1c18881fd03ea24dc9578b3308c2118c22e8011151601a460d8b8c9517164c5459082966711ec31783eb0e422cca49bc18304ae0a342d385a90ca64ea4008449f86ae11e423f865108c2118c1f5831b23ae4da42c980b52092178c2da9467171900ae14180010d064a7433c800b06b2181c015865108c2118c5e4893709fe11cc1ab91a3063607d46068c210312127c0b188a1173e01a48b1449f88ba127c5b9815929793086141802b0ca20d5c18d800100160d645e4893709fe3034957817d1d36456424f4c0d8cf241ea5f9cce91b462aec6ff49378056194414180010d06002c49b4bc98056194414180010d06002c008893788fe0d5c8eb8193016a4afa037c50d1f2100ae14180010d0619e419791ff08f611e475e802b0d36437c173806f099e12ac258850b023d133e1f583970e4215f41e4406f80020a0c33c868308f211ec75e91ff00561a6c86f82e5061e46641f5824700160d6415e860700de2a2c84185931762127e3038447057e2104412834b1eb501be33c868308f211ec75e869b21be0c3c9ba832f0c060a1c12b80b121fe3142015c0010506) (ReplayFast.packedGroup 6 0x181c77b80a1000e13fc30380f1088e01540008db30126026c06f8667009201541488001014e0cbc196887d00fe06d41e8954323b249ec9a98f271c1e29fc79040a785de000402a82911a0e1c04386800702f2061433384ff062e0c74345865108f64da41cb8f271c9e383c79081a510a9024e02a8001000e0a4404d869b0cce052427c8607038205fc05381df012606e49698e8681270124049866716c5029e04986670d3601248d5831725420c74345865105ca2e6c557824108f606ac1cb83ad23b2029a0e0c2ef000201541488007013605246448db31a0e1c1c3798cef265a393a0a4c049030e03740478149065e0cb403f81ab08c2118c7e18e9a835718bc2488b9a82930c5c18e81490d1619440fc905f08f5043e0d381a91bc1026e00384ff0c0e111c04d41059aa639440d18e148137026c050c0550e7d026e003809b030a0a4430380a1009604f4654831725420c743228651023e1a2c23d81d30482417a078c5010d99028600384ff0c0e111c02a80011b66000402a8d4f000e0bbc00080550522341c38386f30136060c05080a99a5a33ba050d3ab19dd026e00384ff0c0e111c00080551e5a0a4404d847b08ba1184328920d0002015417780a10cfe0cbc09180a9063604140c480f11f864abc8028560820b048c17787af01e324dc7938db31e563bb41ee8137044e3332054c00701420a4404d920d08f6117419781230cfe000402a893705de061c189885f039a3c9c6d98ecf1e560f741168ccc81430a44154809b800201547968055013603c41cf8061000e11cc14884f90a02181c36686670d36194c8cc82e705ca0d5c0c480a1015219fc1f58917047623ac0d5855b0ac102a6333946b198a0cbc57a948b0f4102861ab839f00c2001c23986070a021b3434d86670ca60b9402a84ff0562028433f83eb063a4da41208545072e029e84185928143015430380070a020a44239809b06ae0e7c03086cd0d36199c329946b26ea0a1a04dc0070a02181c14881870d9a199c02f832f073e0184239869b0ca60b9c0be809b037a30440e0409b873e018400384730c0e1404366869b0cce194c14880550002061c02f832d065e026c27c952b01423a1a04dc04f01350286258850f25a5026e57a83970151017e053868a80ab09c41218291000e181c02f817901d6050c90782d31dee01540248a0b0362030c153942516e611ec1d3802f1736041202ac60704e2090c02f80eb05a6095c1498007241e06540bc8183030a0a44177809b08f619443218011063641ec30181f51952231c5b9808104f21f0c02a8d151576348202ac0551972329c0878d210142357213cccd919f6333c66d88e701430cdc380871917bd026e30382710486017c07582d304ae0a4c003920f032a050c0c18185052213fc27c8501073e11cc57a806101420c4404d905f00424af49b48543051d026e04d82788623181c12180eb05a60a4c90781950cd6199c2868d7b0f86343a13cc65317061f0c5d340a18d9a19fc57b405f800e13fc303844700be09c41218291000e13fc30380a104f20c44927835723ae0c6c8b181f50cd20bd4599907900210c4613c80a100be09c4148800719620c4423d864320f60042188c4731d7a4d8213cc00700be0a4427c844b0d0a199c03741eb8c861a12050c0a100be09c41218291000e13fc30386450ca20c3c172831108f61a1413c82d3042a00540318bb103d509e63038311061e192c121832f002a51545798257161a07ae1f587210865028602f827104860a4400384ff09f2181c073901503d602ac136827f0c961914327865108f6330c04d83eb00320cbc57a84b1289201bc30185c081371914342405f84e20a4400384ff0a02181c36686750d36017c31781eb103e0c4c0c4844701360124049810c813709c440f8313013636741c08dc28137181c003805f03d63084138881f0626062428086cd0d3619d4148862f08c60cbc22e812308c219fc12182ef04f20b4c92792af03ea018c1e38b730136020435d83990266043c38386f3014221dc6808cd914fe340a1cccc211fee37e4476839884f3181c003805f03d609c440f831303121404366869b0cea0a44317867f0486180c13c825715ef180ca4587a1057509e6027809b8c9a09e40fa809a91db3b0c1138e7a903f017c1ab831a8733214c5ba82b58082346a0f5c18704ee0c6a02fc271000e1404303867f0cea1b34121829109fe13e432882e7061e0b8c188847b0732062402f8aaf002a1b0a02fc607000e1404138829109fe090c366867f0ca211ec1cc863715ee0c441728c2100be07ac6c382b505de08548dd87211bb236a46d68dcf11d90ad61488271000e1404303867f09fe194423d8af704861b341cc863700be0a4c6678d15056a1f0a0f5cc21103e3fdc6c88cc91a26367c6d08d7f010608b4a05923280bf181c00384ff04e2090c28086cd0cfe0a44328847b07322bdc610863706220b941778bc9042a46ec639872103d6017c6698f8519ba38c20f5c133021e1c1c39386f3199a21dc91880a103d6020c6a14bc98c0e001c27f827104861404366867f0522194423d839915ee308431b8311061e19d427c82ef0526339c390948b09621e846398133021e1c0437c8bc919a635c47188bcf1a11339e138867f2375337653f8f7699a708b41138ec8979304cc08787010df2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384c70688fd07b61d2437086f12501077e4298fa303bd07c621580cf089d06ae0d58ecc8293181c0018055000e05220efc1df1e3a0f4c79141df87b60f5c78c41d79b2a3a146f78dbb1d1d052633e86810986052422388c28293033c2288c88814f06ac0a4400780aa000c33986810cfa1a6c0008607073e11d403081930316491419e810103be029c0038dc703ae07c49bc928283e31c842238cf51c363d1c6de8f41006204b49e582311685075e6cb8cdf1d3237c455d8b310106038c69b40078002064c0c5833d26f2181c223838f000d029e30380010d02000c02a8475031619cc34d839f00c249140c9833d0202077c0eb80a719da36bc7058f0b15762cc404180e31a99077e9bc85e303ca0a2a053c67d0ce6000c02a847503161a6c1cf8061248a064c19e800105aa04041a3937902961b14000860725061c84a458447029236cc7958e0f19de029c76741d7819e2cc464441c18a62194a0d5d13b18a5052611582331da101560018681098619f43038055029206ac0e092711b790706303838f24e236ca0d5c607070a06ac06d81c10c0e49c20e0cf3f1c363d1c1ed823110a506ae9388f0a829301540018681098619f4303814924e236720a4c60702923fe430382c324e206aa0a4ce871f9a394a050cc5322763b5a02ac0030d0219f4303930500aa39cc78540558c0e4c140508149050201520a4ce870502363a050c607260a0e14003405587160e3c78940079d0e3fe46fb8d9d1d6e39b417f93fb0e0e0b0c3938dab2491000e339867d0002181c003809b0006015433e84c30ce6026c34080a10eea386c6de8f471e7e3b544f98cf48143130c04d84bd22e61dd47a08e1b1b7a3d1c76a8cf507ae08b493f40558cfa130c33984c501361a04073805f0142039c02f827b00aa49cc70d8dbd1e8e3cfc66983db039e214a02ac0e700be11f40c6865101220154033814881434c1413d8e1b1b7a3ce477a89191da9026e34d82770382026c23780a0838309dc23a80a184ea064a001c007098a19cc26184bd0cfa1a6c00184ff08de11d44138da70382077c050823700be4c4c5058d470ca6075c0f981f11bb1075e11b81e3123a1a6c135827d058e170410b8fef2915028609c81d7014207ce115838b1b86388467d89931e99075e0bf81d683bf04e40ef41d78272075c6ec8e5d0e2e3c0a0ebc22b03ae36144d88dcb1b5a010c1ed9205245d07060c3817d01ce017c0f98e011b523b2476c8e4d05fa07020f9c38b1b86388477c8e5505fe07060cb8bdc81e34df437040a19c6208ac7ac8f0305f60282001c0070272131426184bd0cfa181c07881c108fa369c23087750006077e7008da919d63b7c773804301ea035c1ed82330dcd000e115813903be38b47128d851c6233641ed840905fe035c0018fa083bf08ac09c804303be08dc5058d4703e2333c6ea8dcb08123e841ed8dd883e30bfc6b141df878e077c7c58dd91a123db47bb80f5081222ba0efc1d7136236b46e683230415075e11582ff27f61c1c39381f3240214e477e41c18ce6081c34d80f1031604040c9800702721b1426284c3097a19f40008607248a0b5419e92830eea45cc0e081d71c0236a46758ee71dc2010c07a80d716f9075ea458193000209f40c5814b068e101c92e8fad03be018c06781d683bf101ca45869b0c0e077c169934900ce30840ebc3fb03ae07c47138d851c620bfc33b41f1845607c46ec8d0905fe1bd442941f1808608ac0f880a71f420f5c6e641f1999e3e9468041df858a1ca403f41c18efa0ed2078c4c50986181c073805f04f60634048805500ce03c423e865102932dcc12c81e681e319f4073860704f64a0c26184c500aa081c34d805f000e4c1405a936f04da09fc2e086bb1dca03c41c58e2081e31a6c9b7826d04fe0b142e086bb263e0e2c6e18ef91abe0bfc5ee40078d8a19cc340867d0d3612dc000800709f213fc2378475104e026c2a68d9d1d323adc7368ea905fe14e45128a470bb228f2050c323289d001e3038001000e064c0c582750c0e130c0a4867d014203c20a4c6810eea3a62078c2070d8a131433984c3097a19f40a4847d0a9a1184078804d046e017c48980cf1b3a06ae7f688531bed03c6a2b83c701e105260a58347098612f434d8607248a0b5419e87751b3a3adc7368ce522e637dca4580a785fe4f2c0f887070b8a14dc2b687271496140c129833a800f1314261867d0d36039c13b805f28ae130c26280e700be19f434080070ce612f4053847d0a9a194488980f11d3237c46cb8e951d2e209c5bd80f5035503c60788dfd1afe37ac6f98ded1bea14e417f8553148503c609780f1029236447368e6b01ea209c0d5c407251105260a48da11b26366c29c83230aa62a4a0a4c12f05fe4f2c38387090ea21d041958e7d1cee14e441c40f19b323aac7348e751d4e0bfc19185531411029e9a393051d5a37dc6ce8e991d6e39b473c83d72796214c17f8323248e1c22050c22b046639ba04dd32b047a52b49d6409380860ad202fc04d046e01fa02ac0e7202a01fc1368603118d001e10f8cf90ae100063038001000e015402f8ef71e59017e049809b000e14043038b8f0d9a001c27f8607088e024c04d80550522001c28080010c0e3a1c02f86371835017e626869b0cce3abc02484ff030e2ec402f832f024630444264093800e) (ReplayFast.packedGroup 6 0x4a440de439d80fe00f45c8828b04821a1a02fd28b00bd0b8627782e0873337dc0d28e448607069472042b582ce526204ec3ff01390aa61c18e8283eb07d40174285828a4e4213fc1dd123909ce13e90ce84e334143e18d6c84db3fc45fd8c3b175507ce1d381f284a708dc519423b88be11ac89a9502846b09b413f85c08453169c2dc828c843716ac8c542158b4a52ea051c0a3045107b61f183cc83934ab423e40f184ae0332003c273082e001a04cc5e3085d024e36e894b06c62572001c681097a000a02fd4430429000e001814500be4e6c00181450cfa024c02f869b00020264237847503063f7499d867303aa3e74329807524720a1a04cc2070006051433e809300be094c34d80010c0e19cc0ea8f9d210201d403180cf01ca0644080809916be1f1428780f113be0e247ab4099850e491491c81e10bba0eb401780990519026e51484ef1445024e33e8003028a017c0ea80df01da033c03a80771f3a05dc0c0834704a6071c25b8355097a07b4a458fc10002277c04986bb23ba086c0ef809b12720dac4d1409ba89a41d412f40938126086c1c181c880bf1a6c000809b0d72142c33e805f22da522c1e3839d20fe041a0f6c1851f4502a670b83251de5017e00181450136142c33e85090d761ae40da81af03a6065412981c70d3612dc00086071f8241fc261844f04e202a40f68183015602d4103805f056a082c23e8461080a08ec9d98234847736cc7078bed1e15017e303844f00be09dc11d81df13fe27f45028bcd134502a60c080a884e306d48ee825700be305a0f6c0012676181c261844f0d360ad4138819108ea07b4078427191ae181c2278fc1096e0af4169823d050a125413840a98a16130c1e6860703a6113c0da82a9015227941c189de856b130c7ee928303ee07ec922937b05d902a60548f211b663cac7078f0b07ae3442154c4c30c0e113c7e08145038e12dc15e805f04ea09ac15d928311ae077c41f82718c1a2b943dd41c58b56519204dc673098612f433e869b0002026c2ff948b207e0f1c1ce810681e302a4461409b838a000c04d867304a603c20f6c2bf058607b44ef8cff07121f0c6ae423584760ad415f89ad134a0d2c15440f18d8616942da80f105190716001818502ee060426184bd079a074c04d867304a60514303844f23b206543618987038a16942da925d01920a2c013823503f60ed40ef8c37244e375a04dc67323b2000c0e982530c0e0b4c11e809b04e10aa676c8f590a723d32105c47104150a1627f8c0e84e31b0c00a80f182ea03c40e2409b8ce6476430380030cfa074c169823d25060514261805f28ae2fa425e8253000606140bb938104fa41fc15e84b70002476446b81770302061430381c50d86026c2d9876a84a7094c00184bd23f5094e33e800303661a6c339952f0b5e37020e4cd4f039233ba04dc495068e18343d986d9050a097c129835f0551000e340800100060c0c24c8271028219f435c8399281a026c000867d275a181c92b833c87a3521c30643a7870a0e0479c427180060c0c35c839909324dac0a0869b0c0e048c231928f08fa169c2dc84ff088e09c40c3828b185e2fac61c8bbf18be1c5c60f43998d360e7c030928f0cfa32f219ed2cf06770e1c60d42fb8282363214bc2970f8508ee17d823b1b860bfc76c431d831609ec0c642fb84760bf417d8da88623171c963825e8607000c0a0869b097a19cca9785af25210a1614282b521b2285460e8a3c85ab13fc21884290166113a15aca31149629043b48a388553278c4f589f70ed227ba142c9ad21b226ca13cc133192109c662e8c0484bf195caa442538a062b2c55f876915a908ee76a8dbd06063ce20ebc02503ad07069d69239038108a65bd8d7f025e365a10bc19b033e3782105c107076907ce74c837d1d4107c6a2b92f11fad077e0ef8e1b063e38120efc321064a3bd202aca3500a9075e01481728357118c22f94b0829313b4279898e820f14bc86340f181ba023c7cf40a7916e3482050c0db126d024e93d860304bd01566208d270352377a006c107126d001e1cf806105020a14139854926de1702001c0010cfa12f426186810006015400380a70142024c27f83870019028e0998a8a801b181c0a4800d1d3a37446cb400d880e181c0a481ab01e2003466a927707420e4c1ca83c71be9003601b8043025e1c948b387490726003437880a3078e338a0d5c4071be606ac078c0f11fe106ae09780431f423382049c0010cfa1a040018007014e028430384c300aa05240d58092814308c4114822f014106ae340867d0c0e075c0d583db03e24d7c071838f19ee38740ef8d5883e30e3c7a341ab83560e3c70c41ab8c0e06ac9af80e3071e33cc6aa81df833a0afc3e141d78c0e075c223838f1c35075e303844710a60e3c6de41ab871e3cfa049c607000e19f404984471fd9024e33e868100aa029c30384c30292000c7fc81d703be37c46fb935f01c6024c68d8a210355077e7fc860703be04bc2238e9883bf214c02186071b3a4d7c07181ab1a25075e303844719c906ae041803118c9052606780db01b2113c67240f19fde490a053c00700aa000c34084c3097a19f400086070292101c27f81f1014e36bc7058f0f03be08b40d540a7814e075c09c81f31b6e36046da8ccb1b62010c01883db01e107ce01981df19ae)) (q (ReplayFast.packedGroup 6 0x27bc15f82832a0e09dca468b0491570b745a484f5160a2c742f9911707ea1f9c95d874318690a0e1418e9090fb3b1428b8f9685bb13b416e84f5162d0b7608684f506de41fc0a4410d85ba043464e8aea821b0b74086846b06920d8c0488a50821b0b740868ad5159613b45598aeb0cba115405a818f029621f457387ad0fc640cc26883f9157d21f6a4a90a2821b04340fac50d1d46145c7ae409188f20634328846308c2064c18d809103e9043616e810d0692217e1b18a5083572cac27684f515f5043623c818d0ca206ac18d815902190b7616e846b10be21f442a8ad690fb0b7442f88770d9a0d3c43e8acd143a11545fb8adf0caa172c8058ac090fb21f41b48a5690fb0d3c96b844d141e11e40c68463035611840a581590ef63aec5fc90d10a0521de2868f9890bf0b741a5846b8a1a3d8216ec4ef05ba13d4235485586d2296216ec4ef06c60b72427cd3d035237ea315c5ab0b6618aa04ac0e3012911ae55584f315a900f601e846a90730fb49f6481f80c20f6c1e98c988f5f141482c47a185960b3403f477d859e0b4403f476b86c20d7c499457182ba15c23a4cad30e830d74546473f8b9e13cc5b3473b86c60db449546a38d561a8c354472789de1c9a060c0c123b91c9e22690350d511c9616f82d914091c5e85a82a48e134f1c910877085b713e416d46f5828a3e72373c5e714ed1b5e75f8e39033a35da363c5c727c62db235ed1050d551ace14c829d1a951ac68ca86aa8a7314e40d281a71a4914e669881a91bd1043e08785388cef142c35e4671872a0f4c1df464b8df21dc20ccc1991a7237d40d18e4283330664695819d1bc506660cc81971a3d18de1ab8ffe8c5f273c76245bb9c7606a46bc45b789fe1aca10ec959043916a62e58bda8b27171ca2c458d80821b5a08cc12b023115c62ed8bd085ab163416a44278a12109a01dc3ed007515863288b848aab17c42aa455b8ce22eba2a6c69f172d14e668e81a51a5114de281856d15b914064278d1d033e34d226dc36506be252a248c36b0b6d11be2d485bb086110ee3379484801710ec00541f183e20f22216c69f239110962f181c5086102ee04580ba87673d2c1c18f3485db0b1c162807e85cb056c0b38510843b4abc10e82e506290b6e363939e85ab07ec94142b58842111a003c00700064712148cb2107f22d0213fc5c727c6552207fc419032502ceaa38ea4801311f4483820a800f0024303800707da49c2051c0d301ae331a01ec4f309da27ba006ce151de210946dc40098c0e000c00383ed00121a0c333844724ae1afc16d85e30b660ecc16a40098c0e001c1f680030cce1a1c223877524ae1afc2f182150b6a0a2c18990e0800f181c0018007052203fc00484c50d060fc433394bd0d7e136c26b8603007a11f40bd93f7048202ca004c4c50cce000c00382910d064dac0d780a3037241ec0ca80ff07e2181c01e800d0cce1afc0bd93f7048209fc216800881ff131415a866700061afc2d285b50c06000c003936b05da453407f42ed9f3a424a004ce911a8212446ff80091cfd0ad60018007035e06e429b40ff984203fa148c501000e05f433380070d36081c0018687098a0a44838906d0a02181c35f846f0b4a16d4301873b007a05ec14442918a02001c0be8667000e1a6c1038101000614e483694bd09b61f1423e82b505224a141764545968e3ae2280c0030cce001c29c86bf0a02180c8a68537984214da29cc0070a72000c33386bf0b4a16d483d860720da1314343803d052205ec2a1cbf5051114e600381b90a02308400180070a6f4dac07fcd731a16020c07f4501800e000c3338291050a01d487044919d3e37fc1918e7e837b06f479b442d8876360c88440b38a8a0b6a003c00720ba02cc28740998bc6026423a842c88df50fc45586be8167181c00384ff000602cc05a8190837b3bc42a98f248167131426186670166113c27f8207037910ce05a818a837b13fc83d869b0d7e49740c0931f037902ce27f80b303a6062a217c5e304b20a2a050c5a52a010036050800c882f34fc72481a31bf9001e261842f0c0e001c20b818924e61314333800320f600f42194417885e060c303846f197e13143338291000e000c20b9399273a3e7403a80cf22be438434186b11e59105e303842f08de32fc0c184c30cce11d4003800303a606cc0da8c3320f638cc7b78f791a16376c20b83d3189e214c10f82d2885f001c0c6842f000e4e64072819088e3231427688fe88d7276427789d6807b039c80a8067007910ce0018eb91eb60e34796442f8cce000c003907b031a1314261860703a610bc01e806705a510be3038447082f3d6c204c37f1e590f8e1f18e4b034a37fa1f1c19b033e37a219ecc0d067a34c40ce8de8876b516c79b439d8ca61a1c18790e0867b06640cb8d24829305244bb84ef12e503fe7198ddb1576342a003c33d098a130c333869b0a1e117c27c847d14ba081c9228401000e3e7418e40078cce000c2d98607088e1a6c1ce818b000e1a0c07f8f2c873b06049cc81c526e64da4343433d867a199c001907b098a130c35f85a50b6a0ed4024931f07390ed600186670d7e16bc2da85a520f6131434d81bd098a130c0c0839d0c0e111c03382d30f950cf614884c50cce074c03a8607088e000c34d86bf0b5e06f4070833106790e9e2c3807e837b) (ReplayFast.packedGroup 6 0x43ba14fc4e709c9063e277818e82db13fc0b6426d8c422872060c2c7018108a607789a282d301ec0b44139825e04e2113c4bf10010846300821084170fa410542078be22ca20e0c5c915fd05b6173856082d301f46234139844a0caa030c3d514fd00fe07783ed173100ee23884ef09e622ea009c2070a6a00fc027804d0096004c327852b0a5a00ec340867d030a0c5c86d8bb710b621744238375095e1f7201dc03b09fe004c9b88534807700ec327801300c2060c0b48535007e018c0248067002616bc2d38683241e18940ca82d317022e8c14987c2807f081c01f80130a6a193c0c18061027205a618b933a8273004c26187b880c3004c0c18228807f081c01dc185002700ec09c80130a6a05a433e81c1009a089c027881f00c200dc01f804b02da2d3c3708703009e0134025864f0a5614b454f8319176e211c42d885d0a761f746308c7f184e2f12113c26d0466089c615426d98c2089461e41c1840e0704009813900762a7c2dc87a683833f0429a816900c20e7c009813900764d3c26184c509f22a7c5db864f063214ac3be86cd000e28fc5278a45146e50bc5134169802600ec6314013807604e43278169063609dc0c984ff027214d400980ef0f45004e29a8169007604e432086810c9e0c6c13b81c104da0b1c0318061073e4d3c27c81890686004ca5e897284db14d434186810b5e169c312852d0a624bac09c8243028e2ef4197800118da24420e0c4c30a6905a609c8535028e455209cc535027200ec34093d0827300ec5be8c0a8077081c29a8641007604e40b4829f0d0e13fc41341698a6a04e40b4867d1706070403a84ff0f450706030839f0c821934323852b06ae07020b4c03b25f104e618985350c8200ec343826d153e2d8c25e80070d92061c0bf852d0a5e42445b085af0b72231c26184c505da300c6028169027201841cf9327006e1b843778b7516d20b745bf4b638a6a12f465184f90a1909b6296852f0a6a00ec18984bd212201841cf93270a562d8c0bf8b830c6e30a46038bbf17d601841cf80f704f209b25c1c5a7030e16e41454139826604e45d943138a6a19f4656403b82fe14d43418313028e1a04320852d0a5e2e0c61284bd217642447fa881f030e302401d804b02da302c5e3827917e12e0e29a868119592d865b08bd7180d0c4e030839f0c821934323852b047e0c4c0e04b7d98aa0e346424b7b894a04925bad32d17d52d8e0b48c0496c3011c0208b9496bf090484d4b4f969e2fec0978bca969f04b409c8bd2968f2dcc23c43038d3a3f8a154c2a90342066c6984217842e0c0c6f74b4381da3f6a5a0c3e1276d2cce2ea9478966312f40034b2b850e537c14643e59036112c41b83e500312c861138da495eb035461f49df889615fc335845d269e12f4a7e40a38146277c674455f8abe2bd2359c6b31de20a8c6a9432188920f9c23d431f8b5a42fa054c0a906420c7c7014b1d8cd62d3a586d033214d2bde256804f170d2bd612b8af30515126e08d83308927126c2494af3a3ba40141584ae5874e50e256bc4c1097e01fa545c57d1f7d0e9e2c283a694ef11ec39084b085670d8c1594a638472401a255c45d29e612aa52ed34f200220da29ec0750a7901ae2f1806a94870d9454643d187a2147251cd0170b2e2d8251ac5870d15162e2c583b11fb9202633288088113084c044444187761d0c3cd8441298a1562125c6950be2092a519c601281128c61b48a54944b32748464a1da3da05ba108c2110b0e50e24ffc13f25210ace1b682b284970eec2928455214e553c50e877f016e092c3cd89ff057527962be89e522e9288630082130ad1030630080c0943b0fe4809909e88c311848ab46a78b921a9a2aac3bb0aa9282ea6892f693ff08042ac49e5a68e3f72214c9e5085127ce33282df0f810e762fe82c928550e2e1c58c7a865b1a1c196839c83c7078c17a49e58b5616cc312438b87163cec1c78f1493bf028c0688d40939f136c495835d1251192e91393cb06ca192c38044e789a6139a0a8c57702a22ffc22849b180f601cc22749a38c462cc248ec4df0002268a1ccc91d0731268e4ce834b12d1137e26f834b069e24ea4c9c1a7034a348a30dd1070c36185c5f149478b5616cc314409d84c6027245bc947116d261e9a38fef269525ce248809287d70fac475438b871a0e2c78649478336067c6f342a99c96069c6a041f583ea0aa47494937870e0e0478b491d8336067c6f249099eca0e3479a48fd86422422476c19f1c791db65d483168e4b1c943b648d78b961954aa548c39f2a38ec2438f7e916f391c0d28dfa8c7f18fc34548af8a2e3392455c3fd088d21f622f8478811319a41cd40878112021c2d146c1a57a4c24314457986d2297a27ac15d09cd0b961728f5481233e9c04844e386c2298a26fc96b0692251a235c87d1f310cbe1978fba862b51ac18a444d896a1a121bfc445088601fa1bec07b24390b9675085171ea50b76116857885070964017410d88be14542714091821a1454048815d031907d61bf837d1d01043604891332702137c23c4091812204343668876835747b48aa410d812211ac048850d021a3e620c7c44d25ad043675f838d1f12188c798409183ea04341a784f509e613bc0488a22821b06ac08682dd169222ac3668b4510fa17a436085110fce1e4c1729523031e))) (q (q (ReplayFast.packedGroup 6 0x354a05fc0171d22060c67881791ca202145a78e1500ea3cbc03e84811e6a36e45b18131001a143c2638155279a042203ecdb9002e3a4403a8f2f169e259c70a4079802e3a440768b4f1c2a12042438f2507c24d1c7f7934c80eb005c7488145001a2d8200bcf2d002e3cbc1f6807919e2035c03a8e51001a315c79a936b012a38546a98083157636e203cc0171e5e3cb41f680b525fd01d66dc80f7245a1c0437c8719002e3cbc0e5800d18ae3cb41f680951aa6022c0a988e2802f24dc00b81870c21005e67880171ca2021479a81cb001a36e407b8f2d245a1c04385870d0e321ddc0aa84c700ea120428740759e6a2c9c0e584bb022e2ca470a401782fe1842006c0171aa62dfc00b8d531e5a038c03a8e91017e33c406b80790dde0034797807d1c2a04b4021819501f220842038c231e4a0f549ac8713126e534479b82950221037661193bd080e0e4c1e540bf9e5a005c6a980bf01ba003479780751d22145c799931f14160ad205fc00d1e5e01d47488f2d0842184203cc07d1c2a065438780790f7a36e203cc70f00fa385403c83251de202fc0068f2f002e354c62b84871e4a4c7c15682af1e5a14ac611407980ea3a4403e8e15002e354c0ca807916fd02fe03a8e9119e21c3c03e8e15002e354c0ca8f350372394403c808506ba02fa006c00d1e5902fe5ef80bf0e39003603a80171aa6003457e8147001504460de8ed280fb2dd400bc0171ca201f470a81b71e6901f600b8e5100ea3a4405b8111038636e40bd8f2c802f005c04581951b7203dc03e87010e32054e1af8152802f01d474888e30dfa1c1400b41bd85022df205fc70500fb01d400b8e9080f304b49044075832a2d3c70a80791de20c9403a86fd0e224cdc6dc4075832a2d3c70a8f35036a06bc728807500f23bc403e8f2f028a354c15182b1011600349a18771017e033c6788bbd1e5a3c941f6844f07764894868883a80fb0c946a982a3090204c424381151e4a1c5438987330dfe4d0c02b820d1e5a1544a094079809a00345e18075169e385403e8f2f090e3c941f08f2c80eb3cd40ca8b4f1c2a06bc72880f900f23cbc03680750e1d01e65a78e151e6a06d46a9800d028a01f479680ed00f101f61f68f2c80f333e403f8ef105620a8c62440758e0649646dc4017a45a36e2006c00d00ea01f42248f2c801b005c5a7800c802f005c006c00d064e002a00bc079002e394203cc0791aa63854203800d032a03e404588fd0e1e1bbc38d93c7066e192c6784079836a3cd200bc1af1e6900367968f11048e003400b89191d2208fc769803500ea01f403c8b6f1de2011410f875d1e3e0ed497f9271276e101c21186072a3a3ccc2c185fd263e354c06981bd05721f241c983a30a2e1d3479786e1093a04b470a41bd9e6e3c940de83950ae650541d140179e6e0f6c796875d1e3d003678889191d2233c411f8ed3006a01d403e807916de3bc40ec8247043e065400b8d53001a2da470a400d832a00325bfce5103723cd2006c11100ea01f403c8b6f00192df69978cf096eb354c5b4c1bb1e69005e06b8ef1008a3cdc04182a326ce1bf4397929704120c942a881bd1c2a005c7978aa9827653e248cc07500fa01e45b78ef1032a24640d681751aa62f9c678491980ea01f403c8b6f1de2394448c81811b7233c40428f35169e38540da8d5301a22aa248ccb4f1c2a08fc769807500fa01e45b78ef11e2e24646dc4b63969e385407a8db8969f2d3c09e8b61a5463cb25a7c1b31e6923ae1f788ea965b01f410f83c70726323a325c1811e2d05ee0e594051aa624dc0bd864b19e12ca61ec83d51e3e3c941cb922a964f04cc6dc45b786aa4b942db4b0980f63e7257fc2eb02be46a22dbc25b06aa02d42db921285b7059c16d4917922e4bac34541dd9f9e07748039408866f0cdc5ef411581f20c9408a4aa983520c9464f93668fdf00b41e3430b806600d4408830b0fdd2a7e6a583231a4929fe0ce8e7a94cf438c3274a4f809643d2526d05528d5120e24484831c6d12167bd84851c5128de32a9548943b034c21e49ff80022ac24b8c9ff143a41fc4b84a1d86ce299a3bdc4ef0ef527fe533835d1551268e3358eb292e713bc1a591210991106e93c841a8617195c1a693d505b20c2a3d4c5eb0f51216e82e816115c60a0a20dc2b310b50a0e12e82828823106c20884be92cf04c407a9228918f173c2e58b0890f70eec596485da72e1a3242dc9c306ba2752413c36310a9207e8228a5890030d2c1a78a188fbb19842aa47c581f6421c82a91448607038c8a042dd889643bc12382dc8027004c18144938026124a3d3c01313fd0cb6009832c8c37004c30d47178026534a11ac0130469194e00992e0885b004c216464f80264e2a139c01304e519360098b268243004c09040978026025a323c01310f5025600980948c83004c5264629802654aa312c01312cd188600990508b83004ca5245b9802652822d7c013293916b60098fde8b4f004ca0e45618026501a29dc013269114d60099198854b004c152410180260402298c013270d14be009928e8a5b004c894452b8026492a273c0130f8913960098ff2897f004c2e044af8026194a238c395077d0f962d685b50c490dd62fe950e8687312c1a2432ba362427a18dc5d10c510c6605b91dc86273f0ca1242e78026038438b42dd87ca) (ReplayFast.packedGroup 6 0x11b4027801d0036007c01080491222451c40782ad03960eec0a781a91a71077e03081df0ffa143a0efc6c900c211b4081806500ce142c0ef833105e6000448888fb05a62392179c00111b10b4e1dd85f107f213bc2cf909e83bf077c441887510e221e422a84b283bf013402581de8543013402485fd0575040e7e08102831f1ec4a834103831e018448f86cd08da245415088ff056a205c28588dd11d20fe444286610aaa040c46242b580ca018c024804b032a075405342a180ca018c024804b0a1207540538816831f018402786cb0d92219c492891520d21f9c3a187fd11d205cc46287c711b905ce27f8465114a14320a7c04b1bed040e2b692b112150186081846d1f820124026804b00c2237446a818f0ffe225c0a78173112a059c46884ef0dae05fc438904d105a08146a48a7f1c0d05ce02580490ffe053c00e801b066605cc2ed88cd10e2044c717418f80c23f0446e81030d5e23340c7804f009613bc96e814b261e1f7c3c29053038e05e47be851a831f1ab44684061820601840c782a1056a2cc40278f75009235bc0258e2f095a3e0c098848711c248640ae8e5a856b1ab447d42a18d92040a0c7c46d009e224c403880d0bb631bc401406182063f0415080611f06000c82c804f0096063c4724061809e012c7178f7500c2375a150c04f009638bc24082a1000e227c7ba42a1854213bc82c891e854311b47c486c91222221427f88c0831f19bc9b141039f820b4c08182a1056a063c027804b1c5e115427790a71f121dfc3c087630fb6464c27f88c90b9e4f942ec84a91ee90ad67e0810305420ad447884ef149e3e2425b85d905df13fc46442b59f82040c15082d30ffa40e44b884ef09fe3e22150c2d305421ff447442a1924a0fe488b88a308aa1f8c275903308ca13440a592dc82073f0408182ef11fd040e3fe8fc105a60bcc2328f89032a0b4c027804b05de240c470803b1c5e445c32e87e70fca1f8c3cd876f0db20a84027804b1c5e23840268f830ce619f434085671f1e41c447b88f5056a156486c856f091a3d0c22b8323069e040a179c04f009613ac177890311c238bc88b87e91eea1b6c243851885a7237446f82d305de234417987fd11990bce96b86550cae234c5fb885085df13e49c0815d08c90b4e46e88df11b200043fe8851119a195c96b82f111a213cc89a88b4856b01342a98f00855f19a420e42ad91ca176c47d42a1890e3dd2096c5fd0259066602780490096066203cc60700c6019c14982bf00f10a5628291350cde1a7425e84e7103620dc2978a4d099e13e48be42778b8e159442487fb0f660e34a2242258cce1b14342420d91520b8488f88010caa2ec456d41d98b920fdc5e0413989f2117c0018478823304641a4813906c2137a09cc0ad0d5a04e20e1cae7037b001c94e41b98e861a9c3e38502823302b408c84df06ce298208cc0ad02ba22b41a38abf02322acc0dc86ad15d506e627c85f307ea0574a558acb2576445c28187e7273e1d0c2d98437076e219c33486a715cd046627d83fd0bc602d48bd8119028e2dda056c347069e0d2c42581b92aea06f40ae80ad0b9e13cc50785f302f618c432a86b719761f9c27c858b05aa1d8c5e194771f8902b61a5834f0372212c1a380ad023228320dec1b92aea0dbc26f41b986960d3c50781bd17c206e40e184df0b9e13cc3c6878b0ec64f941cf84f9097a45f20e1d4fb037306f45f0834b069e06e44d28599069e0d2c0de8be11422283c2e7834b069e13cc609851d0fa61e2c65d87630e8617749f287c7073e2a2c28141bd86960d3c42583470d3a50a405a917b0232051c42d841083730d3c1a58a0f09e6067c35684de833f44743c641878bd643c20bdc5cf0be61a4427991270fb21f443ed87630e863eac36d8fc521e2467435b87c3054218d4a5f4155aaea55da0a9d57514a102b6056813990be286a056c139068e2f8405a917b015a051e30b8214827321941a5884a825f07b49308684825b175c1ce92f70b4e0b2486687e107de104a08cd17b28520f9c05a92570eea0eac03540a7992e067c053411781ca0752088c36706ba25a2082d1a723f619bc29740bf8c0654ba056c85b0b590276056809c817706a457a40759a2e01d46a081cb00ea35040e780ba80eb01d46ad804d1a96012c69280631fa20654192804b1a4a489c68b40bb80963494096803300ea356c0278d69009a352c0258d2500ca019c19882ef11ce442c3838487164235d43418d7c80fb19240844075809a012c6928a9f00fa02ec03a8d16817702ec6a280bf050209dc6b08389001902fe177801f0176351403e804d00962a7c6a582251a4a04bc0278d690946331c0188d1702320bf43898d6104ea003406c87cf1b4a0f4c6be93f11ac902ee17f8d1680fb345c0258d25009e35a4243807d0912122c1938ba1174a0bfc17e830105e635146b087c10f1209d4976851e80fb01340258d251a9604e439e870311ce345a03cc2d3001901d68fb8118802f01148a8400d802e3a445a7807500f2041406f800d18ae075403d80951e5901e679a80171d222d3c70a81751b7233c403c8d530106034455d4079a80a3cb203ac0171d2201d4797807d017e02ec728817500f23cb205dc0171d222d3c70a80751e5e04c45b18db902121c0438c807d09023cd4006850f098e055405d8081295e)) (q (ReplayFast.packedGroup 6 0x124439d40ab84b2512a013c027004602ac081424d8d4e1e2a0e0c5c929061eec36d87b320660afc2f683f7038243cc266878d049a094422c845b0e3d0fee15e949287a70df495143cb827a4a8a1dac31f072a423a158c141056104860a0812080c7018c29643ab827647a200dc01b0b6d0b6e00d82da874f006c42d428380360a0a1d1c01b0ed900fe00d803e872b006c431438d80362d1a1c4c01b15c90dfe00d83a686f7006c56b426d803609b214fc01b053d0dde00d844c865f006c19740918036024219ec01b06fd0cde00d87a08647006c3be42ed80360bb217ec01b0c99003e00d800e85df006c62842d38036228215ac01b12450ac600d8912855f006c36f42ad803612d2150c01b09e1095600d8bc282d7006c0b5420f80362eea0efc01b0a8d076e00d8bb08353006c270419980364fca0b9c01b0eb105be00d816e82db006c269414f803623e2081c01b171901fe00d8b8a80f3006c82f4069803605b2033c01b0f71019600d8b7880c7006c1fd406180362dca017c01b005d015600d807e809f145c69d404d915e340a025d30f099a0fdc4b8404986be0d744dc403b8352379a00ece091dfe121c783401b9f82006c00e8369110d006e03c801d00360da4423401b803a00ec00d804b00aa018c0348657069e012443f85ef0cb61124438872722f221e42cb84fb1ffa4aec43a404b80c6013c034806680930da400e403b80ca006c951801d0076007402a86b500360124025837b067a0134366806110fd02362418484809b007402a86b500360134024804b067a06640e586cd0c3a105c2a98ded1a66068c71f407980f2023400e801b00c601a415982a1089d023603c801d04ae0aca03cc05522b101d64848ec480ab00741b7801d0076056c1b4836310d500ee1b487f2803b015400e801b00c6013402480690076188c30a844929e21a64422835f1161019e433844e80c3013c026861d29d1015600e86c90077018c01d801a803f229445c401d803e007201dc069089d007e00d806300d24e0c227401d803e00744819011124a00ec277848110ed00ee808801d09fe232401d805510d22fdc03340558036018c03480612022249432b8055003a240c03a84ff297223241cf849f224d01d62c4805480cf006c031806900c313fc2284055803a4044177803b924a240c277890f23261f443ef9137003f1ff4478401d8036018c0348449114a0194033806300d24dfc024804b03aa243200dc06500c6019c034805503be0ad400d8079003a211446f8f91003e00ec28381728077013c7bc88f107760abc48d401f80aa0ad47c882ad0a2614340ca8481192a376a00ec01d016a012400e8407003e01540ef82b5003601e403a8f911a16144c0ca8708803b01540ef82b5003601e401d8061003a23142f08fb1118900ee02a81df056a006c03c803b00c3023445a403b803e1a8401d805503be0ad400d8eb1003a22ea00fc05503be0ad400d80790206007c8bd8828803f0ad4030805503be0ad400d8103114e053c02780491f2201e403a8cab1ef210d400f84f90cc6119200fc5e9009201d402685b309aa53c489782bd118a171c00f860c820701540ef82b5003601e400e808d8b9217a4416808d057a18343d88fab208a21c2046c04d00920ac200ec05503be0ad400d85c900f2012403a804f009a053c1fa8cab1ef2007ca899459003a15ac2a9883b004319a42b3401f8bd21a4c3d987b10f563eac04681db208a41a410783630e5e095200ec049009a0af4158401b8036247c081801d11f6177c46084ed22b900760ae84f68037248400e801b003e00848a3810305a623ec8b788a511810b4e1b1872711520d3c0ad915910c1040e03280630206203a15ac05503be0ad4169804905fa0ddc43880b900e90bf683f846d101a1fcc102814e856b0b4c17e82b520fe1fb2180c6670d7d0bf639487d50b710b4e18082fd06460cdc16983610fd90b4e333882d08da20eca2893cf10660b4c41a433785fa0c041af832388da209428191c5112a0dac3fc850928a22274169889886030bf4180882500f222a2180c2fd06020d7c42043018cce21ca17ec69b0e521f543018257097d0bce29c81790b750ab60258e3283bf0154024804b00ea077c0d48e3283bf0ab40a7804900ea0a8c0ef938305e5077e9c1814f009201d41518f910a1a077c0ae872927410bce032806300ce01a49bf87ed0e521f5431083630ff10ab69f4814f009201d4151839d03bf21141b4882282e74dfc081c1d50205053e0268f0482070124025854480c313ec452846480ab040c350814f0d9a0184032806300aa07540ef8173055a13cc45288c882e700ec3fe8172855b019403181d5035e013c4338507114a13ac27988bd116a25c49cf83f32575077e030814f03be0184081814f0d421b3402a806500c60754156836306da013483f94f710490ab6030806500c6040c0a7805503aa141c35086cd055a013c433891b11e2237c1dd8f72855b13e40efc7fd0a19015635086cd0092012c0ef846509d60ab402a84d711110ab6027886700ca018c026804b00ce01a49bf880d20d20d8c3f187f90db2464c405803917ee0d545fa87f10fe60d3c05441df809e1a84366886729b205740ad8c810296077c458835d1115077e1b190690ef622720a7c06103be131c28485050d9206f4032806303aa) (ReplayFast.packedGroup 6 0xbfc0f740858a4a148c11983dd0ae9017629385230749016e24e8c6b008e014402983d72771014e29385250902127463583d7077d01460288bfd02662ed2028c05100e22f540958bb480a3014462c8135176901465f28bb502562f5409b8c7501ee014c028805b025214a4293808516e2039402e879d0e561b3c0458b93036208341108c2c80bb1a0c63e805d00b614942918574810b2f945da813718ea1a0c63e80f700a6014402e805b0a52149c2928523010a1b443cf8574844314a429282090526031401190a4841b06c406f8239251a2d945de91fb25d6298c96041578c36111c88d841f05cd027e32390ee80970fe422a897280570b242238fc12a4e00ac366804b02ae027c5748abd15ce40e4aab84f915a5027e7e082c9013e0d8c5ad409f832a0b2404f8b2306d229e204fc20d0fb21d8c2e784f30526555c7e2809f090a0a9c782834b06ba3d6c13a818502fe3ba475c8e5f04421cb4997420d8b9e0d4a0abcb1506c62ac2025d5271f820af402581570fb21e4c1068aa71566171ca22420d866a171ca228af10bd218320abc04b2a4e3f040ab820d066b0d8c58b420da7aa00041b18a2a82af2acc92680011419012ea938fc106921ecc3d886d90eca012c0ab8abf249a08320abc7610b92549c7e0819505260cd40ab8d730f863f14a8f84f315aa000408c433585263d6c13d848502af02dc0c3404b9f82549c1a487b30db2012c6558caf0b92065414983b107ea1eac19a83391eb6397c13d815702ba12145578f90876317241b183531649012e2e485e90bd6012c560835389e622421a4d527057a544ca8385e915820b961ae8a7c809717a42f58b248057549c7e082c9088e065412b82c5057a180ca44859921fa012c1a98b0515662c4c57d8aef07f2115400385eb081a511401585c3092a15ac0ed8a2906920b94853877f0882199c7df8b11268e45da172c4eb0a923efc13a83b104aa0b92206cb130bd62c1422a83f90f6a1ec43b28437076e0eec0008b111452522c2be8a6d10122c2a1a9c00906a60d7453d43538c060a4c15e83f506a62cdc5a2888509da44dc22a8b570efe1f7c33690790ec61d0c3c2851d081a16547cd87c308720edca4585690cfe0a9c5cf440d87ea0a4c87884370f860edc20791750b9a2d421a9c5c9288a1ecc3d887610eca17ac00385c907ea43c43e1840d081e0e7c3c1404b8b325224a93819500961224279800906a617ac1a586c686a712341a9849186ba29ca246c35d14e11226a44952712e21224553848b86ba2992244c5c7288a1ecc36c800117c2212412f8a228097012c5588af915da2c0c22a834b07f225cc95b8657118e076c513404b8012012c58d83531631012e2e7804b224e4a6c244404b8b9e13cc14987d90fa21f6c3b187430fbe1b6c7e287c30e8213cc2e793e51f8a0fd42ec87b70096548421e851d08724cbc2f886f708e11226319848903b62cd451f44898caa18cc59a8b3c890b342c3e18d72849b09343c6429787ea17ac2e487630e861e4c2d1840f21e20a5ca2244838ada15520aac2c904ae52da0a9c15502a511b634a83f90f51119636a933288b30d54a1044578e2e457c92f404f809e35aa228c46305d612ba18dc26702c60d0218cc86f077620aa0e1c1c321662b9a12cc65b15c106e62c4831a801302fc86b81b90012070e36486c515cd002600490d70d8a17240dc860315aa13b40e18acb291225ac55f81cb0f1a17ac3c583d10e860af418c90f0838706e427685c921ae1ae430191370efe2afc353824b0a0506e686b86c90cce47640dc82591592522428281c312d1096612c94890a0a070c301896112ca17ac22842598372180c55b85eb04b2258c2cc8ac308a315943b387b321e2541c05b82bd23b9096627981b90d42072c0e1873f0fa6096213bc78d0aca1e1a0dcd0d70d9206e427985cf0012114413b8965069e072c5b344518d420b8448e841783961fea0dcd0d70c06199c364859903722af455c82e1069e08360008a0e8373083427982e123ce2b4c0dc87d8841b0d3c106827795a60004509420d84ee08321acc4b120024d3a0e1c4f303961e3439f8ad10f0e0d3c2b28a1303b62b3a09cc7990f8d002622f84f90d36101c33381390d8a0d647ec800910f904e620b81390a0a4e0c0e141398c0644f482c86c502722b9a20bc6ad082e25841b38a54882f13cc2e78416889b1aac35e87d9096e1d8ca72917c882f117c27c929d08fa12dc1cf906e84b32b140ed811882f713bc3514103820605ec4e48451082e2744a6689d3089a1f447d587df04b227542778747138d113620b89d108ae273495989c5089a449a22bc17b1392040ca9891932992272a228d4fb1395105e00089a5082e09644ea84510cae201432f89b488a305ec4e4810309d652ac4e584ef082d10761db8bb882f709644ea8fc113a619740bd89d10f5a1f8c36c841c82f73f044e9825913aa113496b89cb020609644ea88a5138a05ec4e3444d8cae19544d28bf71399040e12c810313a910d625e929c883b493421a44179f82274a12cc9c7270609644e589d1083a24ac20b8ad9086b00044d2441d93a217ac12c89cb07f2107428588372a720edc4e9843709de2e243b38633161910764e882591396272422a8001134a104c20bcbe913a5104e2e3834f256d09669c189d104a306f435682948207)))) (q (q (q (ReplayFast.packedGroup 6 0x3c5c5a194132526181c2a8923b25b63d9a01bc031002e388c02080511ac203440d1803719f901469c98041032a4854021c031190e33f40c880d91eb6055c78b4041802e010471140319eb6016c7a880311ac200cc7af80171c46372407a80431d4a145ca0b8f630e0e2d0437993ab19f9010e02d8f5107c200cc7af80171c46372407a812b0086321c0768b43089217542038051090212e49a383c728263fbc7a783930bf22cb464783a1097e01543a281430e163cf4085822f21aa09a478b405180b63d441f080ed0892101c0188d61002e388c6e480f50256325408481a30e0e395c37993c700a1016e0198f5f002e388c24383d514763722018cf6500b63d447ad80331ebe005c7118487190e501472b805d036a485404a8cfd07ce0fbc018405d9b92005c711807d1d49016e6e480171c46016c02e8ea51eb6501472b807d832e325202ecc87036a3d6c1f0809480b700cc7af80171c46372407a812b09024d1c7a781090e0e1d4406e8f5a80a305d467e403380663d6a022cc31245900ce1f6803300a201140e393b7031101160228ea480a713fc9b8405180660634022d2a5032a0fb4076814500aa005c7118dc90256014401f8b6f065e2fd40068efb1dba02ec0228d6080a3005c7118dc91e7a183c86a823d00b500ce02880330902005c7118dc9271e3252028c0330902372400b8e23192a005c05994051ec900ce7b2803301da0a12019c0171c46372475288b3007e00343418f6700660f6c7a783d700a1010664a8dc8806f05d472b401981ae014c67e40179eca005c7ad81b30795005e752805d00fa020c7af8f5b0a2e3d8c02080852aaa395c00b93bf0311005e09f813b094635841c38f17048604a4077816f00323d3c7b383e1006e022c37686fd002e2aa477d822d03ba3b72045c2930546503c77d4085810a395c79e8ea501063d6c7af85171ec6010402e8dc903124efc21084a3071e3c5c5488f67046609e2042c07d036e411a041cea511660e1c78b803f1eb502061c7800c80fb22cc03e84991ebe3a9425385171ec63d6c84e93b680fb372424c8f5f094a3d441ea8481026606dc72b80f70ee5017606b80d319fa4efc6b0404187b20f741ea80411e9e3d9c7a884190e420ae454894b3088d00c67a784a900863d9c7a7848702620f5c2ae805d1e2e0f5c01886710aa2154c2b78efb23d24d140688d6080bb0f5c01880d9046247a202dc3830019014e06d80d31e2e3584029921500564c7a029c0d31ac2023c06d8f171eb6033c643841508460a940644051a68e3d42022c195035a395c19281150e6220f2020c3d507b23d441cb8f4e806708c406d8852804731c45da804118ea014c022805b17fa008c5b8817500fa2f92011cbb518e2011402d8bfd01da01740118bd501ea00cc02180510a52149c23280810106031c5c9405d832a01160118bd5176a03d40208c7500a601b4387802317aa32345da404198e201740228b93010a010463380ff107101760228b930082319c63883e716ba02540da8c78808b149c294802317aa2ed407a8033008602145b880830da21c3c37d86cf017a31ac638805100ba022c3de93370ee20ee4149858d040630b49578c15008a08ac622803f18b1022e638802317aa00cc5da80f5010a2dc402185270a52020c36986f100b62ff433c937080bb149c294802317aa2ed407a8033008602145b880830da21d5c06880bd18d631c40208c6700ba022c02d8c7d17fa06642c88eb4817b31c40208c67072e125c63c408b8a4e14941eb83bc810b31c4020875d18cd00ce0198bb480fb008c5ea804300a214a407c80330a4e11940458b93010232540ca94ae80bb14a429380bc80a70104633802317aa1204243934718d501060298c750a46149c020830c80b7008c02d8bd480a70104293852300a631f41ed83a480b7065c0ce8be51726501463c40538cfa320a022c22f046231643418c7c80831d14385802317aa4f2c5da402398f2010409e802318ce14940d98b7b23f62204635848118ea0f5423882ab00b901060118c67006e14a42938bfd008a06545da8c79037606dc5c98be50082034c04580f70e3e1b4437d835f268501165fe8bb50046319c292804518ea0f6402e8c790e961d143aa870b245a505c5f280f3208e049c240847118d501165da802318ce014429190a522be1274079807d18d5008e638802318ea05045ae8123004631d424c8c788047014c6228023070e2ff2011c3e700a6311402885290a4e04f45ce807101da087c5f2805b234e008c0798bb50066021462c82ef16de31f461683dd008a031c5c980d50116403a042cbb500461494291808518fa09044758c15185a0bfc9208293053603145c94085976a2f94042879f0e06496202dc07117ca087c09e8053188a14a429281b11726035414e86ed0dfa1cbc3a78209185a08e41f58c59010a31f2029cc7107ce04a462c805b17fa04f45ce816f043e08f463e8c1500a631d4042879f1fa603945da4053827a2d740298123824614c4641405b98e204a462c8137176a04d463a82b105f6087c11e8be500b6305209ac13518e104de638805318ea04d628b8c7719061064114405382820ac40b7821f047a31f40298c148253090c094405b8dc60392029c0350a4a148c029805b07221d6a099c13f210e0622094c3e701de0062072c5290a46) (ReplayFast.packedGroup 6 0x17ec364839304ce199c34d8a6702260b7483684c50159044e55386c904ce25c41c9895f0b1e15fc1e68503077638a40898a5287130e4c4af81cb03460e242778ab103be1f4c556426784ce2aac1c480191561099e1c987af1562099c27c93d687270e4c3568aaa84cb0994558439383460e4c4b88455154e13bc85387810fb60e2455881df23262ab21c9c50b07124164558426580020e2455581a30b8e283492687d90f2609944af85990723520c08143898002068c277888d111e283492687d90fa21f6c3a187930fbe1b6c0348aa6870b00045f0438381d6499216ec68b02da1a12133c295000e099c26a887c84cf16cca97426586ce294a130d2b1033106ce095907f28d905be132944306823ecc2da826705d6156a09bc137044104661078118826b088409a81f4819b0984066411b878a310a072c1b30cd638ec08d86851d8230040b780e4836738ec0d98f8d01da0b721a9c689072a1a121a4c1e5157a2b2456986550b964b5219cc009156101fe03f8ffa8627009401483128543136415043358d2246fa0e1cfc10385054e7e0815282333f0408c430b9f820c2a192cfc1286d01767e0805c86473f0448e430f9f82324a186cfc109bd0bfe7e0853685233f04148403d9f8200f2059cfc10165026e7e0809a82933f040a442fb9f82511a17ccfc128990bde7e090fc85df3f0464e42e79f82205216dcfc110210ae67e08b54856f3f0454e42b19f822982155cfc1151d0a967e08a8485473f044f7429f9f8227da14ecfc113650a6e7e0898a851b3f044f542859f822afa13ccfc1130509a67e0893484c73f044ad425d9f822b2a126cfc11435090e7e0898e847b3f0456a42339f822682118cfc1138108be7e08a7a845b3f044b5422b9f82266a114cfc1133908967e089e284433f0459d421f9f822baa106cfc1166d08267e08aa084073f044fc41f59f822c920f7cfc1162d07967e08ae683bb3f045a441d59f822d5a0e4cfc114a107167e08a4083773f0452541b79f8227620d8cfc112ed06b67e08a6c83473f0455941a19f8227c20cecfc1148d066e7e08b2e83333f0456e41979f822d320c7c53d0aee11220c4c4e700ae05d617482da80cb0194132829f068a100420182eb005d05b6340929c82d341749cf936f0b5615220acc6e92041004e009905c82af018423e41418bfa0ab419b8626826f3f044d08113154904d67e089fb154a21bc5ac40db887a10dc06d932882673b14072c3870019013e0fa838501c9013602687c3009d01360268270822304440a640938dba024c1b784e280930124081836514a904ae41382f6825324348a683e2824f179c9ee818e824b05749d040e980e603a409240c3a9da539c1098bac813b0564061809c824b47940c541238cc221ea08bc4ef00d104561ab8016802b180c8e78014821723b47624109808611e2082c47b002211fa07fc009020503f605a955281f3076c4ca40f787f20eec2cf92d881eb17b42f589a88077264c01d8d2e81e7180c80d40e583ea0e041c38f0881c706840cd8d2881bb35440d08e8c80f70c3c25740778b0a01ec03b860114660e241e08213005d036ea228c5b28b103663bc913681af508c00d40d581ae2a5c01b80d51531004e0099134806f00dc9c18a9481af00dca668a94806f036454c8be901b22a6453a80d712aa00dc33685ff152e036c53484f30499036e06d8a8901ae25541b589bd1fc200da06dc4c701ae255406c8a99006e17fc06e850f17d203cc54b40d781ae037406c8a990a162a0453a85091512115420980e2806f037406c8a991526179c01b85090a1629d45448a81000e0eec1fc84370fba1d9c2b59033044a036c84f403792aa181c0728037039603d4a538607254e3ae207ac44b01b22a6433380070d0900de0728607006e036454c81171f3a075400694a701be0afc4de860329e23f3c1438b3106ae2172072c95501b22a643628a9701ba1aec079800701ca13ac277887d151103ce06c8a9925a229d4544836b06c22b644de8a5b229e281a072c95501b22a640e586c5107e2a5c0008a07069e2d9a071c001140d037606c8a990cce03744aa91d9137a0d7c83f8a5a81bb036454c866706d647644de40db89de2a5a06cc0d501af3f0454b40d586c6296c53a80d5151240e43938a69068e096c7fd801a81ab0d8c52d8167253a117c27c93a109860722069cfad016a071200cd0590a160062068d10701c6188406540cf8a1e4162034c5c707f217ac2c99445213e10f421b85190a3a08c406a83d70755004e0b2866709ce17ec2ea80690025025e13180970ac20ada064c14317e9031e7e086cd1f2103163348fce817b268c04240bb8baa0fa41f8842881672c1caad8b16802705840b381e5002502be0b68534815b0c8ca60404f809e35b2047c65d08aa460c3e886ab0b2a165c4df408b8bc64614045825d0719022e2f19185051a02bc1c640858ad24b8c2b14037828600da041c69713e501f634b82f880bb0ccc512402786ae009a02dc6a10159016634d810480af1a7c228405180ee05a2021c4c3098a0152020c163005d00de0a290fa806703f49784031823e049423480fd0c81006634d86c9013e277a00bc031002e006475240178062033c7b280171ac206d4a0193bb0085005e0198f5f002e388c01b84871ea21204018805900ae372409580d51eb6)) (q (ReplayFast.packedGroup 6 0x15ac33382dc842b0144aa440c78c0e031a0e7c27904ee073c05f897b05a62614150851505e244d4279896e817f073c13b827905c608542829135017e25bc49684f3120108560e789850bd20b8c13c81cf0b8e09dc10e866b097a4a6416e821512dd0b8e15082d3839e181c4a78365125a180c01942a1839e09dc13c897d09de53743e88fab130a41144a741cf93024e0c0e7898484ef087413c86550cae25fc1a8893e8477180c02b421d92c20d744a741cf86d2253a0e3c05102f60d8c3f185d2821b13e408641738b9e13cc35840f3a88602fc0799393280614f40274147839e1472055c05105c1016e2748179298501460288173003605cc028834f038e056c055805a813713cc04d405b82e6051c02d834f036628ac0b68948838f3ea402841c3835643ba0b9d19100a105aea3591e2812346bc048415785a22b1a0a3d38300a2199c0a382d30a69051e0b5805b069e055c028801b15fe096c0b5834f068e4b941a091e30296058c0178147127a251459890bd075a461c4a1414780a2006c1a78147068e096c1a0814b09d605ccab69085143d05ce0e591d3028d05ae83f8050828f014483f814700a2006c1a7816b09de05cc4a28277144d067e3c3878c82e70144598904f23c505b6277827682d7051c02d834f02af25041b38a04828f0ad402840ab86d20dbc49c405b80a20d1c0e1405180b602ac0ed805108be13e423e8907255a055c11d408b89f246bc28a40518696014442a808a80a30144045834b09fe068c81c8a3080a3022c02d81db00020d2c1a38579235e0144a4a82b280a30da452d805114ad022e1a580ab00b6076c56f800115d20d1c0a391930fb61b6c045414789d613cc27781a3036602d459983a7028e16b2045c34b0156016c1a3816b034602d427f955302da413c082808b062e0ebc033416d838e12dc290416b869602ac02d81db15be464c3ec8763158219542e593e5073e041425b917081574e0c0b6816b00b60d2c1a38969043a2b4c0cf81a30bc602d427d80ab03222b8c0b9419f81fe13cc0cf8abc843b072c27787d305c505b60b5805b06960d1c9c182a1043a05b428581db109905b61b5815d0a1205b41d1421d834603fc2238339043a3e44284836b86920b8e0ed8ada843b19dc281821d24aa297a150d4971f6e2b6c1a4826589fe46ba0b5c00100b705ac40085c706960d3c02d8a0e82d705ac0a9834b069e0da44fe416b86960d3c507805b0b96077c65d405b86960d3c02d84ef206e55d41328a1902d64b545089535054105ae0ef816a84cb0b8c132432389de40cc36c8301aa7a429a171c34b069e016c27783471d62171caba82e3288a1ecc81986d9214e18cca6e42e3857a0afc08180ff29260e4a150c34b069e016c1a3893b1826099450c84ef0a3a1e2c3c387430aca45845069495020509961a5834f182624ec02d84ef068e17ac2e3836b07a2040c07f83fb03450946000801a842b15ac10a421b8cc2120a10ad2c7224d05ee81986d902f5053e2bd826480af4e0c019d52f0066199c02b814f09ce21f425b8215128a0b8c08842158452195c8b88975253204420a7d1af0a1d015e11484eb09f213fc287845d097a015c1a38323069e053c4a24057845225d44c691e70fb21d8c54d840a80670944598952f0a1e11748ff952f0a1e117434d89a31662199c000805711de041c20289cf11de1174896825720ce00cc53b40578d3654bc28789a30cce015c5988301042a29341aa902100ae117423d90010a9a058c0b74215888e199c33f82152042133c9a7421580b20d540f9420f8c720a5a00ac0150429069e82b952520a9038e0718e4101c6069c69a4207855247ec29c41f7856e0aac3b4822e838713e4107405b80b6284a09cc1390ab105ae32b8655142901460fb86b50126068c0e18655223e1ad4095865d20d2140c334857f0d6e17d408190d10426219c16e805109f205ac150908909e9070e30381c303f70bbc10f41f783ee1f9c3a186070386087c0d182850f2217cc20e92c483ef1f8c36c88190347009c52940b18ad60b72013c389155a076c0898ab5004e140c0d190690fc61b645068657016213ac5f086a88163044c55a8aa7004e140c0d19069141a0e24556839503ee07ec2ee87e5066a114c32b87e70f260e847df83ad040e2ac42e39445070a1c8c15e8347155605cc9d0821b01620422103caa702262ad4013850320d21f9c1ca8fcf0e8646bc4b88379020617f416494f1016e081a1d0c1a30ad616242c98ab0872b044c55a8aa7004e140c0d190690fce1e4c1c48aad250615ac2c9803915610e260d185cb0a66009c2818aa702262ad4391906915561f8c36c919309d6117c483823b08fa4dbc0abd1af09ea1452013caa7004e068c0ab8a0d0cae0e145588113156a17cc32f838922f2172c556857b1fba4d1c43343898346195c0898ab50be6197c27e86b70b2e172c3f38aad0e861ba4a71438582262ad432f81a30b8e13f20abc9ff004e0e240898ab5154e17cc0d190430fc61b6486c92ab1559009e1c48113156a2a9c2f981a3068e0e14558839520861f9c3f187950db2175c12b82c9255646140138289155a07a432a85cb23261504275839f02ad0e565f081a2870b0e140d1438982262ad41bc810284cf219c25e84c31f4509962fc85d129721524957904b0b01044e13283891556) (ReplayFast.packedGroup 6 0x117425e84791646007401384ef020a13fc1cf8b150b9e102c3af87630fbe1f64180408f806e12f48728037011e17dc877408f806e020c25e866b08ba17dc2258247093640848ff84ce810700dc056801d004e02fc393899f029a00cc3018365126500de01b808312d20d740a64083806e2624041801d0b9e172c4ba80f90035020e0a6801d004e13bc22a869100a20b8435589750fae026427f899510120ad44a24037a0fe00dc564835d150500de0418027098e007402882e1006e0d24089809915b500de041803706ba29e201bc01d004e0144170804b06ba007432a8657015e076c01b408381062ce41b48a828107009c00e80ab004e007427780830caa02e4028808e81732c5404c8b528107009c00e84ef0b362c5427f808301ae2ba2041c01d004e166c02886a90fae17dc65b845501062a8a013c0e7004e044405c8195004e039c070810c817302e401380e7084e007402885f706aa005a05cc0b901ce009c0888369133d04360b3810c8223199c0c440278222009c05680e706ae0452013c0ad01ce02e400e84f9114a1ab42fb812306e6009a091c447003a555c58a41158d5a17dc00b40279432195c07080b9003a2b2457480270cca173c27e8abc81cf045456980e720fe263208ac35d0171039e1b380b881c302e421a80e120fe10d43a440e186ce263205cca8d029a1ab400e84f9114a17dc223955714d502be5138099148902b6028801c813f334475a86a4813313fc15740498a16500452e401d841200741b3907f045100761ae81e480271ad402881b08017002c04f86670d7e179483d9383003a00348f69251013249941c1801301ce012405681951802342c6b984eb1d720e0400b86c70f860d541af825c815b02b409491e5055102b614d8c0100a213ac36340998cce4e0c005809f01310076005809f0cce41ec9c18bd9003a02660038048803b002c9c1809f0cce0074024c20d00a2005c83d89e906aa0d7c564401d8016027c333907b057e0a3441788310b8e014400e93cf13ce13bc1918b6d0ece1e1c3d982330fa1007604f8667253a52f2009c0e124c9002e00e866700924f3c83c809f03da001c25b800b002641ec9c1807b01320eec77f8a43040a048c27781f681330d9453c407ba99625643434049813e001c009938306ca0532005c66720f24e0c04f801d000e2c7c0ea91c520f61a6c028800b0092131403d8b3f0a12193c094899880f7075442482e10b962c3c8388b4a809300fc343400ba0f24e0c04f801d000e07540288017096e199c35f85b30b4a41ec3418049001a002c1c38eb5030205cc04c8b0e80930fc40ea8051002e4a4c1229015216e02640b89557161d007602486670d12004c04f86bf0b6a169483d938320f21a6c50b87a700f6003414c801c80f71a1434482472526493c80a83830356300485b91a303fa11cc03d828e8093004c04f866720f64e0c83c9353079e0f34930802d0d1a50cc92786b28027027c05c80070cce1afc2f2907b20f2004c0818049015a02bc8c0808c815f0a7c4d7834d23020c42056c0490cce41ec04f80b9000e41e4342856b011a045414f408d8fba28e43e640498cce41ec0248013813e199c009907f2979004e04f86670d7e16d483d91c50a1202340098167068a53840ac408d815a02e42e38667238a02bc28484c7013e001c35f85b30b6a41ec9c19079034a135c1a08345068e5384355812f011a05643eb892712620cd449441a59f1a26c4a099355118502b627580ac82b3081c8fc81a48173199c83d91c5270641e44fa89e1017214248e889328173080c4f684ef02464784195409f8cce41ec0da822d0206027c8e2850b0d6a05640d88285025202e48fc8d7304560d4a0acd3830cce41ec35f91c50a16527c0da809f045a090c2f285c703860b4c4b283f906461d9c5988158848725a40f28ad3025213bc8fc82f2845b4714285866720f64e0c3b5822d0387027c8e2850b0cce41ec09491f9038614e2116c22d293e4714285866720f60d7c497422d8cce41ec8e2850b036a08b41b086b503620b4c186830b0b8e13bc0bd86ab06be1d9c3c387b30fa21fac119c7df00d108b68e2850b0d6a0d840d8811580a2045204fd1c50a161a6c04f41b5a38a06d424c850b0cce1afc2da87c5034e0d0a0dac35523e206d40e1c179235d06d633386bf0b6a47549c1907b038606d426086670d7e0d542da85a5001647542a141b58cce1afc2da8355067e194483c8358834b446c8a6839882e311d413a854e828b39840d28e3c80ab05c4032403f8d0206d401f822d076a03b40a283ed00aa08fc8508181296d08b675a81b484574fa475a41b584561a0c3408145036a3e7431693c9273a0cc4000814d045a1acc1b38932845b0cc433d92af03c60d5c7ea422b8d02435c25e8681036a14547c841b58d061a0433d906d00ce102400b81811f2206d40d787ca838333042a58371043d06c60098232819f014400b4013845608b4aac822b045a004c11480cf04a20522067c2430456004c11480cf04d20b6c1738277038206c213bc22b045a004c12882288457033c1af8268843b199437540cf8c0600cc009c0130032033a056c16700c9004e00980ad043a0a6c27c9188843b02b40d886c9039e0874409822a815b073c3d7829b03620fd42fd86c9098a130c056856b0afe1f74115421d8f1e))) (q (q (ReplayFast.packedGroup 6 0x1ae91c936d1469018627f80b5084a241421780d306b60ea42de828300c2040425791ff0866000c9d8803f0156161c124405f803613fc05a805f120a10bc1ad825700c246bc8ff80070835000e00180e680bf02d427f809900f201a40f48065068e00dc0358b310d1615dc29e80c900be11fc1cf88d703763faa035c065016a13fc04c807900de01ac07381ea80f309040b8816f02ea01e41f7842a80df01bc120820502e205bc03c847680df11e4035c4c501ce2fd43434065816a178c32186670cd201ac15e806f114a466c89a83fd074e45ec0b0816509ca50141458af300c901be27f925f0cd6199c073806b057a19ec037850d1f7101be07384ff013e01ba035c6670036039c006806b098a130c176841a80d713fc92f406980360054073801702a601441b1824c802b026405a86671662005407d828700d608fc345401581fa13fc59886670d36006c05a85e301d600540c8887d0c4a06bca9740378132067442c801b142a215c1af89ad011628f427780370fb21f443ed87430f261f7c36d8069145d022e45291350b5e022a0dfc00f01cd06ee0dd856d033906c645b81bf007105d61208cb2822f2ae41af89dc81f7178c05a84ff16564322020c0ed237500e608b80f900720da4020894b022e05d407d8113073e06c4028894d0b9e558427987d90ec64f940e74175807206c402880d502ea254c39381ce82eb1a7c0d8805121b21f447d581fd05d605d20fec1b1045624e432b89a312a240ac96b85ef12a6255c33484e6807325740d8822b1292195c020896d022e014401c899721b21f5c39b921103d207f402c902e807308ac4a4832905ae06c432b811700a200e408981e912f20c1c39c9126822f045c00780e70362014400b8355022f06c42e3822b0082014449d8657022e25b407385e910da258c0d88051089615ac18841178082136c07f81a3020606c4115893b249a1f6c36d87d10fbe1f643c987430fea1fdc2d78965022e073a115c0010082464407c896d00820da44a54229839a036a020c35d0666024c1af80408363098c1b481b08447039c00b41c5838a0ca41554119868e13e408c421d898e13bc2898f98803b53d400e400f8c0e003a04fc607013d085e303926e802b181c00a414f829e0072106c2670039055e0ab801c84130dd400e414182820072103d3210039006600c801c815b02b400e42058c0e2d7a068c0d10039080e1f2801c83fb116400e415582aa0072096c12d003907de1ce801c837306e400e41f3863e00720f6c9df00390796a5a801c8357181c0d541e3902600720efc98700390546303815083ab251c00e41c38c0e22aa0dbc62b003906d6360801c834b0ddc00e419f867a00720c4d4c10039060619b801c82e750ac00e41718c0e529a0b7c60725e505b6a77801c807300e400e415f891e00720adc3c300390566156801c829b219c00e414ba7de00720a4d2f7003904f68ef801c825f077c00e4129a9ee0072091c5c10039047e30382fa8237169c00e4115a0b20072089d2b3003904463039250821f181c85b410da1f2007207dd0ab003903e69c1801c81ef434400e40f38d1e0072076c57b003903a62c4801c81cf181c2fb40e38afe0072070c2cd00390376364801c81af187c00e40c38c3a007205fc619003902be309801c815317f400e40a78bf60072051c5d7003901fe2ea801c80e7174400e40718b1e0072032c6070c09017e303844e80b70b4400e40598592007202bc4450039013e167801c80670b2c00e403188860072017c51315ed004e2e38b6a801f0d54007866725ca004c0ca91fd0296096c8c8919f05d6556401886bf0d8600cc02780570a1e03cc8a182c5058e0aec18d837b04a600bc061837f014619fc09e81f280af003c00991fd232255640188033088d013e01e804f0396015c0db8fc72109015e0b68367136d00c600e8603039600c414e89ab0b8e01445b540318c0600c4027c367137500c630185ff02960074018829f044a002c05786bb14ba0a32018cad906ce26e2009c0130062006a019d2e5233e0bac17e40318cce00c2009c667002600c603f8534802700c483f8012806347f401981511eae002c35d8030806700cc8fe844700e207ca019c057015200cc11b91fd02b64f240274057801e01040ad91fc808308ec4944033a5ca401c02f803182b6015a007c6b5003a17b400782bd20fe3ea40b39191003600c40078293249e464400d927520fe3ea486e91ed15fe047c9d180a68063004c0a486c70361003e00e82bf001e0654019803101ba140407184a1208e421c82b816301f6199c21682930cce4b94020802f197a4d3c1d692f2806300cc0078195052600c48a682168063032c03980308067003c0ca829323f2003c0ca800b0cce0074019800300b2043c0b1815f02ee05e4972904f08fe0184017833f072e16d41114033832a059c032805b021e06148da400f803a000405f907f0016004c00e85ed00661aec00780b90d8e195c2778940817f1ad483f81b0817703b407440b980a209fa057c5f101ed02b61f680ba815719140f140a388ce046a047c051146d00de0288b6c804f028c5f9401d815a00dc013801d09de05ec0cf4041a5ca420c0b783c502be0102041c2df043901261ae8102806f00dc0418049006e023c055845d0cd614d4013801d00a20d8c3938abc8157) (ReplayFast.packedGroup 6 0x2d427788430fae1cdc3e88fc900a201243ef87d90f261d0c27f840706c20b645f7835f00862cc402f805b00c1017e2e384ef0b3a16844dc8013009e287409d805e80c313bc000800d10861f441b080390b8e0d7c3ef80b509fe101c021806124ba3eb421d83f309921edc31c846d13b50186000800d10861f5c39b865709fe044480c81e9119e027c465405b84de09ac032404986ca0122021c7d10fbe1f642e384ef0d2a131c07388db1a1a32dc04380a50de21c447cc850d097a3e5410e8481032a0394098806d18d2116c2654033801e00da00ec221007a007401c8033253a105c0ee4033844212dc030869d003a14540198f91024204dc71740338a2a00e49b888390f4613e405d8020803b08840fa803d07ea012c04484b700c2057401988390f464e8407785bf198202343d285f102720c64100801d0a9500ce1108089096e01840ae804b274200cc02d806e8067057402193a100de00cc0e04089844207d401e804b253a077444287a5029a4d1c0824061807a077405980d88097002402e821e8013012c00481bc8097012c155835d0479012e004804b04ba0d74152404b807a0fdc2e4804b011208c489b84ed0c061dfc333822f0496018415b4089807a012c1ae80fe809700f42e4947b226d002600482f900964ed4337869b0a163e447a2867f0002117440d8837020e15dc08e81f0804f0fd41fb8c9a8013522401e800906ba009a025c04b05621a5c0139489007a1724a00811f045e08c415b83f5049e049a025c329007a012ca44850b276a02240008329049a071414e8ca103b10226a448571049a0dc414e404b86ce00e201ec03d011207bc045800f0096068a047c367004d022e01e808901f207ba025c35d035900f602581a3007a41fc01c403d807a02241b38a6e80f30d5c03c404b807a02241ae8a6e807b03e400781a3007a0d8401c403d801e068c24586ad0096023c10a87db0db61f447e487df0fae1cdc3ec87930e86065400781a3000217ac2e3805101162fbc1af82d913ae00f400983f92372051c114408f801e068c32b80010117269c04d8c188097171c0288599009618cc32b8001256e288a025c2150fb21e4c3a1948912e2180c2cc85eb001e068c2e3804b288a164c15e856b23ba02dc21f83b7077628cc580402f805e3ea2044c08b0122023c1aa80891f520094067409786de00e2048d07f0115023e044808b0d6a00de0738036811b13e433480e3041a0b72045c363034501e612b80a300b20a240fc918502ae0dec03c8219025101e60ad80f701c60cbc03c408986d206b2040c0390a2622fa03ec69b0c0614b2005c6bb001501e634580c5062901de016831280df075433e81b680d3062c140818c804f00e4013800f00d201bc03b836114b227f456c8a5480ef009c037806900a2199c01c8295000e01dc06a82dd0ad615f437383111402280c0468a0880ef023c00780770fb21e4c2e386670162182203bc5eb06c22952037c001004d01ae2ff806080d3009c01c800f06c20ac2013c027022a0064287406589fe02d41ad842f071901862f587430f2645fa02fc0db2371013e2e384ef06465452014c66d0109009e333812f014e0454014804f09ba1424051816102ca1394078869b09f2017c28290ad0072037443e8a6702e60624341875d2a760204013405f84e608d40c9404f89f2117c053905d274216ac200831d036a11f2014c1150a12029c22f84f901ba21f437a92a508fa013c0bb8028809f41749d085ab08024ab458481b4807700e401d81b100c2017c073804f01ae02bc05f80df194a032c04b94ae809f037c7e8939928d6013c049406181be017c9cc91071fa2039c061863f0236032a02fc1450071013e0668344805f06fc012c35501ba096c030802503ca05f4048802500c2059c06e8681097a14441c5402584b6055c57f869f01ae013c012802f208e29344d1402f86f64d92012c04f04b6055c021805920c601840b3816301ba00e402f867500ca0ba4017802480cb018406e869f0ca60044048406184b6055c05190eb1fa24e6402fc0d702d5013605180cb01a207da01bc355019d00a60f98157273100960ca85150043226c427400d816a13fc032800d004200941cf842b2526039c10b8684804b00840348347003600dc012856b0b5209341b181c8804b003401282c5058e010c010806501ce1a12012c00d00ca0094014800303561a1a012c021001a0af40348347003600dc27f856b04da3eb41f988db004900a6006806503561a2a010c069001a0af40328347003600dc27f8b31004203d423f839f02223eb40d583f30d1615ac012c5c50a4616a4305824d053a01f43d8402180d200341358b310d3609d4032801b013202d416385af0c0614b41ff907b00421a2c14984ff08fe0e3482783af0822079c03382a70316075c0ca804c80430ffc27f86e508560ebc08791af01120e32006c05f00ca01a41a380370b8a026405a85e3001a095c1088601051607fc91c81e90c6e00b401280291442158c03b856b00420e7c46b853f0ea61ed4030869b2a0a0722030c9a3078d008627f80b508de02f2006c05f00ca01a41a38037013213fc05a85e300c218dc00680a1086211bc973856907360784249916a801b07a41cf88d7053a0afc006800300d601bc2b59439004216c44d1934680df171429f92a92879)) (q (ReplayFast.packedGroup 6 0x772010c0130391006e0098ade8023004c524400b800a04ca004c013000a001c00080f3097a131400884c3004219a407b80e30012006c005832d01c201d2010c001098613140108003002a00a40c08149000202a4a6a8158800b001c0c28001002a07440e9815902f200141018341030604f40144005800200540e881d302b200ac003802f0d1a0c840008183030a00c40cf8067000900be0298006802b00547c8402189f2001a00ac015097a0054000802f044e0082017c02f06fa00040798628805f0054003800101e613ec018809500420f2c00980808043078c87340158026005401c800709fe0f4c0108303007500561e580152592009634692931f7100569528024800f005401c800101e6001c7c8846b07da0254017915f0c5d00be0178007802a001c7c8900d076500be25e846a800f46bc00a8039000203cc22b810b241e1bd400340158002005423581d103a6497c0d24015802a5064000807f098a02b40018f9100ae05040144015a4c6000c00a8f988057362401f81ea802b004c01e80b306c60052014c0130835009e18e816c804b23cc01c401b865e056434340198056025a00ac4f309da08f2009c00101f1003e2e785cb007a026406a400da68e077c018842a801701ec17a87ef0299002600080e301ee057c11c8686800f4f7c23c40038006000408a8019040d000e83f825b00020d540ab803923c6191428980031f5200948a08c4b204e069c01040038002096c1aa815715fe42949cc802f0072096c000835502ae01340104001800600e41b78001000600e404780070006024a003c00f006e003c001803901ce072c00d8355007a088c08c81b30ff60884877844b25ea05440a18eb88007002c001800d001e0024003828507e6010a006c00b0006003411280132a4e0a12009c00b00060d8c0fa40038026002c00a802704a2087c00a800306da00d2001c027002a000c00595270a060264834819905fe1f9c2e29516804f0054005800d006a009ca93804a804f004c9da80c7002a00f41fa80030016009c28684f900aa140c95d825c802b0ccc005801506c6012a00ac0130006002c45284ff0132178c01380e70a1a1f2400a8f8103360eec0cb4015802a0d8c0194027897a00a200ac5c505220fe42b682590365004e005800f00121ab400383f307f208f41af807d0545000e00983f300160494013803d000600540fa800f050a010e03e835f0449005600583f3024a009c01e836304a20a12001c01307e604941fc8003008606ca001c00b00260fcc09283f9004e00f427f800f0cda08f41af82a3002a0274001907a8087002c1f98125004e00f41b18251047900ce3d2822104360ae2014c45d29f6002c009802723fe00f2001c601000619a4230808504260e32009c013000e002ca93805d03f5004e005800720fe0c3a003c033002a002c0078009000e004c04c835d056e0a94117821b01a9001e301800b001e002427f8015000e118434d80290426084427f80630182118c08440338cce003400a86ad001e0bdc00580090002089414e82a3006a0a3411884550132068429185c50cb2086c041806b053d005628591c50016003c00484ff0a16000c41b846122d60f7ca0083c8801b0034005836506da3302006c00b001e0032009c28504ba140c330848304c21f72006c36506be0ac2005c0010b8e0054005872300a20114aa487d11f56002c021907f06c6207a005c045002a002c021819503660144aa487d10fbe1f5c39b87d90f26171c34894450b264adc277804f00262e2416182c10c76116c01983dd071e011ca8d803d06120032022c015008a01442e38633256d011632b800b008606cc00083631426002c01b40158086002c00a81b300a20114aa487d11f56411453940458cae0004516402ba0fe0aca00ac0510b8e00ac27786ab0fb21e4c02280350bda0afca838014808b549c02885c709de1aac3e88fab005601148228a54808b002c0158ac0806b41fc0814015802a00f2015c00b00470d8c172400b800201442e38195001600f405a80230bd601243ec87d70fa21d0c3c987370fbe5114a4182bd058600ac27790a700260fe4266863b039a0e3c21e80db016e011401a855f060a2072024d24d001900ae01185eb0002003c598800b007a010c028800d0cae097c18880b90fae15ac15e87370cce1a2c032832703d21c941834023801e010c01184911571008e011800b007a003c03e83f3005601442e384ef0d561f443ef87b7091a2ada011c00f001600f402180228057002c01e800f00865224011c015022d002e598800b0cce47642e3805109e61aac3ec879329061d0c3b18407001e010c0ca805f00b612ac42685ff2079002e02885c709e61aac3ed86db0a3a142c3ec8407276a003c0218691032a002c011829700b60e1c0158f128017002c33380510b8e13cc35587db0db614740a3850b001e1f643c9948301fe1d0c3b18407276a1a6c0218195009205fc02f805b00560cec3d3806128c21242030c3871c9e36cc65a8e0e80bf3f143e1818680b7171c02884f30d561f643c99483022e0b844ed4049a76a1a6c0ca83871e5209ec13e802b0a7609c2021c6ad01ce22940ae804309f24e840e18f8c808713cc01e4033841e429a00ac00100a200cc00a8222806700cc000800d09de210c3ec87930b8e0e440198001001a) (ReplayFast.packedGroup 5 0xe80010012001c01c4001801e0004028800300222ae42f980050fc6410c52c4005800a00ac0054003801200e4a7d800280130dbc0004003801a001c004800300260004008c36f003200e4a9380108027002402b401180a20d8c3938a3080130024012400f86c60002004c00909f20052004c009001b025c0004009803a101c002815d08be13e443e847d120e002433e816905aa0954034400988be13e434e887d08fa19cc1054001801210d40008005001200ac58e84bd08ba003403c820923fe063a006c0030051002600e80090026010a004c01d001a002401b835d00890036000800d0b9e172c007835d007a044c00d4009801a0144424805b09f2007c01e84f30899001600280110006002400b8021104d005e000802301c6112a008c05b0006008c000800909de014400b84bd0cd60434079835700221aa43e887df004e010c8538453089609944c890e4804f0004079835f06ba011c09691ae804b007c01e400980020094002802321de112c97a813f03d9001e003952700110016000843509f2117c002801f009604942d585b30802009c016807101d2540a016c0010d1a130c0a54027886a0014025812502ba4a7401f800109f24a74341802680570004015805b01d200b4001801b06ba0352016c00d09de19f42b58c8b073e0152010c36f038e008400c402b8002038c00192030002038c2b5802b20d21f9c3cd855704020d8c0948003038e040c1bc82b08057000c4134021aa4e00e2006c00d00420004006804101da00ac04c814f0412063c58e402b801a27940068021809e000402c80a9013201cc2c581b90fc21122006c00d003b5564001400d801a117425e803b00664d3c8ff800100b202a425e866b014600740da802d122e04a200ec001097a11740a6872108f50036000801d005600bc34b802500a601240108659006a0b5c29180310cca1cd422a803d0c7a1efc27f80b5001a07a43cb814d02aa017200ec001086a00ec0198123003900ee0178371006900968c88006804700ec00240118caa195c008401588be241c0ed847d255a0d5c03b8125035246bc025400b8db205ec86c805b2ac200f48388363159d002600c804e800f0bbc026802e800b001c27f800b002a508c00280091f22063c012400b8052000402c800a8027004c011401f8026007a00ec01300390176009813480b7004c0d94057802604aa02ac0130209014e0098152809f004c192404d80260172025c0130a29012600982b8808f004c4e1404580262b32021c013158100ee009850c806f004c543403580263302019c0130a9500c60098220805f004c10f402b8026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30087 : (runProg 6 (evenMask 217) (s30087,get4 s30087 0) p30087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h31 h32 h40 h47 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112 h124
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30087 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4086,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R Z5316 u91 91) u103 103),Z917,Z917⟩,⟨(R u117 Z1914 117),Z6318,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),(R Z7209 u40 40),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z175,(R Z4354 u91 91),Z175,Z175⟩,⟨(R u86 Z1119 86),(R Z5475 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R u124 Z3097 124),Z7423,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4646,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1304,Z5682,Z1304,Z1304⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6863 u40 40),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3412,(R (R Z7620 u40 40) u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z692 78),(R Z5008 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z6026 u64 64),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2698,(R Z7041 u74 74),Z2698,Z2698⟩,⟨Z3739,(R (R Z7831 u47 47) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4194 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z5354,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,(R Z6379 u40 40),Z1965,Z1965⟩,⟨Z2904,(R Z7251 u40 40),Z2904,Z2904⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4400,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u31 Z1143 31),(R Z5504 u91 91),(R u31 Z1143 31),(R u31 Z1143 31)⟩,⟨Z2228,(R (R Z6661 u40 40) u47 47),Z2228,Z2228⟩,⟨Z3158,(R Z7447 u40 40),Z3158,Z3158⟩⟩,⟨⟨Z541,Z4720,Z541,Z541⟩,⟨(R u31 Z1347 31),(R Z5745 u103 103),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),(R Z6911 u40 40),(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3488,(R Z7667 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u31 Z713 31),Z5056,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨(R Z1734 u42 42),(R Z6097 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2735 53),(R Z7080 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4248,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z5395,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2003 u47 47),(R Z6448 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2936 121),Z7295,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z315,Z4500,Z315,Z315⟩,⟨(R u32 Z1200 32),(R Z5541 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u124 Z2278 124),(R Z6710 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3260 u95 95),(R Z7485 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u68 Z581 68),Z4944,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u95 95),Z5830,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2585,(R Z6945 u64 64),Z2585,Z2585⟩,⟨Z3586,(R Z7712 u40 40),Z3586,Z3586⟩⟩,⟨⟨(R Z755 u95 95),(R Z5220 u91 91),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1794,(R Z6149 u74 74),Z1794,Z1794⟩,⟨(R u117 Z2752 117),(R Z7129 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4300,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z5429 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6526,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),(R (R Z7396 u47 47) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4592,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1250 57),Z5577,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2342,Z6785,Z2342,Z2342⟩,⟨Z3351,(R Z7546 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z632 78),(R Z4968 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 (R u31 Z1556 31) 32),(R Z5958 u74 74),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨Z2660,(R Z7000 u64 64),Z2660,Z2660⟩,⟨Z3672,(R Z7763 u47 47),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z845 65),(R Z5264 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z6230 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7176,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4098,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5322 u91 91),Z940,Z940⟩,⟨Z1942,Z6342,Z1942,Z1942⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7226 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4366 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u86 Z1124 86),(R Z5482 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2204,Z6602,Z2204,Z2204⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7429,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4686,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1311,Z5694,Z1311,Z1311⟩,⟨Z2443,(R Z6872 u40 40),Z2443,Z2443⟩,⟨Z3418,Z7633,Z3418,Z3418⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5025,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u32 Z1617 32),Z6042,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2703 124),(R Z7060 u74 74),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3760,(R (R Z7837 u40 40) u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5361,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z6402,Z1971,Z1971⟩,⟨Z2908,(R Z7277 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z256 78),Z4408,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1162,Z5523,Z1162,Z1162⟩,⟨Z2235,(R Z6668 u40 40),Z2235,Z2235⟩,⟨(R Z3181 u64 64),(R Z7462 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z546,(R Z4922 u91 91),Z546,Z546⟩,⟨(R u32 Z1395 32),Z5791,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6920,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R Z7674 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u31 Z722 31),(R Z5197 u103 103),(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R u106 Z1743 106),(R Z6102 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2739 117),(R (R Z7089 u40 40) u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4258,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,Z5407,Z1018,Z1018⟩,⟨(R (R Z2078 u103 103) u112 112),Z6462,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),Z7305,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4512,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u86 Z1212 86),Z5555,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2316 u47 47),(R Z6733 u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3295 124),(R Z7495 u40 40),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z595 u74 74),Z4951,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u32 Z1501 32),Z5837,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2608 u122 122),(R Z6968 u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3620,(R (R Z7722 u40 40) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u48 Z765 48),Z5226,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1814 u103 103),(R (R Z6168 u64 64) u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2756 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4312,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1103 86),(R Z5448 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u121 Z2125 121),Z6538,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7403,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4616,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z5583,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z6792 u64 64),Z2347,Z2347⟩,⟨Z3357,(R (R Z7556 u40 40) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z637,Z4975,Z637,Z637⟩,⟨(R u32 (R u31 Z1560 31) 32),Z5974,(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨Z2665,(R Z7021 u64 64),Z2665,Z2665⟩,⟨Z3683,(R Z7797 u40 40),Z3683,Z3683⟩⟩,⟨⟨Z864,Z5281,Z864,Z864⟩,⟨(R u68 Z1859 68),Z6266,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z7187 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4113,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,Z5331,Z950,Z950⟩,⟨Z1951,Z6354,Z1951,Z1951⟩,⟨(R (R Z2885 u40 40) u64 64),Z7233,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4376,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1128 86),(R Z5487 u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2215 u47 47),(R Z6626 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,Z4696,Z493,Z493⟩,⟨Z1316,Z5700,Z1316,Z1316⟩,⟨(R Z2450 u112 112),(R Z6883 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3425,(R Z7642 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z5035,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6058,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u124 Z2710 124),(R Z7068 u74 74),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3776,(R (R (R Z7841 u40 40) u47 47) u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4219,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z5371 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6412,Z1975,Z1975⟩,⟨(R u57 Z2914 57),(R Z7281 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4420,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R Z1176 u95 95),Z5528,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2239,(R (R Z6672 u40 40) u64 64),Z2239,Z2239⟩,⟨(R Z3206 u122 122),(R Z7473 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z555 4),Z4932,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5806,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,(R Z7682 u47 47),Z3503,Z3503⟩⟩,⟨⟨Z736,Z5204,Z736,Z736⟩,⟨(R u106 Z1752 106),(R Z6122 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2743 117),(R Z7110 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4272 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1039 53),Z5417,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2082 u112 112),(R Z6482 u47 47),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2944 121),(R Z7342 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4524 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1224 86),Z5561,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2321 u47 47),(R Z6746 u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3319,Z7510,Z3319,Z3319⟩⟩,⟨⟨Z619,(R Z4957 u91 91),Z619,Z619⟩,⟨(R u86 Z1531 86),Z5858,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2613,(R Z6979 u47 47),Z2613,Z2613⟩,⟨Z3637,(R Z7753 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u78 Z785 78),Z5231,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1818,Z6186,Z1818,Z1818⟩,⟨(R u117 Z2780 117),(R (R Z7157 u64 64) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4328 u91 91) u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1108 86),(R (R Z5455 u91 91) u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2164 106),(R Z6545 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3039 121),(R Z7410 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z384,Z4620,Z384,Z384⟩,⟨Z1290,(R Z5662 u103 103),Z1290,Z1290⟩,⟨Z2356,(R Z6828 u64 64),Z2356,Z2356⟩,⟨Z3375,(R Z7577 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z641,Z4993,Z641,Z641⟩,⟨(R u31 Z1564 31),Z5989,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2678,(R Z7025 u40 40),Z2678,Z2678⟩,⟨Z3721,(R Z7818 u40 40),Z3721,Z3721⟩⟩,⟨⟨(R Z889 u22 22),Z5301,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u68 Z1864 68),(R Z6290 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),Z7191,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),Z5336,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1961,Z6370,Z1961,Z1961⟩,⟨Z2896,Z7240,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z218 65),Z4388,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u31 Z1134 31),(R Z5498 u91 91),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2222,Z6646,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7438 u40 40),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,Z4707,Z517,Z517⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5721 u103 103),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),Z6901,(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3441,Z7660,Z3441,Z3441⟩⟩,⟨⟨Z707,Z5047,Z707,Z707⟩,⟨(R u65 Z1692 65),(R Z6078 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),(R Z7074 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3787,(R (R Z7850 u47 47) u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4234,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z5388,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6426 u40 40),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u57 Z2926 57),(R Z7287 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z301,Z4482,Z301,Z301⟩,⟨(R Z1180 u95 95),(R Z5534 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u48 Z2247 48),(R Z6698 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3243,(R (R Z7478 u40 40) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z563 4),(R Z4937 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u31 Z1461 31),Z5813,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2576,Z6939,Z2576,Z2576⟩,⟨Z3570,(R Z7691 u40 40),Z3570,Z3570⟩⟩,⟨⟨Z746,(R (R Z5211 u91 91) u103 103),Z746,Z746⟩,⟨Z1770,(R Z6137 u74 74),Z1770,Z1770⟩,⟨(R u117 Z2748 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4291,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5423 u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u57 Z2100 57),Z6493,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R Z7383 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4540 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5572,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R Z6758 u40 40),Z2332,Z2332⟩,⟨Z3331,(R Z7525 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z627 78),(R Z4962 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u86 Z1544 86),Z5868,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2639,Z6990,Z2639,Z2639⟩,⟨Z3647,(R Z7757 u40 40),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),Z5256,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z6206,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R (R Z7161 u40 40) u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4340 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1115 86),(R (R Z5460 u91 91) u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6557 u47 47),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u124 Z3087 124),(R Z7417 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4634,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5676,Z1296,Z1296⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6838 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3382,(R Z7591 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z682 78),Z5001,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u31 Z1571 31),(R Z6006 u40 40),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R Z2692 u60 60),(R Z7033 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3733,(R (R Z7822 u40 40) u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u86 Z901 86),Z5308,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u53 Z1885 53),Z6302,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2833 117),Z7197,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z5318 u91 91),Z922,Z922⟩,⟨(R u117 Z1917 117),Z6322,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),Z7217,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4356 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1121 86),(R Z5477 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2191,(R Z6565 u64 64),Z2191,Z2191⟩,⟨(R u124 Z3098 124),Z7424,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4648,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,Z5683,Z1305,Z1305⟩,⟨(R u78 Z2394 78),(R Z6869 u40 40),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3413,(R Z7621 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z693 78),(R Z5010 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z6028 u64 64),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2699,(R Z7042 u74 74),Z2699,Z2699⟩,⟨Z3756,(R (R Z7834 u40 40) u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4196 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z5355,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z6394,Z1966,Z1966⟩,⟨Z2905,(R Z7256 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z250 u14 14),Z4402,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u31 Z1146 31),(R Z5505 u91 91),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2230,(R (R Z6662 u40 40) u47 47),Z2230,Z2230⟩,⟨Z3175,(R Z7450 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R Z543 u91 91),Z4730,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,(R Z5749 u103 103),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6914 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,Z7671,Z3489,Z3489⟩⟩,⟨⟨Z716,(R Z5193 u91 91),Z716,Z716⟩,⟨Z1735,(R Z6098 u64 64),Z1735,Z1735⟩,⟨(R u53 Z2736 53),(R (R Z7081 u64 64) u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4250,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z5403,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2068,Z6450,Z2068,Z2068⟩,⟨(R u121 Z2937 121),Z7300,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z321,Z4506,Z321,Z321⟩,⟨(R u32 Z1202 32),Z5551,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6712 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R Z3263 u95 95),(R Z7486 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u68 Z589 68),Z4946,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,Z5831,Z1498,Z1498⟩,⟨Z2598,(R Z6953 u40 40),Z2598,Z2598⟩,⟨Z3589,(R Z7715 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R Z756 u95 95),(R Z5221 u91 91),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1799,(R (R Z6158 u47 47) u74 74),Z1799,Z1799⟩,⟨Z2753,(R (R Z7131 u40 40) u74 74),Z2753,Z2753⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4306,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z5430 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3014 57),(R Z7397 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4606,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),Z5579,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2344,Z6786,Z2344,Z2344⟩,⟨Z3352,(R Z7552 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z633 78),Z4970,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u31 Z1557 31) 32),Z5962,(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2661,(R Z7010 u40 40),Z2661,Z2661⟩,⟨Z3675,(R Z7765 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R Z5266 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z6232 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7181,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,(R Z5323 u91 91),Z941,Z941⟩,⟨(R Z1945 u40 40),(R Z6346 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2881 u64 64),Z7227,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4368 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1125 86),(R Z5483 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2209,(R Z6606 u40 40),Z2209,Z2209⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7430,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R Z464 u42 42),Z4688,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1313,Z5696,Z1313,Z1313⟩,⟨Z2446,(R (R Z6873 u40 40) u64 64),Z2446,Z2446⟩,⟨Z3420,(R Z7637 u40 40),Z3420,Z3420⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z5027,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u32 Z1618 32),Z6046,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u124 Z2706 124),(R (R Z7062 u40 40) u74 74),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3761,(R Z7838 u40 40),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4210 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z5362,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,Z6406,Z1972,Z1972⟩,⟨Z2909,(R Z7278 u40 40),Z2909,Z2909⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4414,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1165,Z5524,Z1165,Z1165⟩,⟨Z2236,(R (R Z6669 u40 40) u64 64),Z2236,Z2236⟩,⟨(R Z3182 u64 64),Z7466,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4923,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),Z5794,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6925,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7676 u40 40),Z3498,Z3498⟩⟩,⟨⟨Z732,Z5200,Z732,Z732⟩,⟨Z1744,(R Z6110 u74 74),Z1744,Z1744⟩,⟨(R u117 Z2740 117),(R (R Z7092 u47 47) u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4260,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R Z2079 u103 103),(R Z6469 u40 40),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2941 121),(R Z7306 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4518 u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1215,Z5557,Z1215,Z1215⟩,⟨(R Z2318 u47 47),(R Z6736 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3301 124),(R Z7500 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z599,(R Z4952 u91 91),Z599,Z599⟩,⟨(R u32 Z1504 32),Z5853,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2609,(R Z6970 u64 64),Z2609,Z2609⟩,⟨Z3632,(R (R Z7731 u47 47) u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z5227,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1815,Z6174,Z1815,Z1815⟩,⟨(R u53 Z2758 53),(R (R Z7146 u40 40) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4316 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1104 86),(R Z5450 u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u121 Z2126 121),Z6541,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7404,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4617,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),Z5586,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,(R Z6800 u40 40),Z2348,Z2348⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩,⟨⟨Z638,Z4977,Z638,Z638⟩,⟨(R u32 (R u31 Z1561 31) 32),Z5978,(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨Z2666,(R Z7022 u40 40),Z2666,Z2666⟩,⟨Z3684,(R Z7803 u40 40),Z3684,Z3684⟩⟩,⟨⟨(R Z885 u22 22),Z5283,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1860 68),(R Z6270 u40 40),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z7188,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4114,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,Z5332,Z956,Z956⟩,⟨Z1952,Z6358,Z1952,Z1952⟩,⟨Z2890,Z7236,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z212 65),(R Z4378 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,(R Z5494 u91 91),Z1129,Z1129⟩,⟨Z2217,(R Z6628 u64 64),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7434,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z512,Z4702,Z512,Z512⟩,⟨Z1325,Z5703,Z1325,Z1325⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6886 u74 74),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3427,(R Z7646 u40 40),Z3427,Z3427⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z5042,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨Z1659,Z6061,Z1659,Z1659⟩,⟨Z2715,(R Z7069 u74 74),Z2715,Z2715⟩,⟨Z3778,(R (R Z7842 u40 40) u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4220,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z5382,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z6418,Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R (R Z7282 u40 40) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4470 u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1177 u95 95),Z5530,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2240,Z6682,Z2240,Z2240⟩,⟨(R Z3209 u122 122),(R Z7474 u40 40),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z557 4),Z4933,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,Z5809,Z1447,Z1447⟩,⟨Z2560,Z6933,Z2560,Z2560⟩,⟨Z3505,(R Z7684 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z738,Z5206,Z738,Z738⟩,⟨(R u106 Z1755 106),(R Z6126 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2744 117),(R (R Z7112 u40 40) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4278,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1041 53),(R Z5419 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2083,Z6486,Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7347 u40 40),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4532 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1233 u96 96),Z5562,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2322,(R (R Z6747 u64 64) u74 74),Z2322,Z2322⟩,⟨Z3321,(R Z7511 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z620 u14 14),(R Z4958 u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u78 Z1532 78),Z5859,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2623,(R Z6981 u64 64),Z2623,Z2623⟩,⟨Z3641,(R Z7754 u40 40),Z3641,Z3641⟩⟩,⟨⟨(R u78 Z786 78),Z5233,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1822 4),Z6190,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2781 117),(R (R Z7158 u40 40) u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4334 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1110 86),(R (R Z5456 u91 91) u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2167 106),(R Z6546 u40 40),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 Z3084 124),Z7412,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z387,Z4626,Z387,Z387⟩,⟨Z1291,Z5672,Z1291,Z1291⟩,⟨(R u48 Z2362 48),Z6831,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3376,Z7578,Z3376,Z3376⟩⟩,⟨⟨Z651,Z4994,Z651,Z651⟩,⟨(R u31 Z1566 31),Z5990,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2689,(R (R Z7026 u40 40) u64 64),Z2689,Z2689⟩,⟨Z3726,(R Z7819 u40 40),Z3726,Z3726⟩⟩,⟨⟨(R Z890 u22 22),Z5302,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1871,(R Z6292 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z7194,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),Z5338,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1962,Z6374,Z1962,Z1962⟩,⟨Z2901,(R Z7242 u40 40),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z219 65),Z4390,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R Z5499 u91 91),Z1135,Z1135⟩,⟨Z2223,(R Z6650 u64 64),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7441 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z526,Z4708,Z526,Z526⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5728 u103 103),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6902,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3443,(R Z7661 u40 40),Z3443,Z3443⟩⟩,⟨⟨(R u31 Z708 31),Z5049,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨(R u65 Z1698 65),Z6086,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),(R Z7075 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4236,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z5389,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2000 u40 40),(R Z6438 u47 47),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2928 57),(R Z7289 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z302,Z4484,Z302,Z302⟩,⟨(R Z1181 u95 95),(R Z5537 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6700 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3245,Z7481,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z564 4),Z4938,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,Z5816,Z1472,Z1472⟩,⟨Z2581,(R Z6940 u40 40),Z2581,Z2581⟩,⟨Z3581,(R Z7694 u47 47),Z3581,Z3581⟩⟩,⟨⟨Z749,(R Z5214 u91 91),Z749,Z749⟩,⟨Z1782,(R Z6138 u74 74),Z1782,Z1782⟩,⟨(R u117 Z2749 117),(R Z7118 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4292,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5425 u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u57 Z2102 57),Z6494,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),(R (R Z7385 u40 40) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4546 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),Z5573,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2334,(R Z6773 u40 40),Z2334,Z2334⟩,⟨Z3337,(R Z7528 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z628 78),(R Z4964 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5871,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2646,(R Z6991 u64 64),Z2646,Z2646⟩,⟨Z3649,(R (R Z7758 u40 40) u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),(R Z5259 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1834 4),(R Z6210 u40 40),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),(R (R (R Z7162 u40 40) u64 64) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4346 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1116 86),(R (R Z5462 u91 91) u103 103),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6558 u47 47),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u124 Z3088 124),(R Z7420 u47 47),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4636,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,Z5678,Z1299,Z1299⟩,⟨(R u78 Z2383 78),(R Z6842 u40 40),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3384,(R Z7596 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z686 78),(R Z5003 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u31 Z1572 31),Z6010,(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨Z2693,(R (R Z7035 u47 47) u64 64),Z2693,Z2693⟩,⟨Z3735,(R Z7826 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R u86 Z903 86),Z5312,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1903 117),Z6306,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2834 117),(R Z7199 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4090,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,(R Z5319 u91 91),Z935,Z935⟩,⟨(R Z1919 u103 103),(R Z6326 u40 40),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2857 u103 103),(R Z7221 u40 40),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4362 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1122 86),(R Z5479 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2193,(R Z6566 u64 64),Z2193,Z2193⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7426,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R Z436 u74 74),Z4674,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1309,Z5685,Z1309,Z1309⟩,⟨Z2439,(R Z6870 u40 40),Z2439,Z2439⟩,⟨Z3415,(R (R Z7622 u40 40) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z694 78),(R Z5011 u103 103),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z6030 u74 74),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R u124 Z2700 124),(R (R Z7047 u40 40) u74 74),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3758,(R Z7835 u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z5357,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,(R Z6398 u64 64),Z1968,Z1968⟩,⟨Z2906,(R Z7266 u40 40),Z2906,Z2906⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4404,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1158,(R Z5508 u91 91),Z1158,Z1158⟩,⟨Z2233,(R (R Z6664 u40 40) u47 47),Z2233,Z2233⟩,⟨(R Z3179 u64 64),(R Z7452 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4732,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u31 Z1358 31),(R Z5752 u103 103),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z7672 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u31 Z717 31),Z5194,(R u31 Z717 31),(R u31 Z717 31)⟩,⟨(R Z1736 u42 42),(R Z6099 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2737 117),(R Z7085 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4252,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z5404,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2072,Z6453,Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R Z7301 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z328,Z4508,Z328,Z328⟩,⟨(R u86 Z1209 86),Z5553,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6725 u40 40),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u124 Z3291 124),(R (R Z7487 u47 47) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4948,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u95 95),Z5833,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2602,(R Z6958 u64 64),Z2602,Z2602⟩,⟨Z3613,(R (R Z7720 u40 40) u47 47),Z3613,Z3613⟩⟩,⟨⟨(R Z757 u95 95),Z5223,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1805,(R Z6162 u74 74),Z1805,Z1805⟩,⟨(R u53 Z2754 53),(R (R Z7134 u47 47) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4308,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z5443 u91 91) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),(R Z6532 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3015 57),Z7398,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4608,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5580,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2345,(R Z6787 u40 40),Z2345,Z2345⟩,⟨Z3353,(R (R Z7554 u40 40) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z634 78),Z4971,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u31 Z1558 31) 32),Z5966,(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨Z2662,(R Z7015 u64 64),Z2662,Z2662⟩,⟨Z3680,(R (R Z7767 u47 47) u64 64),Z3680,Z3680⟩⟩,⟨⟨(R u65 Z854 65),(R Z5267 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z6253,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,(R Z7182 u40 40),Z2806,Z2806⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4104,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,Z5328,Z942,Z942⟩,⟨(R Z1947 u40 40),(R Z6348 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7230,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z187 1),Z4373,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u86 Z1126 86),(R Z5484 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2210 u47 47),Z6610,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7431 u47 47),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4690,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1314,Z5697,Z1314,Z1314⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6880 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3422,(R Z7640 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z5032,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u32 Z1620 32),Z6050,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u124 Z2707 124),(R Z7066 u74 74),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3762,(R (R Z7839 u40 40) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4212 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z5365 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6409,Z1973,Z1973⟩,⟨Z2910,(R Z7279 u40 40),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z263 78),Z4416,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨Z2237,(R (R Z6670 u40 40) u64 64),Z2237,Z2237⟩,⟨Z3183,(R Z7468 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z551 4),(R Z4926 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1435 124),Z5795,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6926 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,(R (R Z7677 u40 40) u64 64),Z3500,Z3500⟩⟩,⟨⟨Z733,Z5202,Z733,Z733⟩,⟨(R u106 Z1746 106),(R Z6114 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2741 117),(R (R Z7101 u40 40) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4268,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),Z5411,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6470 u40 40),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2942 121),(R Z7314 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4520 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1218,Z5558,Z1218,Z1218⟩,⟨(R Z2319 u47 47),(R Z6740 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7501,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z615,(R Z4954 u91 91),Z615,Z615⟩,⟨Z1507,Z5855,Z1507,Z1507⟩,⟨(R Z2610 u122 122),Z6971,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3633,(R Z7742 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5229,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R Z1816 u103 103),Z6178,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2759 53),(R (R Z7152 u40 40) u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4322 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1105 86),(R Z5452 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2128 121),Z6542,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),(R Z7405 u40 40),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4618,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R Z5659 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u48 Z2350 48),Z6818,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R Z7572 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z639,Z4978,Z639,Z639⟩,⟨(R u32 (R u31 Z1562 31) 32),Z5982,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2667,(R Z7023 u40 40),Z2667,Z2667⟩,⟨Z3686,(R Z7806 u40 40),Z3686,Z3686⟩⟩,⟨⟨(R Z887 u22 22),Z5288,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1862 68),(R Z6282 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),Z7189,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),Z5334,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,Z6361,Z1954,Z1954⟩,⟨Z2893,(R Z7237 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z213 65),(R Z4380 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1130,(R Z5495 u91 91),Z1130,Z1130⟩,⟨Z2219,(R Z6630 u40 40),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7436,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z514,Z4704,Z514,Z514⟩,⟨(R Z1336 u122 122),Z5704,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2452 u103 103) u112 112),(R (R Z6895 u40 40) u74 74),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3428,(R Z7649 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z705,Z5043,Z705,Z705⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z7070 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3780,(R Z7845 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4224,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z5384,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,Z6422,Z1990,Z1990⟩,⟨(R u57 Z2920 57),Z7285,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4472 u103 103),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1178,Z5531,Z1178,Z1178⟩,⟨Z2241,(R Z6688 u64 64),Z2241,Z2241⟩,⟨Z3211,(R (R Z7476 u40 40) u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),Z4935,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u31 Z1449 31),Z5810,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2572,Z6934,Z2572,Z2572⟩,⟨Z3521,(R (R Z7686 u47 47) u64 64),Z3521,Z3521⟩⟩,⟨⟨Z740,(R Z5208 u91 91),Z740,Z740⟩,⟨Z1761,(R Z6129 u74 74),Z1761,Z1761⟩,⟨(R u117 Z2745 117),(R Z7114 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4282,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1044 u22 22),(R (R Z5420 u91 91) u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 Z2095 57),(R Z6490 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R Z7356 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4536 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,Z5564,Z1235,Z1235⟩,⟨Z2323,Z6749,Z2323,Z2323⟩,⟨Z3323,(R Z7516 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R Z621 u14 14),(R Z4960 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5862,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2634,Z6984,Z2634,Z2634⟩,⟨Z3642,(R Z7755 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5234,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1827 4),Z6193,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2782 117),(R (R Z7159 u40 40) u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4336 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1113 86),(R (R Z5458 u91 91) u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u106 Z2173 106),Z6549,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u124 Z3085 124),Z7415,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4628,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1293,Z5674,Z1293,Z1293⟩,⟨(R u106 Z2379 106),(R Z6833 u40 40),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3378,(R Z7582 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z680 78),Z4998,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u31 Z1568 31),Z5998,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R Z2690 u60 60),(R Z7030 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3729,(R (R Z7820 u40 40) u47 47),Z3729,Z3729⟩⟩,⟨⟨(R u86 Z895 86),Z5303,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1874 53),Z6294,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),Z7195,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4189,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),Z5339,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1963,(R Z6377 u40 40),Z1963,Z1963⟩,⟨Z2902,Z7246,Z2902,Z2902⟩⟩,⟨⟨Z225,Z4392,Z225,Z225⟩,⟨(R u31 Z1137 31),(R Z5501 u91 91),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2224,(R Z6652 u64 64),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7442,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z532,Z4714,Z532,Z532⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5730 u103 103),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),Z6905,(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3445,Z7665,Z3445,Z3445⟩⟩,⟨⟨Z710,Z5052,Z710,Z710⟩,⟨(R u65 Z1700 65),(R Z6090 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R (R Z7076 u40 40) u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4238,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z5391,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6442,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2929 57),(R (R Z7291 u47 47) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z303,Z4496,Z303,Z303⟩,⟨Z1182,(R Z5538 u103 103),Z1182,Z1182⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6702 u47 47),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3258,(R Z7482 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z577 68),Z4940,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,Z5824,Z1479,Z1479⟩,⟨Z2582,(R Z6943 u47 47),Z2582,Z2582⟩,⟨Z3582,(R Z7696 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z752 u95 95),(R Z5216 u91 91),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1788,(R Z6142 u74 74),Z1788,Z1788⟩,⟨(R u117 Z2750 117),(R (R Z7122 u40 40) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4296,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5426 u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6502,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3011 57),(R Z7386 u40 40),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4548 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1245 57),Z5575,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z6781,Z2336,Z2336⟩,⟨Z3339,(R Z7530 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z629 78),(R Z4965 u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u31 Z1554 31) 32),Z5914,(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨Z2649,(R Z6995 u40 40),Z2649,Z2649⟩,⟨Z3651,(R Z7760 u47 47),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R Z5260 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z6222 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7172 u64 64) u74 74),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4350 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1117 86),(R (R Z5463 u91 91) u103 103),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6561,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u124 Z3095 124),Z7421,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,Z5679,Z1300,Z1300⟩,⟨(R u106 Z2391 106),(R Z6847 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3385,(R Z7606 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z687 78),(R Z5004 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z6018 u47 47),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨(R u124 Z2694 124),(R Z7036 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3737,(R Z7827 u47 47),Z3737,Z3737⟩⟩,⟨⟨(R u86 Z908 86),(R Z5313 u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1905 117),Z6309,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2836 117),Z7200,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4092,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z938,(R Z5321 u91 91),Z938,Z938⟩,⟨Z1924,(R Z6338 u47 47),Z1924,Z1924⟩,⟨Z2859,(R Z7224 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z181 1),(R Z4364 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1123 86),(R Z5480 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2198,(R Z6568 u64 64),Z2198,Z2198⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7428 u40 40),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4678,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1310,Z5686,Z1310,Z1310⟩,⟨Z2440,(R (R Z6871 u40 40) u47 47),Z2440,Z2440⟩,⟨Z3417,(R Z7626 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z698 78),Z5021,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z6034,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨(R u124 Z2701 124),(R Z7048 u74 74),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3759,(R (R Z7836 u40 40) u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z5359,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,(R Z6400 u64 64),Z1969,Z1969⟩,⟨Z2907,(R Z7272 u40 40),Z2907,Z2907⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4406,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1161,(R Z5521 u103 103),Z1161,Z1161⟩,⟨Z2234,(R Z6666 u40 40),Z2234,Z2234⟩,⟨(R Z3180 u64 64),Z7461,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4921,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1394,Z5790,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6917,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3493,(R Z7673 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R u31 Z719 31),Z5196,(R u31 Z719 31),(R u31 Z719 31)⟩,⟨(R u106 Z1740 106),(R Z6100 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2738 117),(R Z7087 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4256 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z5406,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6454,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2939 121),(R Z7304 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4510,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u86 Z1211 86),Z5554,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2295,(R Z6730 u64 64),Z2295,Z2295⟩,⟨Z3292,(R Z7488 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u68 Z592 68),Z4950,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,Z5834,Z1500,Z1500⟩,⟨(R Z2607 u122 122),(R Z6965 u40 40),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3619,(R Z7721 u40 40),Z3619,Z3619⟩⟩,⟨⟨Z758,(R Z5224 u103 103),Z758,Z758⟩,⟨(R Z1813 u103 103),(R (R Z6166 u64 64) u74 74),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2755 53),(R Z7135 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4310,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5445 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z6537,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7399,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4614,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z5582,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2346,Z6791,Z2346,Z2346⟩,⟨Z3355,(R Z7555 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z635 78),Z4974,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u31 Z1559 31) 32),Z5970,(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,⟨Z2663,(R Z7016 u40 40),Z2663,Z2663⟩,⟨Z3682,(R Z7768 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z859,Z5277,Z859,Z859⟩,⟨(R u68 Z1857 68),Z6262,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),(R Z7185 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4108,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5329 u103 103),Z943,Z943⟩,⟨(R Z1948 u40 40),Z6350,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7232 u40 40),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4375,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1127 86),(R Z5486 u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2212 u47 47),Z6622,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3105,Z7432,Z3105,Z3105⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4692,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1315,Z5698,Z1315,Z1315⟩,⟨(R (R Z2449 u103 103) u112 112),(R (R Z6882 u47 47) u64 64),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3424,Z7641,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z702 78),Z5034,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1623 32),Z6054,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2709 124),(R (R Z7067 u64 64) u74 74),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3763,(R (R Z7840 u40 40) u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4217,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z5367 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z6410,Z1974,Z1974⟩,⟨Z2911,(R (R Z7280 u40 40) u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u86 Z264 86),Z4418,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1174,Z5527,Z1174,Z1174⟩,⟨Z2238,(R (R Z6671 u40 40) u64 64),Z2238,Z2238⟩,⟨(R Z3205 u122 122),Z7472,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u4 Z554 4),Z4929,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1436 124),Z5805,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6929 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R Z7681 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z735,Z5203,Z735,Z735⟩,⟨(R u106 Z1749 106),(R Z6118 u74 74),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2742 117),(R Z7107 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4270 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),Z5413,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6478,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2943 121),(R Z7337 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,(R Z4522 u103 103),Z334,Z334⟩,⟨(R u86 Z1221 86),Z5560,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2320,(R (R Z6742 u40 40) u74 74),Z2320,Z2320⟩,⟨Z3317,(R Z7506 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R Z4955 u91 91) u103 103),Z618,Z618⟩,⟨(R u32 Z1513 32),Z5856,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2611 u122 122),(R Z6976 u40 40),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3635,(R Z7747 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z5230,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1817 u103 103),Z6182,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2761 53),(R Z7153 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4326 u91 91) u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1107 86),(R Z5453 u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2163 106),Z6544,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3037 121),Z7409,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4619,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R Z5661 u103 103),Z1288,Z1288⟩,⟨(R u48 Z2351 48),(R Z6823 u40 40),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩,⟨⟨Z640,(R Z4991 u103 103),Z640,Z640⟩,⟨(R u32 (R u31 Z1563 31) 32),Z5986,(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨Z2670,(R (R Z7024 u40 40) u47 47),Z2670,Z2670⟩,⟨Z3719,(R (R Z7807 u40 40) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z888,Z5290,Z888,Z888⟩,⟨(R u68 Z1863 68),Z6286,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z7190,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z5335,Z966,Z966⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨Z2895,Z7238,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z214 65),Z4386,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1132,(R Z5497 u91 91),Z1132,Z1132⟩,⟨Z2220,(R Z6642 u47 47),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7437,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z515,Z4705,Z515,Z515⟩,⟨(R (R Z1337 u74 74) u122 122),Z5707,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u48 Z2467 48),(R (R Z6900 u64 64) u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3430,(R Z7651 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z706,Z5046,Z706,Z706⟩,⟨(R u65 Z1689 65),(R Z6077 u40 40),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),(R Z7071 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3786,(R (R Z7847 u47 47) u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4230,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z5386,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6425 u40 40),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2921 57),(R Z7286 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,Z4478,Z281,Z281⟩,⟨(R Z1179 u95 95),(R Z5533 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2242,(R Z6697 u64 64),Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7477 u40 40),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4936,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u31 Z1450 31),Z5812,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2575,Z6935,Z2575,Z2575⟩,⟨Z3566,(R Z7687 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z744,(R Z5210 u91 91),Z744,Z744⟩,⟨Z1765,(R Z6130 u74 74),Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z7116 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4289,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5422 u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u57 Z2099 57),(R Z6492 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2953 57),(R Z7361 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4538 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),Z5565,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,⟨Z3327,Z7520,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z626 78),(R Z4961 u91 91),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5864,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2635,(R Z6986 u40 40),Z2635,Z2635⟩,⟨Z3644,(R (R Z7756 u40 40) u47 47),Z3644,Z3644⟩⟩,⟨⟨Z811,Z5250,Z811,Z811⟩,⟨(R u4 Z1828 4),Z6202,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z7160 u40 40) u47 47) u74 74),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4338 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1114 86),(R (R Z5459 u91 91) u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6553,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 Z3086 124),Z7416,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4632,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1294,Z5675,Z1294,Z1294⟩,⟨(R u106 Z2380 106),Z6837,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3380,Z7586,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z681 78),Z5000,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u31 Z1570 31),Z6002,(R u31 Z1570 31),(R u31 Z1570 31)⟩,⟨(R Z2691 u60 60),(R Z7031 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3732,(R Z7821 u40 40),Z3732,Z3732⟩⟩,⟨⟨(R u86 Z897 86),Z5305,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1879 53),Z6298,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R Z7196 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4190,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z5352 u103 103),Z970,Z970⟩,⟨Z1964,(R Z6378 u40 40),Z1964,Z1964⟩,⟨Z2903,(R Z7247 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z228,Z4398,Z228,Z228⟩,⟨Z1141,(R Z5502 u91 91),Z1141,Z1141⟩,⟨Z2225,(R Z6654 u40 40),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4716,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u31 Z1346 31),(R Z5743 u103 103),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),Z6910,(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3446,(R Z7666 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u31 Z711 31),Z5053,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨Z1712,Z6094,Z1712,Z1712⟩,⟨(R u53 Z2731 53),(R Z7077 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3794⟩⟩,⟨⟨⟨Z88,Z4246,Z88,Z88⟩,⟨(R u68 Z1010 68),Z5393,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6446 u64 64),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u121 Z2935 121),Z7294,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z307,Z4498,Z307,Z307⟩,⟨(R u32 Z1191 32),(R Z5540 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u124 Z2276 124),(R (R Z6706 u47 47) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3259 u95 95),(R Z7483 u47 47),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4941 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u95 95),Z5828,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2583,Z6944,Z2583,Z2583⟩,⟨Z3585,(R Z7706 u40 40),Z3585,Z3585⟩⟩,⟨⟨(R Z754 u95 95),(R Z5218 u91 91),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1789,(R (R Z6146 u40 40) u74 74),Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4298,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z5427 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6510 u40 40),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3012 57),(R (R Z7387 u40 40) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4552 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),Z5576,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,Z6782,Z2339,Z2339⟩,⟨Z3341,(R Z7540 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z631 78),Z4967,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u31 Z1555 31) 32),Z5954,(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨Z2659,(R Z6998 u47 47),Z2659,Z2659⟩,⟨Z3671,(R Z7762 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z843 65),(R Z5263 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z6226,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),Z7173,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4352 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1118 86),(R Z5473 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6562,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u124 Z3096 124),(R Z7422 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,Z5681,Z1302,Z1302⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6857 u40 40),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3386,(R Z7617 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z688 78),(R Z5006 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 (R u31 Z1608 31) 32),Z6022,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨(R u124 Z2697 124),(R Z7038 u74 74),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3738,(R Z7829 u64 64),Z3738,Z3738⟩⟩,⟨⟨Z914,(R Z5315 u91 91),Z914,Z914⟩,⟨(R u117 Z1907 117),Z6310,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R Z7201 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4080 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30087 ok30087)
