import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s28079 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035923580733145134) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 8855401025763917086774) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 1022418280549646358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941733) (lf 107763145932836) (lf 1941733) (lf 1941733))) (node (node (lf 1253521) (lf 15033475156) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715618958) (lf 9150621000632472748108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376054855) (lf 1130512369932877872) (lf 6376054855) (lf 6376054855)) (node (lf 66527500640313) (lf 8191246189211708604484) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 1144050653720461432) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 1144052852273938516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1135030266232520908) (lf 84671790792716) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227927)) (node (node (lf 14765162636) (lf 1008918478797242420) (lf 14765162636) (lf 14765162636)) (node (lf 8338874188302428700867) (lf 9372026979807314968678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 8560145015501272629268) (lf 66528037642343) (lf 66528037642343)) (lf 3375445))) (node (node (node (lf 1138823) (lf 1026919677798285319) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 1144037462869262390) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784587) (lf 124804905009178) (lf 52232238784587) (lf 52232238784587)) (node (lf 17114718439) (lf 114360350015526) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 1026938369496236039) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 1135024762163740750) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 15235219512) (lf 66526426882133) (lf 66526426882133)) (node (lf 208915598770236) (lf 122059750096976) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10256777027746147745798) (lf 9297978763947629002798) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 9150621006130030886998) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 127552744914956) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 999903581216882830) (lf 1008926175378751540) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 56630687899719) (lf 1022418279878557708) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 7674701301061115166742) (lf 136904835915977) (lf 136904835915977)) (lf 3318163))) (node (node (node (lf 1220741) (lf 1080963975187660854) (lf 1220741) (lf 1220741)) (node (lf 15906250917) (lf 1035940071326990412) (lf 15906250917) (lf 15906250917)) (node (lf 12396716465226405969936) (lf 138003608223776) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919390896) (lf 12348522552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9961593089371192508422) (lf 125359359058020) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740197) (lf 1117024657037197390) (lf 101716973740197) (lf 101716973740197)) (node (lf 9150593986187843141784) (lf 1044959921273897028) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162371)) (node (node (lf 2214797333) (lf 8043744282121173909550) (lf 2214797333) (lf 2214797333)) (node (lf 172627352436762) (lf 9150621008329054142554) (lf 172627352436762) (lf 172627352436762)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (lf 3309881)) (node (node (lf 12013887651) (lf 9150666023434607001652) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1130494775464869902) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 127553684439066) (lf 892971) (lf 892971)) (lf 3375473))) (node (node (node (lf 598023) (lf 1144026464598868044) (lf 598023) (lf 598023)) (node (lf 97318524510375) (lf 1008926176989364300) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 1022418281623388198) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 999917870841004092) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 1135032459483644004) (lf 9731956877) (lf 9731956877)) (node (lf 4228325431) (lf 126458870415444) (lf 4228325431) (lf 4228325431)) (node (lf 9224362949183415074970) (lf 1022438076188426328) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260685)) (node (node (lf 1269907) (lf 9150666020136072118318) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 1117024664016584816) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 7674521155976508391444) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 56628540203047) (lf 963870381587415094) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 124804502355988) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 13959299104) (lf 2056363) (lf 2056363)) (lf 3539325)))) (node (node (node (node (lf 155655) (lf 1116988374025961518) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 1008926175512969270) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1022431474689376278) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 8191345250811324891172) (lf 1957999) (lf 1957999))) (node (node (lf 1646745) (lf 126452897726548) (lf 1646745) (lf 1646745)) (node (lf 1369155862660497424) (lf 9298276018015710412876) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610110881991) (lf 1130525564072607792) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641107641) (lf 114362363281476) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7748434236364146507923) (lf 1144052852273938439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 9298140915524447191126) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364451407) (lf 91268860657676) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 12819062927) (lf 963869282075787316) (lf 12819062927) (lf 12819062927)) (node (lf 55531042086981) (lf 9298276037806919712880) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 127553281785876) (lf 62129454227529) (lf 62129454227529)) (lf 3178841))) (node (node (node (lf 1204363) (lf 1116991672695062580) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9298185933928534933558) (lf 1400875) (lf 1400875)) (node (lf 52232238784527) (lf 1022438072027676698) (lf 52232238784527) (lf 52232238784527)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 1080981567373705302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170899) (lf 1135026961187029070) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601361141784) (lf 124808529051708) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1139548161054703836) (lf 122060555403356) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429659287) (lf 8486421103894734667822) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 9372026971011221946454) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 7305586271203111387150) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 19327623184) (lf 1035951071677956148) (lf 19327623184) (lf 19327623184)) (node (lf 98531217821732469624815622) (lf 1022431474018287628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 108861718052886) (lf 136904835899593) (lf 136904835899593)) (lf 3424613))) (node (node (node (lf 122887) (lf 1144014369836744758) (lf 122887) (lf 122887)) (node (lf 129754184630436) (lf 981896874993287244) (lf 129754184630436) (lf 129754184630436)) (node (lf 123709085556881) (lf 1022408385884373028) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 118759604551736) (lf 2007267) (lf 2007267))) (node (node (lf 783705509597364358) (lf 136354475335800) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025317) (lf 1144052852273938510) (lf 134702591025317) (lf 134702591025317)) (node (lf 52233044189211) (lf 1022435875957178438) (lf 52233044189211) (lf 52233044189211)) (lf 3416479)) (node (node (lf 5972959257) (lf 9371909855430677545006) (lf 5972959257) (lf 5972959257)) (node (lf 4228309039) (lf 9298276025712291807322) (lf 4228309039) (lf 4228309039)) (node (lf 1603340847951945764) (lf 1044913185855340558) (lf 1603340847951945764) (lf 1603340847951945764)) (lf 3473723)) (node (node (lf 55528894308389) (lf 9372080995515052818484) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 1022431474152505358) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 936839987327189024) (lf 1958125) (lf 1958125)) (lf 3506545))) (node (node (node (lf 335897) (lf 15033475150) (lf 335897) (lf 335897)) (node (lf 131403519221927) (lf 9371927886321861476428) (lf 131403519221927) (lf 131403519221927)) (node (lf 51133264076869) (lf 1022425978204897318) (lf 51133264076869) (lf 51133264076869)) (node (lf 991335) (lf 14898937916) (lf 991335) (lf 991335))) (node (node (lf 14026940557) (lf 1117019160485757030) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 139653010145364) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 16846094424) (lf 68725718605909) (lf 68725718605909)) (lf 3211535)) (node (node (lf 14698111115) (lf 9372080992216517935150) (lf 14698111115) (lf 14698111115)) (node (lf 1556656) (lf 1144050659827368056) (lf 1556656) (lf 1556656)) (node (lf 131407277777063) (lf 7231862348601457147924) (lf 131407277777063) (lf 131407277777063)) (lf 3375437)) (node (node (lf 127005338443943) (lf 1135007169977630774) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 1022435872601735188) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 14764703776) (lf 7584194661) (lf 7584194661)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 819754097153851444) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 9150566945342316298294) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 1130525562327777302) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 127554355527716) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 136348502523988) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 15033073742) (lf 16174686383) (lf 16174686383)) (node (lf 118211661586583) (lf 124806918275128) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905573990584) (lf 127556503011396) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10182981044251920580612) (lf 8855247898978539700270) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94300641405253634983526424) (lf 1080987070233444438) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025195735) (lf 999876089398919180) (lf 123710025195735) (lf 123710025195735)) (lf 3277089)) (node (node (lf 14966513807) (lf 981883680853753908) (lf 14966513807) (lf 14966513807)) (node (lf 112713432342723) (lf 1022395190134030348) (lf 112713432342723) (lf 112713432342723)) (node (lf 108807456308923179341512744) (lf 7674584207470803320854) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342681))) (node (node (node (lf 1597587) (lf 1144013269854748679) (lf 1597587) (lf 1597587)) (node (lf 1433771) (lf 9298239977124063477814) (lf 1433771) (lf 1433771)) (node (lf 100949364644900102929465358) (lf 124805710135328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992432) (lf 104465416306736) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155211) (lf 123159933149274) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 136354475212878) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 1859644) (lf 136903762043081) (lf 136903762043081)) (lf 1139548161054703836)) (node (node (lf 118209782145171) (lf 981880382318821422) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 1035951074228093018) (lf 16711622825) (lf 16711622825)) (node (lf 123709958095064) (lf 792711602964267022) (lf 123709958095064) (lf 123709958095064)) (lf 3309873)) (node (node (lf 2617548835) (lf 1144037462735044660) (lf 2617548835) (lf 2617548835)) (node (lf 963880284776317062) (lf 1130525561656688652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063176) (lf 127553416003606) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3228009))) (node (node (node (lf 1171591) (lf 123158993625164) (lf 1171591) (lf 1171591)) (node (lf 129754184581260) (lf 1080976068271833164) (lf 129754184581260) (lf 129754184581260)) (node (lf 1080987069898653896) (lf 1022424878559035428) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056371) (lf 1044939574134423612) (lf 2056371) (lf 2056371))) (node (node (lf 3288473615) (lf 139653010219134) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319140) (lf 1135024762163740756) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765570287955624935450) (lf 15235334214) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211529)) (node (node (lf 14563877015) (lf 9371927869829187059758) (lf 14563877015) (lf 14563877015)) (node (lf 12819292335) (lf 1080989269927788644) (lf 12819292335) (lf 12819292335)) (node (lf 128108474179749) (lf 8191237152325639897102) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 12148056227) (lf 8043699250522946633782) (lf 12148056227) (lf 12148056227)) (node (lf 13490512069) (lf 16845488142) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 12348489760) (lf 1941675) (lf 1941675)) (lf 3187075))) (node (node (node (lf 1187975) (lf 131950321729614) (lf 1187975) (lf 1187975)) (node (lf 105015105904783) (lf 1117015866581385292) (lf 105015105904783) (lf 105015105904783)) (node (lf 1531274456747122756) (lf 1022438072832983078) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 1040471) (lf 8117459209618201296958) (lf 1040471) (lf 1040471))) (node (node (lf 1543675923) (lf 1117024657909678192) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1144039658134208596) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 16846143582) (lf 15101305051) (lf 15101305051)) (lf 3178773)) (node (node (lf 14832328853) (lf 1008906384169156660) (lf 14832328853) (lf 14832328853)) (node (lf 4765294659) (lf 9371981942711529554020) (lf 4765294659) (lf 4765294659)) (node (lf 1071984270166999206) (lf 101165002326036) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359055)) (node (node (lf 127005875298467) (lf 1026920777310175286) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980235) (lf 1044959918052671508) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8560036937906308562980) (lf 7315693645) (lf 7315693645)) (lf 819750798753185838)))) (node (node (node (node (lf 1138821) (lf 963869285364187188) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1035951071812173878) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 124804904779802) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 8560145025396877279270) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812062219) (lf 139646433132551) (lf 1812062219) (lf 1812062219)) (node (lf 1450153) (lf 123159664312398) (lf 1450153) (lf 1450153)) (node (lf 972895731106496662) (lf 1022431476971077688) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089211) (lf 122059079008326) (lf 2089211) (lf 2089211))) (node (node (lf 12147957909) (lf 8043600166933097791534) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974313) (lf 9150611998930776129622) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 114358605185036) (lf 15101321431) (lf 15101321431)) (lf 3178789)) (node (node (lf 122056126677134) (lf 8043744285419708792884) (lf 122056126677134) (lf 122056126677134)) (node (lf 1026930679425286276) (lf 124803965255692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835916005) (lf 91269531746326) (lf 136904835916005) (lf 136904835916005)) (lf 3473755))) (node (node (node (lf 172037) (lf 981884783385329718) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 9372080996614564446262) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 124807723647008) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506789224625) (lf 118759067680816) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1679501) (lf 1135026961925505114) (lf 1679501) (lf 1679501)) (node (lf 33538661720085) (lf 1144039658134208590) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 1022435875420307518) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204511707326)) (node (node (lf 1677910037) (lf 981880382318870574) (lf 1677910037) (lf 1677910037)) (node (lf 4228358171) (lf 1144037465285181530) (lf 4228358171) (lf 4228358171)) (node (lf 1876195) (lf 8560027918612425900046) (lf 1876195) (lf 1876195)) (lf 3178809)) (node (node (lf 11476967587) (lf 9371972909123995729972) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575395639430) (lf 1022398488803180558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579047833768) (lf 96767358402586) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3441003))) (node (node (node (lf 57349) (lf 1080976069681348684) (lf 57349) (lf 57349)) (node (lf 34637904994319) (lf 1008923977966075980) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898621072) (lf 1022438072698765348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1126034062429536434) (lf 13153894460) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 5435957261) (lf 1080989263955099748) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296204436) (lf 1117012562409111636) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610379350219) (lf 1044959922079203408) (lf 122610379350219) (lf 122610379350219)) (lf 3326217)) (node (node (lf 1269787) (lf 1135030263077634094) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1080990369439416422) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 118756785979406) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195205)) (node (node (lf 15369412773) (lf 9150503894947532996662) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 1022407285298987028) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 491552) (lf 1958059) (lf 1958059)) (lf 3416479))) (node (node (node (lf 1187973) (lf 138547525812302) (lf 1187973) (lf 1187973)) (node (lf 7010555477762724118670) (lf 8855464088253328293964) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721031) (lf 15235072038) (lf 52232775721031) (lf 52232775721031)) (node (lf 712759) (lf 120959030493246) (lf 712759) (lf 712759))) (node (node (lf 10403094675) (lf 1144046255204073479) (lf 10403094675) (lf 10403094675)) (node (lf 855785096552530086) (lf 1117024657037197396) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 139103322218701) (lf 78074720927756) (lf 139103322218701) (lf 139103322218701)) (lf 3293461)) (node (node (lf 120956615032972) (lf 9371765743541136310324) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161584323) (lf 9298276031209849946212) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 9932603412) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 8486322021408760414342) (lf 8043744286519220420662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140421) (lf 1022407285433204758) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177933) (lf 11006345252) (lf 16175177933) (lf 16175177933)) (lf 95666437783598))))) (node (node (node (node (node (lf 155653) (lf 1035923580867362862) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 9150548930943806783542) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 124804636573718) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484301) (lf 108862657576996) (lf 16980484301) (lf 16980484301))) (node (node (lf 1384593) (lf 15033491540) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 9371981929517390020684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641372183) (lf 1022431476434206768) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419987324829752) (lf 8560181070686570725444) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 14161207443) (lf 1144050653250650119) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1008926177660452950) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 9395503116) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 10403111055) (lf 8486421107193269551156) (lf 10403111055) (lf 10403111055)) (node (lf 1613893) (lf 9298276032309361573990) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 107762072190996) (lf 62129454243913) (lf 62129454243913)) (lf 3424597))) (node (node (node (lf 1204359) (lf 1026919680147488820) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 8486529194683838267446) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784583) (lf 1022421579353014298) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 8191345251910836518950) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 1026938371845161046) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 1144031961552699470) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882121) (lf 16845832248) (lf 66526426882121) (lf 66526426882121)) (node (lf 208915598639164) (lf 127557308317776) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 84023517546404981246148614) (lf 9371765740242601426990) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 9298194958719975735382) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479638) (lf 7674512145478718750734) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162407)) (node (node (lf 158331889188880) (lf 8855419039062914973748) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630687948871) (lf 124803965485068) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 8117423158830949711894) (lf 136904835915945) (lf 136904835915945)) (lf 3514795))) (node (node (node (lf 1351813) (lf 1116992772072472630) (lf 1351813) (lf 1351813)) (node (lf 15906250893) (lf 1117004865827618892) (lf 15906250893) (lf 15906250893)) (node (lf 123709085556937) (lf 127558583386144) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 107764488110136) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9961593105863934074886) (lf 126458870685798) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 101716973740181) (lf 1144046255204073550) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454455960) (lf 15235317828) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3195139)) (node (node (lf 3825410069) (lf 1008923975952810030) (lf 3825410069) (lf 3825410069)) (node (lf 172627486654490) (lf 9371981937213971415130) (lf 172627486654490) (lf 172627486654490)) (node (lf 59930430971941) (lf 96766553096206) (lf 59930430971941) (lf 59930430971941)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 9372026952319524274228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 124804099702798) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 936838887815544864) (lf 909355) (lf 909355)) (lf 3408241))) (node (node (node (lf 204817) (lf 9060384846) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 8412697194487219961932) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 124805710315558) (lf 14698569923) (lf 14698569923)) (node (lf 16980549813) (lf 14496235580) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 1144039658604183652) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 131956428636244) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 1022439175700070488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293453)) (node (node (lf 1269899) (lf 9372026949020989390894) (lf 1269899) (lf 1269899)) (node (lf 12819308721) (lf 1135039062526099568) (lf 12819308721) (lf 12819308721)) (node (lf 7047274567) (lf 82473304375316) (lf 7047274567) (lf 7047274567)) (lf 3227975)) (node (node (lf 88858040197222780681601030) (lf 981884780365332534) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 1022421578950361108) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 14496235552) (lf 1663147) (lf 1663147)) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 1135002772535476270) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 8412697182392592056374) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 1022435872735952918) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 8560280132286187012132) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646761) (lf 131950321729620) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 9372062994310682837068) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 1044959919931719728) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 8191345268403510935620) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 1144052852877934716) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 9371927891819419615318) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364418639) (lf 96766418878476) (lf 69825364418639) (lf 69825364418639)) (lf 3178785)) (node (node (lf 14966546575) (lf 123157382545460) (lf 14966546575) (lf 14966546575)) (node (lf 97926090784102505085681668) (lf 9372063014101892137072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227497) (lf 84672461881366) (lf 62129454227497) (lf 62129454227497)) (lf 3211609))) (node (node (node (lf 1335435) (lf 1135006071070359604) (lf 1335435) (lf 1335435)) (node (lf 385067) (lf 9371972910223507357750) (lf 385067) (lf 385067)) (node (lf 52232104501263) (lf 1044959918455324698) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856913489) (lf 101166881374256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797105876965343236) (lf 1135024762902249558) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 1144034160575987790) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509769) (lf 124809065988156) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105000128748) (lf 127558113624156) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 118209782161559) (lf 9150503890549486485550) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9298276023513268551766) (lf 12416622745) (lf 12416622745)) (node (lf 123709890961617) (lf 7674521152677973508110) (lf 123709890961617) (lf 123709890961617)) (lf 3359023)) (node (node (lf 158331889188880) (lf 1080987067951743028) (lf 158331889188880) (lf 158331889188880)) (node (lf 98531217821735768226848774) (lf 1022435872064864268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 114359276273686) (lf 136904835899561) (lf 136904835899561)) (lf 3457381))) (node (node (node (lf 188423) (lf 1144014369970962486) (lf 188423) (lf 188423)) (node (lf 1062946280492531852) (lf 123158993207372) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 132505178579089) (lf 1022418281489170468) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 8191345261806441168952) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 138553498591356) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 123159664312404) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398212635) (lf 1022438074980466758) (lf 51133398212635) (lf 51133398212635)) (lf 3514795)) (node (node (lf 5973155865) (lf 1008926174976098350) (lf 5973155865) (lf 5973155865)) (node (lf 8523341879) (lf 9372063002007264231514) (lf 8523341879) (lf 8523341879)) (node (lf 1603340847750348836) (lf 9529950222) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3506491)) (node (node (lf 10773132748219717271556) (lf 918834384776822838) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973352521) (lf 1130525561790906382) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 11140382752) (lf 1941731) (lf 1941731)) (lf 3252619))) (node (node (node (lf 598041) (lf 15033491534) (lf 598041) (lf 598041)) (node (lf 105015240155279) (lf 1026943874033811532) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133264076821) (lf 1130512369261789222) (lf 51133264076821) (lf 51133264076821)) (node (lf 991319) (lf 15570108476) (lf 991319) (lf 991319))) (node (node (lf 14027202705) (lf 1135033558995271782) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 1035953265466703956) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 1044959922884509788) (lf 68725718605901) (lf 68725718605901)) (lf 3244303)) (node (node (lf 14698111123) (lf 7527091336166825705524) (lf 14698111123) (lf 14698111123)) (node (lf 12752191664) (lf 1144052858850623612) (lf 12752191664) (lf 12752191664)) (node (lf 128108608413863) (lf 90169885884436) (lf 128108608413863) (lf 128108608413863)) (lf 3440973)) (node (node (lf 127005875314855) (lf 1144014369366589494) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 1022438071625023508) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 14898937888) (lf 8389533805) (lf 8389533805)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 918833288956182580) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 9298140897932261146678) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 1044959918186889238) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 96768163708966) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 138547525812308) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 131948912214094) (lf 11879702697) (lf 11879702697)) (node (lf 122609976533143) (lf 1022421581366280248) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121530463204868280) (lf 8560226107782356140102) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 83418980840614172431630340) (lf 9150395804158429397038) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289750265880) (lf 1117015867252473942) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202833862875) (lf 9395732492) (lf 140202833862875) (lf 140202833862875)) (lf 3293473)) (node (node (lf 14966841495) (lf 123157382594612) (lf 14966841495) (lf 14966841495)) (node (lf 125907840311491) (lf 1022398488668962828) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751456828358694338600) (lf 8117306065240637866006) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359067))) (node (node (node (lf 1597603) (lf 100064618463286) (lf 1597603) (lf 1597603)) (node (lf 1400995) (lf 9372026953419035902006) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 124806381305888) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 107763951239216) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758472331) (lf 1026940570734198874) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286629) (lf 138553498501198) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043033) (lf 2056252) (lf 136903762043033) (lf 136903762043033)) (lf 2089087)) (node (node (lf 14429905047) (lf 123156979892270) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 1080987070501879898) (lf 16711622809) (lf 16711622809)) (node (lf 123709958095056) (lf 936826793187606542) (lf 123709958095056) (lf 123709958095056)) (lf 3375413)) (node (node (lf 2885984291) (lf 8486529193584326639668) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1044959917515800588) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063144) (lf 10335027226) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309929))) (node (node (node (lf 1237127) (lf 1026932874152804428) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1117004865827668044) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 1022425978070679588) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 12751192124) (lf 1859795) (lf 1859795))) (node (node (lf 5435957263) (lf 1035953267547095140) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319124) (lf 1144031961552699476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558296054712582170) (lf 16845946950) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3227913)) (node (node (lf 12416393365) (lf 1026943872020545582) (lf 12416393365) (lf 12416393365)) (node (lf 1564855) (lf 1117018066946818148) (lf 1564855) (lf 1564855)) (node (lf 134705543946405) (lf 107761669537806) (lf 134705543946405) (lf 134705543946405)) (lf 3359043)) (node (node (lf 15369281699) (lf 1008918478931460150) (lf 15369281699) (lf 15369281699)) (node (lf 14027399367) (lf 1022399588717477908) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 114354578489376) (lf 1958115) (lf 1958115)) (lf 3219847))) (node (node (node (lf 1253511) (lf 131950455947342) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 1135030265090900044) (lf 105015105872015) (lf 105015105872015)) (node (lf 1531272257522401300) (lf 1022439172344627238) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040439) (lf 108864402407486) (lf 1040439) (lf 1040439))) (node (node (lf 1812111379) (lf 1117024658043895920) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1080990361923141716) (lf 105015642841255) (lf 105015642841255)) (node (lf 139103053766861) (lf 15571116136) (lf 139103053766861) (lf 139103053766861)) (lf 3195157)) (node (node (lf 14832328845) (lf 8486322028001467220020) (lf 14832328845) (lf 14832328845)) (node (lf 1450199766641705027) (lf 9150666049822886068324) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 8781695141208057757862) (lf 882786895388966932) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408207)) (node (node (lf 127005875364007) (lf 1080963973643927606) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 15234924564) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 91270471270436) (lf 8389501005) (lf 8389501005)) (lf 918829990421299246)))) (node (node (node (node (lf 1204357) (lf 981883683739484212) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1080987068085960758) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 1022407285701640218) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 104464745218086) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 139647037456468) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 1026938369496236110) (lf 16174686377) (lf 16174686377)) (node (lf 999917878962077846) (lf 1022435875017654328) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056411) (lf 127556637229126) (lf 2056411) (lf 2056411))) (node (node (lf 810731505810817156) (lf 1008906383766503470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 9298185951520720978006) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114603743) (lf 118756651761676) (lf 17114603743) (lf 17114603743)) (lf 3195173)) (node (node (lf 122058542629014) (lf 1008923976355463220) (lf 122058542629014) (lf 122058542629014)) (node (lf 1026932878448541828) (lf 1022407284762116108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608659625) (lf 96767089967126) (lf 128108608659625) (lf 128108608659625)) (lf 3490139))) (node (node (node (lf 303109) (lf 123157517230134) (lf 303109) (lf 303109)) (node (lf 11879669925) (lf 112155823816780) (lf 11879669925) (lf 11879669925)) (node (lf 62127843418129) (lf 124807857881120) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587536) (lf 120958090969136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 1144034161046044762) (lf 1171471) (lf 1171471)) (node (lf 1387141674337476644) (lf 1080990361923141710) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1008925627905540248) (lf 15235268670) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 140204511576254)) (node (node (lf 2214797335) (lf 123156979941422) (lf 2214797335) (lf 2214797335)) (node (lf 4228210715) (lf 8486529214475047567450) (lf 4228210715) (lf 4228210715)) (node (lf 1892579) (lf 90169483231246) (lf 1892579) (lf 1892579)) (lf 3211577)) (node (node (lf 12013838499) (lf 8855473082258443518004) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1130485979371716622) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 101165404979226) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457387))) (node (node (node (lf 139271) (lf 1117004866834595916) (lf 139271) (lf 139271)) (node (lf 34637770743823) (lf 8855401037858544992332) (lf 34637770743823) (lf 34637770743823)) (node (lf 8855446076609772716176) (lf 1044959919126413348) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980582645) (lf 13288128572) (lf 16980582645) (lf 16980582645))) (node (node (lf 3288604689) (lf 1117018059967332359) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1135026961187029076) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1130531063778312272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178765)) (node (node (lf 6107127827) (lf 1144037462332391470) (lf 6107127827) (lf 6107127827)) (node (lf 2089151) (lf 1117019166458445926) (lf 2089151) (lf 2089151)) (node (lf 9003056068993060733092) (lf 120955809267726) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260741)) (node (node (lf 8412526037914533249156) (lf 9298077847537477845046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1022408384810631188) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 990899676335603744) (lf 1859787) (lf 1859787)) (lf 3441021))) (node (node (node (lf 1253509) (lf 139646903238734) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651750) (lf 9150611993433217990732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376071255) (lf 16845684774) (lf 6376071255) (lf 6376071255)) (node (lf 2039929) (lf 122058542137406) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1144046255808168048) (lf 12013707411) (lf 12013707411)) (node (lf 855785096552530070) (lf 1144046255204073556) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101305037) (lf 7674512144379207122956) (lf 15101305037) (lf 15101305037)) (lf 3326229)) (node (node (lf 14765211796) (lf 918833285265195060) (lf 14765211796) (lf 14765211796)) (node (lf 13624729795) (lf 9372063007504822370404) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 7231979442191768993812) (lf 62129454243941) (lf 62129454243941)) (lf 3244369)) (node (node (lf 8486322024707362447494) (lf 1008923976489680950) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388872717) (lf 1022408384944848918) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974509) (lf 7674701308757696561188) (lf 1974509) (lf 1974509)) (lf 963865986829303854))))) (node (node (node (node (node (lf 548869) (lf 1080959577006932014) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 9298122883533751631926) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 1022425977131155478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2072813) (lf 114360215797796) (lf 2072813) (lf 2072813))) (node (node (lf 1646737) (lf 125351037140999) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 9150666036628746534988) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 1130517867491098672) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905641238745) (lf 8191291225207982391364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 1144052852273938437) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 8855419057754612645974) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909938767) (lf 7674584201973245181964) (lf 52232909938767) (lf 52232909938767)) (lf 3293463)) (node (node (lf 12819062935) (lf 9150503893848021368884) (lf 12819062935) (lf 12819062935)) (node (lf 55530505150531) (lf 9372063008604333998182) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243881) (lf 114359142055956) (lf 62129454243881) (lf 62129454243881)) (lf 3473749))) (node (node (node (lf 1335431) (lf 1080962875541815348) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 8855464076158700388406) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 1022425977399590938) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 120957419880486) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 1035945571099918422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 123159932780622) (lf 12282405043) (lf 12282405043)) (node (lf 12691760790363645214744) (lf 124807320944700) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436585126035516) (lf 8191345279398627213400) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10256777044238889312262) (lf 918829987132964910) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 136901614297257) (lf 9371981935014948159574) (lf 136901614297257) (lf 136901614297257)) (node (lf 123710025212121) (lf 8559955861018387841038) (lf 123710025212121) (lf 123710025212121)) (lf 3211559)) (node (node (lf 158331889188880) (lf 9150566944242804670516) (lf 158331889188880) (lf 158331889188880)) (node (lf 98530627489893313900199942) (lf 1022421578413490188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 8117450180428713984022) (lf 136905372803301) (lf 136905372803301)) (lf 3375461))) (node (node (node (lf 1613957) (lf 1135007170581987382) (lf 1613957) (lf 1613957)) (node (lf 15906152589) (lf 1144026463994495052) (lf 15906152589) (lf 15906152589)) (node (lf 132505178579145) (lf 1859616) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 108863999754296) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11745239183) (lf 131956428808304) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 1135043453861691470) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 16845930564) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 5972893717) (lf 8855401021365870575662) (lf 5972893717) (lf 5972893717)) (node (lf 8389107765) (lf 9150666044325327929434) (lf 8389107765) (lf 8389107765)) (node (lf 57731139018789) (lf 101164599672846) (lf 57731139018789) (lf 57731139018789)) (lf 3391803)) (node (node (lf 1351717) (lf 9298276004821570879540) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1022425976594284558) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 990882084149297184) (lf 614443) (lf 614443)) (lf 3457393))) (node (node (node (lf 335889) (lf 117656804573262) (lf 335889) (lf 335889)) (node (lf 105015240155303) (lf 8855419052257054507084) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569875) (lf 1022421580158320678) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 999920069864292412) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940559) (lf 1144039658738401380) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 136354475212884) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 1044959922616074328) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 1794203) (lf 9298276001523035996206) (lf 1794203) (lf 1794203)) (node (lf 12752191664) (lf 1144046261780856944) (lf 12752191664) (lf 12752191664)) (node (lf 57731273252903) (lf 936830091722489876) (lf 57731273252903) (lf 57731273252903)) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 123157516763190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1022425976996937748) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 999920069864292384) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 1144009971790233646) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 8486484158687564480566) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 1022438071759241238) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 120957285662756) (lf 8523751535) (lf 8523751535))) (node (node (lf 7379454317793767374980) (lf 136348368306260) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369155862660448272) (lf 9372081008709192351820) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441649815) (lf 15235153968) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905574121688) (lf 120959433146436) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 46732801122323) (lf 7527082325669036064814) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511025036863824265240) (lf 1026943874704900182) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1576312102422495310) (lf 101164465455116) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3211553)) (node (node (lf 14966841499) (lf 1116991671688085556) (lf 14966841499) (lf 14966841499)) (node (lf 97926681079912863791333380) (lf 9372081028500401651824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 936831191234117654) (lf 66527500738633) (lf 66527500738633)) (lf 3227993))) (node (node (node (lf 1597579) (lf 1144013269854748677) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 9150620988537844842550) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465414) (lf 15234973722) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 999895880608219184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1207006482449645572) (lf 1144031961552699399) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12282388627) (lf 125359358771278) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 124809468690492) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105000128732) (lf 127558247841886) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12282159251) (lf 9371864819434403758126) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 9372062999808240975958) (lf 16711622837) (lf 16711622837)) (node (lf 1013431976714764496) (lf 82472901722126) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569)) (node (node (lf 158331889188880) (lf 1117015864970772532) (lf 158331889188880) (lf 158331889188880)) (node (lf 127008023060679) (lf 1022438071088152588) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 8560280124589605617686) (lf 136905372803273) (lf 136905372803273)) (lf 3506533))) (node (node (node (lf 319495) (lf 112159246368844) (lf 319495) (lf 319495)) (node (lf 129754184630412) (lf 1026932871938080844) (lf 129754184630412) (lf 129754184630412)) (node (lf 132506252353737) (lf 124805576097828) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 120958627840056) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 139653010202750) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 1080981565829988436) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232909840411) (lf 1022439174492110918) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 10268893333) (lf 8855419035764380090414) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 9372081016405773746266) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644037) (lf 7305793436785970806798) (lf 134705812644037) (lf 134705812644037)) (lf 3522875)) (node (node (lf 10773348921001831055364) (lf 918834385179476022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047094345) (lf 1044959917650018318) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 936845484885409824) (lf 2056429) (lf 2056429)) (lf 3424633))) (node (node (node (lf 598057) (lf 125353386082382) (lf 598057) (lf 598057)) (node (lf 131403519221903) (lf 1035951073288568908) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 1022431475763118118) (lf 48933972254741) (lf 48933972254741)) (node (lf 991287) (lf 7969876249829001691198) (lf 991287) (lf 991287))) (node (node (lf 936845489248256140) (lf 1144040758115811430) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015777091751) (lf 1080989262411497556) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725718556749) (lf 15235514460) (lf 68725718556749) (lf 68725718556749)) (lf 3260687)) (node (node (lf 14698111115) (lf 819754093462863924) (lf 14698111115) (lf 14698111115)) (node (lf 1507504) (lf 9150621013826612281444) (lf 1507504) (lf 1507504)) (node (lf 131407143297191) (lf 91269397528596) (lf 131407143297191) (lf 131407143297191)) (lf 3457357)) (node (node (lf 100617059360931) (lf 981884780365381686) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980291) (lf 1022439171136667668) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 15570108448) (lf 7584194637) (lf 7584194637)) (lf 98965106622469)))) (node (node (node (node (lf 548883) (lf 98964972666932) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 9371927874227233570870) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 15234940950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 101166210285606) (lf 8523735119) (lf 8523735119))) (node (node (lf 2885787659) (lf 139646433132549) (lf 2885787659) (lf 2885787659)) (node (lf 11879702673) (lf 136347495596110) (lf 11879702673) (lf 11879702673)) (node (lf 999917878962176198) (lf 1022425979412856888) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136904768684216) (lf 114362497499206) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10182981059645284720644) (lf 9371756733043346669614) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289616048152) (lf 1135030265761988694) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321435) (lf 107761535320076) (lf 15101321435) (lf 15101321435)) (lf 3326241)) (node (node (lf 14966841487) (lf 1116991671688134708) (lf 14966841487) (lf 14966841487)) (node (lf 918844288368394372) (lf 1022399588180606988) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 90170020102166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 100064618512438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400971) (lf 9298276005921082507318) (lf 1400971) (lf 1400971)) (node (lf 62127843434573) (lf 124806918242336) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 108863462883376) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187981) (lf 1026940570868416602) (lf 1187981) (lf 1187981)) (node (lf 33538930286613) (lf 139653010145358) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930377) (lf 1022425979815510078) (lf 136904298930377) (lf 136904298930377)) (lf 1720444884026638398)) (node (node (lf 7896026202252887867526) (lf 1116988373153202222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150418326558640242840) (lf 1117015867520909402) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 123709958062288) (lf 9529720846) (lf 123709958062288) (lf 123709958062288)) (lf 3424565)) (node (node (lf 1306066984232058915) (lf 8855464075059188760628) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 8486466154191170060422) (lf 15234859020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 90170288537626) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1035940073407561804) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 1135019264605585484) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080978823225868432) (lf 1022431475628900388) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 972885277557686332) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 123159932780628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224209946) (lf 1022435876628267088) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260681)) (node (node (lf 14563877013) (lf 1080987067549089838) (lf 14563877013) (lf 14563877013)) (node (lf 17114325175) (lf 1135032465456332900) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041039229124) (lf 108861181181966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490115)) (node (node (lf 12148088997) (lf 8412634131997808754742) (lf 12148088997) (lf 12148088997)) (node (lf 14564270279) (lf 1022401787740766228) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 120952453562400) (lf 2056431) (lf 2056431)) (lf 3375485))) (node (node (node (lf 1384583) (lf 136348502523982) (lf 1384583) (lf 1384583)) (node (lf 131403384938639) (lf 1144037464345657420) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531274456545656852) (lf 1130525563401519142) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 843863) (lf 114361960628286) (lf 843863) (lf 843863))) (node (node (lf 1812127763) (lf 1135039056419192944) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1117019159478976596) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 7305550241306580729868) (lf 14832853197) (lf 14832853197)) (lf 3227925)) (node (node (lf 14832279693) (lf 8855256909476329340980) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 9298240002412830916708) (lf 13356277955) (lf 13356277955)) (node (lf 1044962122311188646) (lf 972858889278554132) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457359)) (node (node (lf 6715398561535624495238) (lf 1135007169977679926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 1022401787874983958) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 96768029491236) (lf 16175177957) (lf 16175177957)) (lf 95666437734446)))) (node (node (node (node (lf 1335429) (lf 123157382996020) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1117015865104990262) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 1022408385213284378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 8191246172719034187814) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403029131) (lf 981902375571374166) (lf 10403029131) (lf 10403029131)) (node (lf 1450129) (lf 1035945568885194830) (lf 1450129) (lf 1450129)) (node (lf 999917328870719638) (lf 1130525564609478712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8560280156475442823248) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 8855256906177794457646) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 9371972927815693402198) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967070935) (lf 120955675049996) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 122058542629006) (lf 9150548929844295155764) (lf 122058542629006) (lf 122058542629006)) (node (lf 1026932878649892996) (lf 1022408384273760268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803303) (lf 101165136543766) (lf 136905372803303) (lf 136905372803303)) (lf 3539291))) (node (node (node (lf 565253) (lf 1035927978913873974) (lf 565253) (lf 565253)) (node (lf 11879669901) (lf 963882476215320652) (lf 11879669901) (lf 11879669901)) (node (lf 12396576851988690042896) (lf 124808529051680) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1085498367919587504) (lf 122057602613296) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 43433863553039) (lf 1144034161180262490) (lf 43433863553039) (lf 43433863553039)) (node (lf 1387141674337476628) (lf 1117019159478976590) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1117015867454570648) (lf 16845881406) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1148555359906676926)) (node (node (lf 3825410071) (lf 1080959575597416494) (lf 3825410071) (lf 3825410071)) (node (lf 172627486801962) (lf 9150612001129799385178) (lf 172627486801962) (lf 172627486801962)) (node (lf 1859779) (lf 7674593210272011567118) (lf 1859779) (lf 1859779)) (lf 3227961)) (node (node (lf 11476983971) (lf 9150620987438333214772) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 124804099473422) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 10335256602) (lf 909421) (lf 909421)) (lf 3506539))) (node (node (node (lf 204807) (lf 1135019265344110668) (lf 204807) (lf 204807)) (node (lf 34637770711055) (lf 9150548943038434689100) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 15235055652) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 13959299132) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436088337) (lf 1117018060974129252) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 1144034160575987796) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675162) (lf 15235416144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195149)) (node (node (lf 6107127819) (lf 9371972905825460846638) (lf 6107127819) (lf 6107127819)) (node (lf 12819292335) (lf 1135033564967960678) (lf 12819292335) (lf 12819292335)) (node (lf 9003074083391570215076) (lf 122055320911886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293509)) (node (node (lf 1368103) (lf 9371864823832450269238) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1022413882368851988) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 13153894432) (lf 1859755) (lf 1859755)) (lf 3473789))) (node (node (node (lf 1384581) (lf 139647037456462) (lf 1384581) (lf 1384581)) (node (lf 8781442908838841073806) (lf 9371972922318135263308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 1022418282294476848) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032793) (lf 127556100358206) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161191059) (lf 1135043454465704056) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 1135043453861691476) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980386013) (lf 81373255860236) (lf 16980386013) (lf 16980386013)) (lf 3162391)) (node (node (lf 14765211788) (lf 918833285667848244) (lf 14765211788) (lf 14765211788)) (node (lf 14161600707) (lf 9372081021903331885156) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 7969849205141493235732) (lf 66527500755045) (lf 66527500755045)) (lf 3260753)) (node (node (lf 8486322024707295297670) (lf 8412679167994082541622) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 1130494776001740822) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 8560145024297365651492) (lf 16980484325) (lf 16980484325)) (lf 123156980359214))))) (node (node (node (node (node (lf 90119) (lf 1080959577141149742) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 9371909859828724056118) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 1130512368188047382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 118758262374436) (lf 1941709) (lf 1941709))) (node (node (lf 1384601) (lf 125353386082388) (lf 1384601) (lf 1384601)) (node (lf 1369121227842846736) (lf 9372026965513663807564) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441748119) (lf 1022435874480783408) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 8560226106682844512324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 1144052852743716988) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 9150566962934502342742) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451415) (lf 90169349013516) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 14966546583) (lf 9371864822732938641460) (lf 14966546583) (lf 14966546583)) (node (lf 46734412161093) (lf 9372081023002843512934) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 120956211920916) (lf 66528037642341) (lf 66528037642341)) (lf 3490133))) (node (node (node (lf 1597575) (lf 1116991671687872519) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 9150611981338590085174) (lf 15637881001) (lf 15637881001)) (node (lf 61029271347279) (lf 1022431474957811738) (lf 61029271347279) (lf 61029271347279)) (node (lf 1144046262788341934) (lf 122056931524646) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1155085) (lf 1080981567239487574) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1117012562409111630) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495359512) (lf 124807857881148) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436585126035516) (lf 120960775323736) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12282175639) (lf 1008918478394589230) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 9298239994716249522262) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025212113) (lf 81373390077966) (lf 123710025212113) (lf 123710025212113)) (lf 3227943)) (node (node (lf 19327623192) (lf 9371927873127721943092) (lf 19327623192) (lf 19327623192)) (node (lf 98531217785703672605851654) (lf 1022425976460066828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 107762206408726) (lf 132506789388489) (lf 132506789388489)) (lf 3391845))) (node (node (node (lf 1105927) (lf 1135007170716205110) (lf 1105927) (lf 1105927)) (node (lf 96768433094796) (lf 963882476215369804) (lf 96768433094796) (lf 96768433094796)) (node (lf 132506252353741) (lf 2056224) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056437) (lf 114361557975096) (lf 2056437) (lf 2056437))) (node (node (lf 11745222795) (lf 136354475319416) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 1144050653250650190) (lf 101716973625493) (lf 101716973625493)) (node (lf 52233044189259) (lf 1022431477910601798) (lf 52233044189259) (lf 52233044189259)) (lf 3260675)) (node (node (lf 3825475609) (lf 9150548926545760272430) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 9372026973210245202010) (lf 1564735) (lf 1564735)) (node (lf 1603340847951945796) (lf 936826793187835918) (lf 1603340847951945796) (lf 1603340847951945796)) (lf 3440955)) (node (node (lf 55528894275619) (lf 9372062981116543303732) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 1130512367651176462) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545496010794) (lf 11006148640) (lf 1630363545496010794) (lf 1630363545496010794)) (lf 3482023))) (node (node (node (lf 598033) (lf 119855827861582) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 9150566957436944203852) (lf 97318524477583) (lf 97318524477583)) (node (lf 981902380672499858) (lf 1022424878693253158) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1040505) (lf 14764703804) (lf 1040505) (lf 1040505))) (node (node (lf 11879456909) (lf 1080990363466727526) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579666835849238) (lf 138553498501204) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51133398294605) (lf 15235481688) (lf 51133398294605) (lf 51133398294605)) (lf 3162383)) (node (node (lf 14698111123) (lf 9372062977818008420398) (lf 14698111123) (lf 14698111123)) (node (lf 1556664) (lf 1135043460572610680) (lf 1556664) (lf 1556664)) (node (lf 131407277777095) (lf 9932374036) (lf 131407277777095) (lf 131407277777095)) (lf 3342663)) (node (node (lf 88859811120682653817520134) (lf 1116992771199713334) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 1022431474555158548) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1044956066809085984) (lf 1941613) (lf 1941613)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 1144009971924451374) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 8855419040162426601526) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 1022439171270885398) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 122056797306916) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 136347495596039) (lf 1138699) (lf 1138699)) (node (lf 1450159) (lf 117653516222542) (lf 1450159) (lf 1450159)) (node (lf 122609976631447) (lf 16845766704) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905574121656) (lf 122058944790596) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10182836929063844724740) (lf 810743595673223214) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289750364184) (lf 1035951073959657558) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1576329145188270158) (lf 990868890009960460) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3244321)) (node (node (lf 12819030159) (lf 1144013269854961716) (lf 12819030159) (lf 12819030159)) (node (lf 97926681115941660810297348) (lf 9372081032898448162936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 10066591766) (lf 66527500738601) (lf 66527500738601)) (lf 3277145))) (node (node (node (lf 1335443) (lf 1144013270325116980) (lf 1335443) (lf 1335443)) (node (lf 352267) (lf 9371981917422762115126) (lf 352267) (lf 352267)) (node (lf 100949364581849158054887438) (lf 124805575901216) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992464) (lf 11811651632) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1207006482650996740) (lf 1144031962157006934) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 819754100241744018) (lf 126458870415438) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622509721) (lf 127558583386172) (lf 123709622509721) (lf 123709622509721)) (lf 139105000063196)) (node (node (lf 14429642899) (lf 963865983540903982) (lf 14429642899) (lf 14429642899)) (node (lf 136901614280873) (lf 9372081014206750490710) (lf 136901614280873) (lf 136901614280873)) (node (lf 1013431976714764496) (lf 84671925010446) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260721)) (node (node (lf 1335331) (lf 1135030263480287284) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1022439170599796748) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803241) (lf 120956346138646) (lf 136905372803241) (lf 136905372803241)) (lf 3211625))) (node (node (node (lf 581639) (lf 963882479503720524) (lf 581639) (lf 581639)) (node (lf 129753781928076) (lf 1035940071327039564) (lf 129753781928076) (lf 129753781928076)) (node (lf 132506252353681) (lf 1022421580024102948) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 122058139484216) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 139653010145287) (lf 2214731791) (lf 2214731791)) (node (lf 828761849185206420) (lf 1117010363385823316) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1558297154291458122) (lf 1044959921408114758) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3178761)) (node (node (lf 12416393367) (lf 9150566940944269787182) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 1035953273654001764) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644005) (lf 7674728318260832927758) (lf 134705812644005) (lf 134705812644005)) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 7896125297933001785398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 15234875406) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 11811553312) (lf 1941707) (lf 1941707)) (lf 3449251))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726542) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 96218744414351) (lf 1080987069562355788) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 1022435873809694758) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040487) (lf 8117450202418946539582) (lf 1040487) (lf 1040487))) (node (node (lf 1204243) (lf 1144040758250029158) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1117018059967332436) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709890977997) (lf 16846127196) (lf 123709890977997) (lf 123709890977997)) (lf 3326223)) (node (node (lf 10403094669) (lf 8043600170231632674868) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 9298194966416557129828) (lf 1597507) (lf 1597507)) (node (lf 1071984270166999238) (lf 96766955749396) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3490125)) (node (node (lf 127005338427555) (lf 123157516812342) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698520779) (lf 1130525562193559572) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 7674593222366639472676) (lf 8389501029) (lf 8389501029)) (lf 100064618266629)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98961684070407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1026943872557416502) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 16845553686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 11140562982) (lf 8523735087) (lf 8523735087))) (node (node (lf 5033271307) (lf 139646903238740) (lf 5033271307) (lf 5033271307)) (node (lf 16174686383) (lf 139646433132622) (lf 16174686383) (lf 16174686383)) (node (lf 999917878962176150) (lf 1130512370469748792) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2072827) (lf 120959567364166) (lf 2072827) (lf 2072827))) (node (node (lf 12147925139) (lf 819750794927980590) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 1144037465016746070) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862871) (lf 108861046964236) (lf 140202833862871) (lf 140202833862871)) (lf 3457315)) (node (node (lf 104463940632718) (lf 1144013269855010868) (lf 104463940632718) (lf 104463940632718)) (node (lf 8412634141899923931268) (lf 1022401787203895308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 7674593214670058078230) (lf 132506789404901) (lf 132506789404901)) (lf 3440987))) (node (node (node (lf 106501) (lf 963870384875814966) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 9372062982216054931510) (lf 11745452195) (lf 11745452195)) (node (lf 44535523155985) (lf 15234203680) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856721) (lf 114361021104176) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758505101) (lf 1080983766262743130) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 1117018059967332430) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 1022431477373730878) (lf 136904298930329) (lf 136904298930329)) (lf 140204511707358)) (node (node (lf 1253401) (lf 1144009971320078382) (lf 1253401) (lf 1253401)) (node (lf 4228358187) (lf 1135030266030424154) (lf 4228358187) (lf 4228358187)) (node (lf 123709823844560) (lf 7674584203072756809742) (lf 123709823844560) (lf 123709823844560)) (lf 3359031)) (node (node (lf 11208532131) (lf 9150611980239078457396) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 16845471756) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150634525732254580904) (lf 91269800181786) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391851))) (node (node (node (lf 1630343) (lf 1035940073541779532) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 1144026463994544204) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898653840) (lf 1022435873675477028) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1728691) (lf 990899676335603772) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1080989263820882020) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 1080983764853276756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350227) (lf 1022438075651555408) (lf 122610379350227) (lf 122610379350227)) (lf 3293449)) (node (node (lf 14564139161) (lf 1117015864568119342) (lf 14564139161) (lf 14564139161)) (node (lf 1564847) (lf 1144039664711090276) (lf 1564847) (lf 1564847)) (node (lf 9003074085041039229092) (lf 114358739402766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178821)) (node (node (lf 15369314469) (lf 8855355989767643299894) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 124804502126612) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 122052099407904) (lf 1958091) (lf 1958091)) (lf 3391869))) (node (node (node (lf 1646727) (lf 138547391594574) (lf 1646727) (lf 1646727)) (node (lf 131404458745999) (lf 8486529206778466173004) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 1044959919260631078) (lf 1761367) (lf 1761367)) (node (lf 843831) (lf 8117540274411494113342) (lf 843831) (lf 843831))) (node (node (lf 10134659219) (lf 1144046255673950320) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1144040757645852756) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353243) (lf 8190993956846249820172) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 10335977612) (lf 9150404814656219037748) (lf 10335977612) (lf 10335977612)) (node (lf 13624713411) (lf 9372026978707803340900) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 990873288056471572) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178833)) (node (node (lf 8486285992611741450374) (lf 1144014369366638646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 124804636344342) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 101166076067876) (lf 16980517101) (lf 16980517101)) (lf 95666571952174)))) (node (node (node (node (lf 1597573) (lf 1026919680013271092) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 1135030263614505014) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 1022413882771505178) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 108862791794726) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403045515) (lf 123159664713814) (lf 10403045515) (lf 10403045515)) (node (lf 1974449) (lf 1117010363385823310) (lf 1974449) (lf 1974449)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (node (lf 208915598770268) (lf 120960238452816) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 10256632912558071889926) (lf 9150404811357684154414) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639145) (lf 8855473100950141190230) (lf 12416639145) (lf 12416639145)) (node (lf 17114587355) (lf 122055186694156) (lf 17114587355) (lf 17114587355)) (lf 3260709)) (node (node (lf 122058542596238) (lf 9371909858729212428340) (lf 122058542596238) (lf 122058542596238)) (node (lf 1630279) (lf 1022413881831981068) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 10066821142) (lf 132506789404841) (lf 132506789404841)) (lf 3162463))) (node (node (node (lf 1155205) (lf 1080963975053443126) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 123158993158220) (lf 11879620749) (lf 11879620749)) (node (lf 12396716465226540187664) (lf 124809065988128) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8892402629997261095088) (lf 127555160834096) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9961448974183116652550) (lf 125359358771207) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1387141674136010772) (lf 1144040757645852750) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1117012018962432152) (lf 1022431477776384068) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555359906676926)) (node (node (lf 5972893719) (lf 1144009971320127534) (lf 5972893719) (lf 5972893719)) (node (lf 1414164371881672730) (lf 9371972930014716657754) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 1859747) (lf 91268994875406) (lf 1859747) (lf 1859747)) (lf 3277113)) (node (node (lf 12013854883) (lf 9371981916323250487348) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1022407284896333838) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 114359544709146) (lf 893003) (lf 893003)) (lf 3285391))) (node (node (node (lf 335879) (lf 1144026464464650316) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169894) (lf 9371909871923351961676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134467) (lf 1022413883576811558) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 990910671452045372) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219409) (lf 1135032459349426276) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 125359358771284) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029609626) (lf 16846028880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244301)) (node (node (lf 1270064574753816586) (lf 9371981913024715604014) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551833775) (lf 1144040764222718054) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 127552879132686) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 56628540153895) (lf 100061195911222) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 1022418280415428628) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 13288128544) (lf 2056395) (lf 2056395)) (lf 3506557))) (node (node (node (lf 1646725) (lf 117656804573268) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651726) (lf 8855473095452583051340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 124806381404208) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032761) (lf 7674737355146901635140) (lf 8121032761) (lf 8121032761))) (node (node (lf 10403111059) (lf 1135043454599921784) (lf 10403111059) (lf 10403111059)) (node (lf 855785096552431766) (lf 1144050653250650196) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16980353229) (lf 82472767504396) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 120956615032972) (lf 8043699249423435006004) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161633475) (lf 9298240003512342544486) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 8117423157731438084116) (lf 57731273498697) (lf 57731273498697)) (lf 3342673)) (node (node (lf 1384489) (lf 8486466144289054965814) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 1130500273559961622) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 104464611000356) (lf 15906676941) (lf 15906676941)) (lf 1026916381478387758))))))
set_option maxRecDepth 524288 in
private def p28079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b47cb8edb00a6014402a827d17821fc45ff8c111776301c12b842b0fed1fc602887f1178e2ff45e547f19782014c328805505fa17542f0805104fa31ac5fe8c9d0fe232225fec48317f931ae029865100aa0bf42ea85e100a209f464087f1192d2ff634d869910ca22bc284889c97830154028805317822ff46358c75090610ac4324f9395aa13b45304f8789d613a45254cbd997a175402885e100aa09f4029865105fa328c6478c1717a231ec3f8c2e304ae1fc2678c0f1024132f634d8699011a12cc5f7c52319e21a645f78c4198822ad42828b169883141c2848a9897df1a6c34c8aa596722a942858b0290bb224c2ce85af103e3e042ea829f0c823e4c42e4bb1966e29cc2738ae690bb32f41ab86470d221a6434d885d1f2e3e6c7cc80e5011a04dc25981551f0e039434d86990192114c291808f01360fdc6448c4117de2ec406d803901563be60d186dd9df21b727cdcf9712b13e663238691197a1a6434d885d1f3231ec5e88257191d3e661a981fa9f2f12dc45cc44f0119217645c890b10ba232a65eccbd068e0daa7cac34912d13e4e449829f0b5e207c2a08f810bc20cb47c98ecf004a076c1244f938baa19042f080e904991e363e5878c9f231c2c7c7c7d10dcd3e360d28f8b8f1a3e263e5870e9f0f1a6c34c8aa1169a2b242828b2e9f0b14145644e8b8ef22aa63e986dc95432aa42838aa095532c242858aa8912717547c1485d804e150422385290a5621741cb887911260e2428484e71d15207e2ea881f0b4a3e0e14f863c903f3e042ea8f7f103e088c2d7863c9f03175432385ad0c76208e1ef868c903f3dfc7c088231f0a32cc151881e90473dfc7c085e10baa19047c38cb3065a0d147c1481f865a208c7678345103d208e1a288229f0f237c470808d089e2d527c2c8df11c23da27c1c823103e02347b480b504993e061998f7f853e0db27bec1570d1d3dee1d1886c916b1b743e986fe916722d4459808c9ef3141c2848a9a8e271cc40d687a10e253dde03781cd1eeb1c6c36846d58daa04443df86f69ee712a4781c06f1e061e3a7b7cf6f0da53dc63c68f6f8f961dea38ec7cb0e39239647188e501193db6072808c9ed7055c0464aa18a122a827b4c2a3054202322dfc5bf1d690cfe19f874d09a93d9622e837d07611e767ac84e10bca119423182350ea308cc01a474d8e9a1d443ce4f618d32188435c47e38fc618144e247738c1e10d42e3877308593c4e075808c90531d443a647e390521f8c7b089c68fc717ec4e0860d1052140c30389850bce19c44ce8f650d6a1f8c7894f658cde26f433989770ba217241a3834d122607cc75bc28f04f520a675b89c710523d944ce867312ee0d4c0998369051e0a740cd819f02c603227b3c28f06d13d9675b8671138d3ade2e685c91d6d3d8e28d8eb89ec3146c4d64f5f8e860cf27aec4570fa93d6e1d18cd08ee31f943b84f598bb6194c2704f578bee1aaa7aac3dd01193d4e38587098fa21c227a8c7110f6f3c0c037473d8f961cf23b9c7b70fb21dca3a0c7a10e813d3e2b585b69e9b049c04647d78c3e19023ddc7bb0b8d1ade30e86b68d931b243eb4f4b886a18ca7a4c5fb088e106a7a3c5f30fc51b3636687d50d413d1630380b904991e4e3c986cd1e871f5434f4f418fca1e4a79fc6150d691af630e86bc9e0b01bc78283148b7f16fc34f44bd930a3cdc4c644b98972022425e46a78be61a9a1afc35f0d713cf610d82150aad3cee29d853f03ed1ed636687b50b8d3ce628c85348f37171c3ea87e50f691b2e365879a9e6f17cc2758f358a123cce34f87d50d9a1e4c75e47958fb21e52798c3f107da00d2797c43508093cb629e853f00693cae22e851d09c53ca63ee876d8f8e1db2793c6311e4b1f5c3ec87c29e47139c26747e38fc61b343ea84eb0d3d3c8609982fa9e3f3c343f14ebb9d76171a78ec50913193c6e2e387990f8e1eea78cc29f04913c5e05c824e9e2b08ac1a14f13934a14444d64f11899e10143c987e50ed13c3e3c98f0d8fca1f52785c1f50c4607e2784c0f702353c1e189806f1e0b1cfc781c7bf0da93c06156865902060bea2b4c375076509a602a856904d207da16cc043042a06dc0ed42cf859e193416c4eff80aa085c13281f49dfb0504079810f034e3bee3798ef98fa61c3277bc45d09b93bd606a81a281fb03f407d86589de70a9417d4ef187a61152777c65709293bb6020815301193b7e2b583d71dbd3bae29d856d0bc93ba610b821504913b9e2d983b71dcb0f441e984149dbf015476f4ee380aa08640464ee1841e0c3276fc1f900660ed276ec3d308b13b6e02b83d701193b666f6862d1bc11c6e3e9871a9daf085402a81b703f13b561328055042e07ea000c011000e000403783a50d9e1d863e887609da71a64769444388860232769c62506b21ae2768c6970bfa19843554ecf86620ccc0464ecd86460d441b34ecb87c20232764c081097505b63b785c70d961ef20b5c16b02da00d222bc7e50e851146228808508ad3b1e09981a09d8b04cc24b4ec38a721552760c7010f961baa75fc13303353af61f584ce8d631a5c30183ef0d62192c27045bd8d6a16f435047458fb21d1275dc7d90f6d3ae634c8eb786b61af275ac4e9099d3ace1ba83d10cba0e62758c7e50fc53abe29d862303e615da2d9c37b077116c62d8808b0b65) (q (ReplayFast.packedGroup 6 0xa2a3e9c5f10fa51f9627387e50f993f160ec82d09f873c3c3524fc189f614da2dfc7950d9216fa7dfc6030d510a5614a829301190d661ac86250d613e5e2a38f8988e23c8e3c387ac9e2f17cc34f4f159e1e1a8a3c9c5f309d61e4c2674ee789fe180c3574ddb8c0613fc35444cf89d60fa42674cf189de136a218c7430861334e11285b499130a7414c808c8fcb11c43c187968fb3144422e84da8fa70e242a347d18bde1a923e7c37507691f361f48f228f9700dc669479d8d361e723b9c3e70ee51f1e0398dda8f8b11347cb47bf80ae3b9a3dec5091d790d7e34c835e8f77012c67847b98d3232223d9c5fb1f11099602a82648f63181c78b47a986923c52087c039021d073601d81cc839f00ec0e741cb8076072a1c6c03d07190e2e01e838a871f00f41c740ad806e02b2054c037015102ae01b80aa815f00dc05741238096048a090c04b024104960258124823f012c08f41138072044a05fc049017d030602480c08187012406141e5809a07920f3c04d03cd078e02681e2822b00e408a4111807204421d3c04f074d0ea602783a8874b013c1d243ab809e0eaa3d3c7d90f4d1b5e3f286d68e6f1f9439b40178f7e005a3adc7bf0eb51c7e3df871e8dc31efc370472f8f7e1cba376c7bf0dd91df63df877c8ecb1efc3b246c58f961b123d1c7cb0f611c9e3e587268e031f2c38046f58f961bd23b1c7cb0ec50dce3d183728f0f1e8c3c3476f8f461dba3d0c7c70f7506d63e381b48f3f1f1c3e247918f9e1f3239ac7cf0e691e0e3e787828ebf1f3c3d4474f8e9e1d7a3bfc74f0f211d9e3a7877e8eb31d3c3b347558f421eca398c7a10e611ca63d087288e431e8439046c38fa61b0a3a9c7d30eb11b063e886c08e471f443cf47178fa21c8a2e3c7bd0b8d1b663dc85c686e71d541b946d78ea60dca0dac717036901be36c806e8da31b5c03746cf8da201ba363c6cf00dd005e36380168d8b1b1400b46c38d86005a7d7c3890be2101c053824f038a152a7b2c53d1f5d331634c8cc4992f14ec64b45d58d2e17527abc0571ec91af634c86bc9e7b1a5c7ab46b78d321ada134c21704d13c2e02a8f0a9e5714e479e4f0980823c222b4c0570ad13bde34d8f2a9dbf1a6c77b46bf84363b7a0fac05503e907de02a81f683f301540fc41fd80aa07f21dac05707690ee602b83b88767015c1d943b180ae0ec21dbc057076d16ce02b85b28d771a6435d46b98d321ae2358c6990d7d07ee02a81fa89bf1a6c26f44dd8d361372271c69b09c5136e34d84da89c31a6c27044f389e61ac2356c6970d59070e29f81c2870314f41c040c980a203222bbc53b0aed04d602981348237010408d45578a72155a2adc5390ab515d629d85748ae714ec2b945718a7615c22b7c53b0add076e02181da872f01141cb4395808a0e521cdc04507350e660228398873b01141ce45598a7215622aec5390ab91abe34b86ae8d571a5c35546a98d2e1aa27d5c0431f5515562fa85549eb31a6c7ac4f3b80aa3cea759c0451d651b0636080169f7b0ed429e837d0cb1118622f846100693eee2ee8fba97ff051401e8bfe9f77176c0528f2c9f7319243464fb780a2015413e4fb58cba16943464fb380ae126a591c66f0ce22c8a7d6c1950a693b1628c8ec4864f0c9c7d64ddb825212cc7d94dc59bb615146e24fb38936125c1e9837d07653ec640f85369f5f0f541ed8380903f12d440f4fad864a02327d5c075004a076a7d4c35106d53e9e115834d0ee93e9614f8ca29f47192c24386908e6717bc3d287330faa152c15f846f0d493e862f786a09f3f37e46bc82b71c813e761f58eb49f3708ac19e4f5f8b3a3c3630d863c8eeb1a847868f5e8e871f1c3ba46cd8d9a1d0a5ffc46d17fd3e6615786589f1708ac1a4833c9f130a7c1284f818082010c7b74f7590563dbe19682ce99df1764320472b8fca1caa674c20118ed2f1e5e3806e99a701bc5e380ae998b187435c4cbd86460d4c17c4ca3864632761a9836a992f186c2b84c898a421ada640c4ad0d1931ee30f82970c79193e14f864e91270c8c34745558a721552327c03f008609422aac65d0b4a15522eac64f007e010c44985e10baa18e412547ab8f8e1eaa2eac5d5053e1902373c0490fa21b9c0604c758e2206aa369c7cb0da601ba38ac77f034a1d3c38a4c17887e3dbc0374c0780de3dd40e54bef8f521f3c3ed47f1829e0232327c8930fe2193c2ea86411f021a6c34c864705463da47678691096612dc5f7426584ca07da5ddc1ab1f16129a42ec7890dfb1f4437e481f896e0232327c59d00a2015c40f868b10ba193c66f8cd3084a2f42327c64f00a6015c24c886519d211fc669485d80a6305a40fc05500a61944323869105fa207c60b885d05c6328a42ec05518f5207e41e883b095a19d441b47f1903e21744498f811776191c3f886910c72301c76746d58daa01ba635c1a518233e243804c0799d2323c32785e10baa014c028805500ae305c5e88c7b04fa334c24c825708fe1fea5ffcbcb02221e2c379c7d30de52eee7c0881f112621743f880e9089e112c5dd4bfd89d629d25e5c3c709512eee2a08ce917762eda5e3caa90da12f0638781ac97771a6c1ce8501198a33bc23483ff14951fc62a0869b0fe203a4227844b073a14046778cc5176e0ffc7c38a608fe31a2c31c85af0bc2175465e84b70a52) (ReplayFast.packedGroup 6 0x11b46938f090cca14d445f400b8016017403084a5071e15b63ad878e80b30bd40268d3f009e355402c86bf1abe20846ac88270112022c1e881351aa600bc07f80f703f234bc693856d08da223c3408d45211a0ac477e8d34904f20846ac804f1aaa013469f86bf1abe209c09a814d029e349c6a286950d02223c2368fdd1aa5209e17a804f1aaa00c401780f7076a349c2b685530cca0e646a9846d111e221434085451a8a0b2469d455385ea013469f908d1a8a1a04447882708da0adc6a98d3b0aa60e622b6c04f1aaa013469f856d0cbe3acc32e90dd1aa634ec2368545110920860278d55009a34fc35f8d5f05ea05441ea8135097e03dc32f8eb30d1219746938d531a8a0b641dccd3b056e151441042f5809a34fc0278d5517a22f3c1dc8151091a0f5425f909b00a60bd4178868f0ad63ef21dcc3b91a69164e1be83b08773013469f804f1aaa2f445e783b90922196417a81bf0b2607e40fe821704322f061ab836a8b27013c6aa8bcf17a2124432c84771ab2013469f800900b601742b590df1abe164c3408d45211a0ac41618d27177706ac38686f3021d164e02d805d00c22eea1dccd59009a34fc0278d5500b6017402f83b90abe15ac86f8d5f0b260b6c1788d450d02228618987a38e7a2f022c9cbcf17a242640268d3f009e355402d805d00c2017c4508d450d02223c09a8089029a349c0d5846d0e1e354c3d183750b2615041cc48a1829e423409a82a9020619621dccd59009a34fc0278d5517a22f3c3e78d5321c60ee476b86bf1a76156c6af8545110a228425088da87730bd432c837d0771438e87286bf21c6053c34a50e585e21a42871c1350d7e00bc34a90e1843207e286fc56b0d193c260a68f08a1bb076c16c82210ae13f5e2bb8fd70add436e2ff83930ab94366303824ea1af03ac1b450d581ce03ac20c43918bf211141c884188343014c02881a089df0fbc27784dea1a70e2485f50d187de136a803c4cf09d6401a322cf690c8719142e48642a19f17e4223863aa19b196c79e50cb9e1e134a864c02f03e9160e10685828a23144476f472d81ae0a1c0548aa90e59431e2cb861b0c7543162578534a1873f9c1ca8375092943063d58798a17f151c20090bd8ede1eb275cc5131d7142ee1ee839ca173166434950b7854a196285ac57921670a1431850b1836e07d2857c1d90c0209223d3c7a70f8542b61f08458a157161c2a350a98552045c16950a784a209340e88235006942961a286a0a007180480150a38b5e193c04641018202040c3428658a14309740f1509f819e068a84ec2b70395426e09a90998206040432c46ef874a1d6437750978c4609ea84ac5c90bae106220fc5770b69105e20f85cf082d1c5606e87150879424e087830d0df31d0437c50918aca0792847c0dd178142360a7821905e20cd2845c6fd023d18de06a8037009603c436a46358c6e18d42f250899f1a1292843c2c70235421629586408d8f1d6438345898c421ac22c1c04d007606c42c181e50e2e1c6436385890399420e1c5874f8e9e1b92840c0eb08b541fe07484589fe313d47f8507d8b92175c20d4f778c5a3ab22c1c03b0b0615ec7bb507b8116020c22c507982ea093a793c5eb1e4d41de1e186d2a0eb188c0f98570a0e7173c2f18248a0e3181433186a8a0df102420885e4a0db082c01d804b027a1eda835c551073104160828658a0d306ec0ed50678a5612ea832c54f03b5418e0879061801a02a282fc48d1fb90bae17586588dc71c84371505d8e3a1b7c054505b81e6044282cc12f0069415e24983b0a0ab1bfc3798110a0a70034055505181e2044437886fd0f75413e38b8718a09b1c8437c504b85c606c40f3504986ea1f3c2cc8398a08f024482346e995521ba2823c0c10dd22aa4055504588ae0cf2821c65505f941063d08749067940fe10e81da9e4f3c9c34f4f55808a3d5281ec551073940ee27d8fe2a0732b842748b30a06f2fbc2a3503581ea047a6e6c0d1019e3732819c099018134c606e80d31a6135a601c803d007635a2818c3cb19b140be6648c6f0aca33923aac46b0221165636887550b2940b623084968f9f0f443e7502b8362072a814c10f0de61bfa15ec7350579409e10687b6a01f17c4807502587d2101a811c1f306013a2e06c84411d1602aa80ac65f2029408630286aaa03f07142a4501d868a3e6a80dc32306cd0d7e312835ea033198c3555017855607da80ac31d0d21404e118824ca0230354057500f8712152a806c1d905ad3f163328fc4a01712b48024fdf8cba3f7a804c65d1fd1401e2f98fc2a00b197c1968690a00707642ab50018172181c7ffc231051e09327fec3cd1ff703747fccf5103453fde2f1824c9feb07647f9c6010ab93fc61f78fe29fdf0fbc27a84e09fdb17bc34f4feb83a20922678c3ef19e13fa62cc868c9fcf0de41ca4fe58c423ae27f1c6070172106a7f0c32d0d1d1dee3b1877a9fbf1664795c56f0aea17243118f2b1fbe07d213fc0e504fd3f7e0db85569fbb0dd41d84fdb871211c4200876d0f093efe2508fca89f313e47df4fd9896a16843464ddf9bc2377c2128d349faf086c0fa4fd587163f4e3a7806e9fa317f433086a89f9f0f541eb868c9f9b378c6ef847f1b1d3f2e1c487e49bb7196c6ed4fc9844e16d27e3c2070da51cc66f68de30d023742145c6d10e62))) (q (q (ReplayFast.packedGroup 6 0x1b4a31fc5fb0c7d1b7636e8ef48dcf1c2c00686e6a37711bc77d51b98b92176412451b781ca0322765c2251d9546d6206916aa3670a9c01a51b181ca114a2b6c5f307d213ac200438b8ada0e2a8d7c3e7080146b67928632a3570a9416851a98cb613e28d3c64b0d213e8e24d8fa3092946961e983b2a3473e3c37e80c10503003408f42798502176413c4a998a36148454c51a18fd61ad28cfc7dd0f56152a779c3171de5467632682faa3370c8c17d51998bd642928cbc51f0d7545361e2837108464532083c7b70f1e129a082c107020946561fe91938122033405551918bfe155a8c7c37122c1078e0d881e2a31b00f41e287b6a317008c00d815507be023277ccef9015546261ea808ca277026489d5145827645128c3c68901f946161fb9162a307013c7fc518187ee02aa8bec03122f945fe049916484a30fdc1ca4247848e1744128517d891a0ec28bdc6c7075115b62b684a4a2f3055c3458334a2ef0f5c1d9517587ba0e628b9c3d3076145c608981daa2df055c34583e3097d45b61eb83b0a2d70dd41e88394a2d31034229516787b612ea8b2c0d907f602aa8b1c0930155453e0a0914ea2c30efc1d2515f827645766358120a2b7089c0464741823e0c4c3a08704a2b3024406680c0a2af16942fa863ca2ab1bcc8a8515387aa0ec28a8c70d0359453e0788efaa29b120c1d2514b84423b6a8a4caa90ea641de1ff838b002202aa831c04f20ed06ee0dd82ae85930b2416086589dc32aa483146f982860ad477086f90229451e1ff80aaa28b012c7fc514386ee0e5a7eac04f06e23f52165c11b05860b2c32c505b8282416a8a0c3df02a2122c25d513f88520302835c3dd20d544f612e80bea27710940604f9385ee3bfa36ac0390da93e1e1b88565074d2ec61bc839a84db09b47c98bb084db3e1c5d8426384c609b42f246e388fe0482056c0ad0dc640aa89cc0f3056e043a89bc087011215ac2dc51358e820c32899c03b027e012c1e79026a26304ec07a8c6b023d3b260428ec8a25f08040d881cea25b089c10f8556a0a304e4828512b8eca1edc00283a4a253116422985f908393bee0d28efb02213f761e88fdc9d9703ac7655127807a0f1c3db512587b2102c1ca5123813202fa890c47f18253ba6774826505f607e288fc09f1e5933061c48cc0a22b177488a511d863a205a88dc05300aa410a88cc1631e592f865f08c4b19220ae45ef5117819e2f2288ac24f207e0932889cbd7028a30fa888c6050c921aaa575c58115d5443e1fd80d9015d443615a8143021d442609c80f1023d439e29d910921ce0e24542910b8af62a02884c5870afa29fc1c48af2a1f314e429d89b3936626dc2c089b4997f32fc66083c519b133a687c8ce918b5441e15c902aa20b05240a08be8a207177487f86530caa14e429d853f0c92015477481f905b23cb416982f10211440637b8110a1ff010c01f824ea1fb035487dc093015140fe29c853f207d438e0aa84c2937b438c4de4be1a1f62f841598bd8a1f70ad415b8c4ca1f308341038c4898a300f401d8c50997f0f341e48cbe980f06c460350f781aa03745d450638de6418a87ac41307352aee55d8beca1e70b1c40b50f181360322877d0ef1916080c63b50ef8422081c62f50ed82ae0f5426150eb8e06048255dc53b17e22f9c5ee8bdb0c5a2f942118565157543a60798bfea1cf14e429d8af915eb2bbc2bd8af4949f294c527857d14994396090885d0949438e2bd89c0a1bf035404990dd9df202a240bc5390a7e205a84cd099169e161c5ac50998afa16045a85003827604827e7c04f009630127dec6530a7614f41d984989f2f33cc673868119413d3e2e284d29e0714e429f822103b5338e2f883891f2d3336661846d19cd30e661c846d187d303e29c853d07312f4620583d9072d0a6e14d82270c791a1e020868691b715ec45fcc5b17e20adc64f488f8a7214ec03b80750b6922160748452904719241f08822904f19247e7482187aa1a3240bc21f03b51d6e6668ce308fe303a343c0f9013a3cb22a9c5390a76022404385b48a9f147c59a454d81d611621dcc6652005002e025800b1a590e3e78184a485eb06fc15741138c023b0a02cc151091a04d2005c04d1a7e013c6aa82f500160bc46a280590cbe19940308d59071e0f5c1e88d5f0226354a1c7c6650cbe013469f804f1aaa0eb46a988211abe044e340875b111e34ec23682cd1a4d01860a8848d00bb0f5425f4059809a34fc00582f11a8a0bd40278d551e12349c02c8d5902a212341ea84bf1d6619743428d5305b20ee46af40599e12349c0268d3f00160bc46a282f5009e355402e846d1aa60f4402c405d809a34fc40b82b71a760b642a7865d1abe1a0444740599e12349c17a804f1aaa3acc1ba805d0759002e17a804f1aaa01642468d59071e209c693800b1aa63acc1ba83ad0cca01762a685531abd002e4138d27009e355402c848d1ab211dc17a804d1a7e11b402e88170016150416c8d3b0a8a0adc6af8d450d0e423202ec46d08ee002402e80610562044c37d877f0949209e1c7804f1aaa01642468d5905ea013469f8f09059a0b2c32f86651a7635141d68d530eb6357c410c21b1e9d1d6e340854511b50eb61ba8398871f013c6aa8059091a3564249847705ea013469f83ad07ae0f4c1e88ed71abe354c69d85450016) (ReplayFast.packedGroup 6 0x44c2933c3eb24cd4b1e28f92c6a59b0d848cb52cb8a421aea78acf9d09d23c5254cc50316063e7454c52c9852208c47a252c786c21ac2962c3d907394b0e1b085210d614b0690e8fd6a57f490c20e52bd854a046418d82d2a57718842b751af87b60e720b6c16d235d4ae63088632a5430114021855ca4e30d840998521033d0686278851509ba195c950835d034249c417c52b782a6046a309c61307d61e8295ac7830fa60e2433e84709ea306940268f50a567036c1088ff8a5633c3c7f652af89da13a453452ad8bb61962955c16509e214540cd8f0902f54aa63a88658a1bf052486f46db8d821b6a953c5051f3942d60f790b4a54b197c18e8692a54715141c652a1807e01040bc529f896e12b409a529d89d2134a94dc3cd0da54a6632584e0a52f0e248d752958c321e82949c57920e94a4602a80570aed4a3e94487fea51b022c0fb528b87d2101290cc38324314a263008558a50f0304942cf9103493be604980d51df14a0e079810ea50303cc93fc14117751dde28787230eed070e15581c29f3300c40198f98a4fb10d48d74f239e46152a93dc5ed07d20e2493a923d0f6a1e140ac876908ea409493cc10b24ef029c0bb527587120fa427385ed0f561db43d087d30c561002939c3f507e61d4401a81d105a149c60f69200a4df0d74811526d822e0b3a7a6c19d033603147a650bda17a4092935c1650a2a1372934c45d0cb1499e30987b4a04b139c812512d8cca1e741dc81d9201a3f1489683dd048e02d477652658a323afa156c2ad0069498e3079256a4c317141a04683a15611a4341525f871242aa0bfc4e702fd49761cc8416a4b707cc17c520da0ea4834757525981ba457a92bc4350c5d05fe2f483e90712488c85581590f5a1dbc3c3840708ea029c085817e89df14540b284eea4ab1d34916520b8ae2482c2bb525389f64812928c579077147ee15391faa49f08a43d0524d81f2046a925c3db072948b6273922ca11f1b4c8475249816205f2923c119246d49161f584d2a47b139c1f4923ca3f708cc8fd52438b9e178c1275241808600fc123523f87ba0e52806c665201948ae273922aa47b3c6c916523b83a2093a91cc16f058e091a91bc4fb1e9702e40c04b7f8c1e3d2a5bacb8916ea15f45bf52358b0e2e0a6bec46f1af948ae1c4922b245948ce2a28630a463156c5be522f8f561db47d7522d87d2134a911c4e724451e9e3d38630a45743042a552298b92489e2eb841486ef0ddc1cd522587b60e62911c5e90b0e0e241f485472182134a910c3770729155e32e85991fbe155c2ad83d106ea17fc1ca521f82aa046a90ec057075e00d290dc57b170d48662198416a12f07cc84b52178b022dc2233c05300a2067a1bfc37f08cd48565a58ac70a0a2cb2909cb43164a141455f5211882e106c0228f30a41f199c3388acea41b089c905c3d70b75482614f92078bf619027f5c2331fd542d6311827b216a15c2902c0b902f9070e11b81ed0385480e2f78548a40314548ffc4f109bf47fc0b584dd09be11941fa8034a3ff118c1f984daa3fb0fbc05c8607083947ee0e881c2889314ec4448f2c8887112422151f987e60fd40b58035022e05ea8fbd1f70cae136a8fbc4df09b6192c23182d103a205aa8fac2310bf617928f9c6110c2e2bea8f8c6af23df172435c51ed82ca138a45cc44d117147ae8528f5d203947a61ab836895d7161c57550a38b5a428a8ddc14123750e2e1e3838a9fab0ef47ea40ad840202b2165c153059544ae027912aa207172c8814efb82823bea849c14321251dce2f687729e230fa478851c9829647228dec3cf2379457e07a915ea29303548a451e78276069231bc13b0c6d47960a3909e9dfb00e477e51cf82a2473a8d5c317235544e60a19138a277034c89d513f81a644fa7c3c3c91f0d1b8e09f86e2a20f080488351e38276437a14dc5fb0535477e0a08110a08f03348235091840e424284ec20b2139431628c90c4a0930f7482445bf89d216fa8dfc3db097d46ce11091bea0cb088483251418a5245028bcc22722f140ae100902a87230fb41c850ab8bd242aa88ac5cb2229421e0a99086a18f17d4863505787a6415a6e6c0d31b9934c606f8d308f7704e43dd4265842e0992858c2152161002e024800a875b0f441d650f181c243c27fac3db181d1e763328ff48bab17342ea456987a215a23a8c2a92365059e05c853907de1e7420e85e502ce05a41c98750a0270a4480947e190521f8435150db8cca07643d890db046a08cc01a82a9022e0b5a268c50909a147763348ae09e7b3cf457385eb15c6477c56f85e7053e4774574861d0c7a165c57086750f722b2a8eecf3d23ba2b9a79ed1df1e7a2b7a8efc5e70be217bc5258ae709fe1aba3a6c74d06813cf62f386610d523cf457185ed09fe292a8eec5ef15be17ac57191dd13de477c3338ae4a3c30a9418b8fc4a3bf169432e8892a3bb0b6c8edc67313dd47662908588a3af0f8c26151d58cee2b827b5c2231ed5474e3118572a3a30f8431c82250b75473e1788487026946461ca9191073147361ef84be8f5f1d4c3d751cb87a60eda8e4c6810625471e045808903ea00bc09a51c5809604fc36941cd840e15140d881cca38719742ab474f80da0194057874f07194706256849aa07b0f7481e51bf8aa2076a3aac0f3028a1d528dec2130296)) (q (ReplayFast.packedGroup 6 0x1f9a0dec217037a09840fa4c078402301a9c0c091017d4dfe8c3811aa6fb196c354537b834a304488453799c7235bc2368e32a6ef1f4c1c490bca6eb141475e5373a4062fbc7f653718a0a401a961c3e90f411e4629c8790a5470f2495151c984264722935c4f124d5473e1a892c28207040c8e7536f8af215f42b78b86a6670a3c999536d8bf218f29b5c57d16ed4b5696a80e3033d4da628d8358a66b0db432083292669433e1638176a0b30a7c82c507d888e106c20b907d07da45d486741e983d24c8a14dc29f05354d8629993211ec702249b0461d8c3a3d8a9b3c35b0d714d961ad8f609fdf192c7e0c1651fdd2c362238fc089ff13fc58653638c1e2b228d9c5fd254141667a285d92365059e920869b09ea059a0b4c1651dee0fcc2eb85e30b9e147422e8169053e43fc82c8fb71fd60d5c984803482db0f9c0b65361810211529afc34912294d761ad8cc4a6b70d6c8ec53598172091a9abc35b25954d5628b935386b61aea9a8c4fd0d5d43168628642a69f10cc29a534d82ca06625bfc5ed16fd4d2e0ac9252a6930dd41cb53478bf631ea9a2c0d51ff14d0e06d87130519439609f90e4a6831c3c0d35227888e489a99dc44709f6489e29985370a32489c99d84bea5d3185c11587a08e8f4ba43a3533f89fa47f299ec4fd16194cee0ab815506ce4ce60c6817aa44f17e422383e307b6489c867533780a604a445c532989e23b7c9945335865622e2999c23104914cc61e786d2a65f0a5c5e0532d86ae09ea995c35703354ca6278851502ca4c84298932782aa05ea992c5cf0bae18f2991c6230ae14c8629891cd0a65090611d82410bc94c7e1b68eff06cd4c7607c921ea637111c32153198c36433a98bc28f23d1431628c90c50a6a12ac7b4531586060db2989c4fb088e14ca988c29723d14c3e7848198a61b06640cd835721e141ce2e785e321fe175c14790731f6e07448fc530b82c6031c0ce530982c204bc0cd43f181660fc420d4a198bfe3cc450c8034835302040d4530782ca05ea982c14d02694c0e2788edea5df13c40b2851525dd28661c9841482ff28641ad817ea60308ac97c52ff8c4615ba93cc02324f14bf638581a6a3db0a7c7a285d923d94bee2fd863ca36717e414f91ed236618f297cc33d1eba1a922cbc61b0b2d47b62fd829f0c7a48241f091ed06d94bae27b91fd8c0a1aba0b3d2eb02cd46ce14f84f501723d148fe87b3046646ca974c73505754166920816508ba147477b81690bc60fcc839824d03a243c40cc805320b14b9627a9204a5bf48742bb527b8bd61a7a93cc073023548f61118eeca3db0cac1948f69011a112c32050b580a601440cb42bd857a1f6a58bc28f162d3cae761916b1e551f5e27f91f08537087c8dc829a835304a496a417f82fe19b43eb41a7834e018c0d44237846e42d27dfc14f0269165e2fa85969e9f08ac97b4b17846242ba54cc5d723d92866336817f0cd2199c50c8f611441254e7a783428faf199c51047918a7616c467944f3852e1f5a0bfc66702fd125e1a98f2088e70d4c78a44318a1228fa0bfca9912a60d4c78a8b6502fe13dc0b28ebf1fa213cc0bd8b1716ae29d408584a124be0e243d6878708e505fe4a992e512a62ce454c83531e2a2d94099817f09fe29d42f6849712b608ac30884310d07056491e443187d2065c0cd80bb0a061f3455a8799086a10c2301c15924f1125e4a98353258619a45af417f92a62a641a98f1516ca3f445ab849702fe29d224bc95315320d4c78a8b651fa22d5c2f48587026619ec97486030d52192c3268f210606125c2818ab50c1e0fac2e386d90d961d7c3c886831d792c362fb86ae96070a9418b82f892a72a641aa92e106be1ae435d8f611da247c4304850309ca13dc27f92cb16064be44a9822b161a4b7c7df85ed0f9a2ab494a8798961b2c3493d8a5892a7254c4938fbf12854be65a88a6f1f7e2c42581cb310cea2c0a11cc2390505165e2cb863ca5ef18641f387b4a52b0fac94a4f15853e0da213cc29704f12a6678a8a990cce2daa97acc1102494bce1a990eca5e317641264f1586a63c52868c4f521a13c563338f14a5df05f4878819c82d305a41fa84e29e2b2a649728f151d7f14740b28ebea5db17ec12652eb8bb23d12974c22b25cf40044ad4f159e2a199c54c92e58cd62c5a971cb390ce22c0a876c31706cd3c561a98a991e2a04cc779819b02b24b8c876866713620d1435187d51e82115c930929c9e2b2a6428181331de6199c4d883451e294b8e27490ed8cce2ce224bc49721da1272938cf0902ed2a669668a98961f13d48fe4a9986aa2a623f0c3450fc12a6693892e1153249c458752c384620a3c84b5271a58614840998ed30b92176493892d521e2038c1264a998b124b9497384e9153217ac97152e78cd62c52972c66b16054b8e3358b1095331a7c3ea8f4115314b861aa8cc4956729cc559843516c54b6696c8980a5bf19d453642ad89da3c5a155c2ab05593b7e0b28edea5bb398c73586811c814b6e2f183f307ea43fc01a52d9935610d44c54edf8a3a3b7a587c66b0cd22c3a927c04300820b5a7d7c76d0f5617c49278fae9d8f0d747634a998cd62a62969c61725a54b5e274869ea5ab067c0cd809f01913c5659c8f1515694b4e30a89328fc31f847cd52d19cc639642368d78a3eb187c8fa52cf819e) (ReplayFast.packedGroup 6 0x125c33193c70bde3ae41ad85890a06146c28f8a3b04da3ccc5244eb9a78e3ae424b85ef02d23f9428185211e4219ac51e4eb982d205fc31081691d7219b49e289d0a78f05a4331866d13b64f161aa8f60a78319b44f153b389d23fb2498c9410a1624c29d7d25f17de0ab292bc66d13dd44d62c392568e0b44d4382533b8cda284a913c61b241148363368a30a1a3059427284dd0a2a05fa78fc66d13e92c863318ae695e705fc0b44a238cce05a232fc147275d185618b836c89b73c7c35a41698cbe4f040b48a2316d105a60b4865f09b62ac432f816909b619cc50e861512ae2bcc446c66f16b518564468b210c2a3ebe1a686b49643197c0b484db0c96140c28490d11669136e26d865f267505a632f8a2302d22cd432f8a2309b617ec24b920d15ca29c42768af595620fa430a87bd1f5e1e620b4c4db0cbe288c0b486711625288e26d82c98cca197c32586490c8e17ec14f924106da0b24194832b24b646e445c844d0c7a4a442db488d8fce1b2490684970cbe3fb44468ae51192231c9df82ad16422cd2446d20d092e1f9c3648fed111a288c90687e70d920ab424b8fed09ca136c32f8af5244e299a511c4db0cbe192c3248647053e288c9d9488da41a136c32f84e92772224444691ec8b871ad42e1833c82db0e240b653c384564a529e0d35d09b54efe2748ae4a77313a42758a52a66b17ec99a53b38bf622444469335853e4cd27cecf9d09d23f0a906c65f0cc6136c9068b8f0c3a2d9a9d0c5b70c854e0e1c484e708e9496e2fd91b90c8140a6078813920514836331865f0c9a19cc51a93a70ce22caa85ec5091e7d2a561c490bd201d254e18a871f0e7d180e278853289b7197c26d895315b2192c9358ae489b7136c4a9865f154e136c4a9865f0c062a54285920d160d136e26d865f15ea2ac226dca9524b6140c32f864b2706136c9d084f116c14e86325849716da434432f864b27414e0e32f864b07de4e0c9d0d26b14e14e0e24b925b0cbe192c5b6926b16c1496e4a9865f0cc6192c5a4926b16cd2a5632f925b0cc62d9c9d0925b0cbe2a5415688c9118e2c869de8a70952b180c54a860d0cbe1f54758866f0d6a19cc33893831642280c32f8af3069a251a9c1c603152a19cc9d0865f24b6125c9c193b316da2ac29d9c65f0c9a4e9c4ec53838c964e0a9d0d25b12a6197c59a525b92a6197c57a860324b619c4583520582b2481292dcaf512a6180c32f920d8ce62844779c64d274d2db62f484ed07122db41564a95952a197c4a98af516892a5632f8b6092a7180c32f8a9512a61424558495392a6197c54a8ae492a7254c24b85ef1e4248324a9ca950cbe198c5b344cd899a254a54ac603092e197c3318ef315fa22444468a950bde3cd479b84e514a6181c91b80b9248e0b34921841b2772091a779c603092e3bcc2f784e91e6a4836301865f0c9a19c454f93a7212f19cc4f34ef38c06197c3318b89158a125c2f4865f0cc63bca81dc67314693bce1f585090c1e425c3e68a891de61e8481d87e9068e3cfa84bc7990f424ba411489650ce619bc1ab828f146a425c5c14f298c1a1ad2790c4e91e652db6794927c967b13b43e98bef0d492bbe332865f06ba483492d4a9989d24a543ee8fec8c07197c3318603171e27c45b346038cbe2a6430189f115ca197c4f88b3516c227c432f8ab109d2125c7f687dd0bde197c1f5860f1e661e8428183590456255a301ca99092e17bc32f8b4b15fe13a47f687dd0fb61db43c18aef15160e249db90250c0611d2577c65f15322d2c57f84e9092e3fb43ea8f41158e49149a58b689533197c54c8af516d12a66325835b0a3e2a643584ab786b6465a511c36d059246e24f8c35b2749125e32f866513e22bbc9d0864d1446289c5b68b7b062e4b845b985eb092e2adc58c8f21167a4b3627493b29e43197c33289f11446289c5b692cd16f52db64f8865f0cca288c51383170c9a19c41a98f211631288e32f866513e219cc33b867916f62db49ad8b1893e3288c33289f1144619949df866715e14efe511866527462b7a9dec4f501723fc458783d903020b3408c8c89048d27c633689f0a777147c1ac4a238cce288a9d8c159276d2bce18b835124b5288e5118af31fca05fc28d8af38cca4ec4579520ba162075490553b186a64ec29dcc29908854ede9168f0f9e1e0ab292dc64d24b54ed6115895ca767141479953b18cca4eca511c665144619a49d853b3a1da2bca9d8c66716e14ebe3d1830c9447288c28d817e9447199435d83550cd2288a9d6c4fb017241f6303907ca757189435c4a238cda288a9d4c48b09714e9e18b8496a74b146c35d53a38a364e329d0c6650cbe198c5bc93a306a64e829d1c6650cbe198c5bc90ed274319b4514503b8c1a14241f586710f422cac3cc84d50ce605649328a349de708ac800896495eb192c9354af38cda28aa098c60f0c2224da095d2af09d219ac58588bd117619a43368b43142a2c0c77981f103d604ac09884431e6240ea576caed15f215f45794aeb95d62bd29cfc5810af62de29cec29f2737169432153998f9a4304807539787062c3a9cac3d507694e4e14f8f44a5db0a7c9765391884a36aa8adc3e122b54e3e27b86aea71b0d8435d538b8a0a1e4a9c4c3230d214e1e093832105f533c628a8cf0a70b17dc35453838a3a4342130c6b50b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x26b42fd829f1fd602f446488c7062e47848d592bd15ca42a45a981c503aa171c538939301723cc42ec90a707220234225863f1fe210642bc8b3507060c6a2e3c2ad17de403a2d9cb690b8e0d341a589570b6628722e3cb690eea08ac4ab866f0ee5132e5b48673143a17ac26589ad068a3e9c4ab85b3a39e2232265cb690ce64bcc50e44738fae2874239867316d111ce3eb8a1d0b662d9c3e78345135a11cc5b085eb0e961f7c46488c714761f2459a890514e240043d890db12ae08a45a986110f523fb426585c6920b16cc5b387df12091f2651d85b316ce1f7c51185b316ce11cc5b085eb0f9240047f8935912ae10cc14292b894771f5c2d98b670f9e0d144d6847316c217ac3ef87ad038a07645a985490af62d6c310920b2002288e5388905855a2b923ebc5b316ce1f3c1a289ad017a11cc5b085eb0fbe1eb48d591e115ca07145a982ad2766152c538939716691f3e3e789570b662d9c2398b610fbe3e848cc8b53162e26b23e7c5b316ce11cc5b0874b0fbe3e2c50e8fa123322d4c8f089ac8ee719cc5ad91cf143916ce2d98b690c0a47f45728ee71da2139427b8a7116a62bd459a45b388e62d847738a710bda3b4c2d98957045618442e346d98bd61a822d9c3e7156111ce239935d16d111ce239854f8ce6287219bc9ad1e2a2d842a78f6116b64b2c5898ab107460cdc72d85b30f9e472c1db8e5d07ae10d47358a710af618b43038b531c5e106411f8558866f4b2c5898f6116b61b6455883a30a060d1419b8b670ee61f5c538454f935a153c4828b6723e233147688f6116c22d4c2d88b5b0af6394470c82d90c0a37f415c86b91b02176483c4905935a0d14729454f83ba24144ab822b1e2a2d844d686bb1562288c5b3901d0bd61d2494a854e94473d845ad81dd120a255c0f08a1d0d72172435d85031e2a2d844d686ab1da219345a985b1060215ec7848e511b020ae49758a2316691d1e80e83450e8d2416118890487270e4c20e4a239dce2b949cc8a7089a30fac26849058c4a3ada04ec09d00691f6634d92688db30d1c35d4663817a010c02082d4892f0a949d342c98c0244b20b4cd7508de395205ec0bd02d20b240bf42cd809a301a05ec0bd059a0b2457140bda6ba02f2166c2cd20021b62166c2c90db202f433182cd277609b2166c2c914960b340b484970bde3fb43ee879f120a2a4236cc2cd02d20b2424b87d90db22a42440c607257d1b6630785870bde2b5449d83eb14464f0c1158ebb0db2292c3ee87c30ebe3fb405c862f2156139490c47d98fb20b24441888127791f6624b8169059a0b243ec8a4b144717bc390893a8fb30b2454847219e9e1f0448242cd96420b264f880bc825703a476e40bd944604ac574812b14460b2452b9001127e125c05e86631602226c44b93bd15ba1c848f98afb017217bc54b923707d60b3411587b5048e1f0485947219136225c8f642c98fb20b2439047d9944604ac57484971446198c0958b010bde05a457d87d909ca3fb43ee879f152e241630791348fb3288c331812b160205a457d84970bde2a5c30791350f861f043648f1709d62b747a7893f20e61f643358ad28ee3186c7eb43778bf6404a18dc5ef206e4eca095c16902fe0b2451181690256100c579849702d20c6c9d7812b1446192c1bb8eb927661dc21bbc497063605a457993af0256288c32587d51e8219b44ee8cf113d628541f584e92696134a095c49706360ddc05e8a2302d23bcc594812b0fba1e7c482894915de19a459249058bde184431882850c2904ae24b816906364ebc511864b1d720c6c0b4812b02fd0c6e1bb8a2302d2198c326831b165d1dc6678842f8cda28521bbc66b02d104ae3258cf1144605a424b8fed06a604aa05ec169092e161c5118771017a10bc5438afb120a2d1c561837702fd1dc6511849702d202f43b8842f1e6628ec4828fef0bde13ac7f687dd26224f0c49f4fef892e10bc0b48a23017a1dc47998a3b120a2a5a7b2c6f70dc202a2799c57d15062bdc482c4e7055a1f743ed87ab25691dc624b81690afa288c3b88b5f092e05a42be8a230ee22afc05e849702d215f4511842f0ee22a0c57b837716851dc630d85790e5717ec7c1442f885e1c8651181690ccb05fc574442f8af210bc98c842f02d2288c24b85870af219944b1822b144605a424b85870af22bec33289631fde2d1c05e85ef15322b0a332d0750805163671985451be910be7f780bd092e05a42be85870af2288c5c08b4311da23bc57b844709d24ac455f92a7218a2c92201c66d146502f60b48a230cc62c0405e817e86374e9c12f40bd8cc605a424b858714462e342be8b87017a489a12fc66d147102f6511866302d2125c2c38b8d088e2a3456483e716020e242f884330af215f45c38c970c36241c48585fb268e18f41428217117202f494b840309ca029c08c8180817b04dc3318a2312d218641f38169092e161c5c685790afa2e1c64b81dd0cca0e7c58089051212163c2c682b10c9a1dac3b4875f0e561dc4807842f017a1b4439081cb035e06cc0fa825f024e0c6c1a382fa8ccb15f42c38b8d170e186c9b7437789da125c2f78fed0fba1db494b849707120fdc332864b086613c4746837707360e747b2853694930b6c8584a3b82d2288c51d866d13ba19349d38a489d734ecc7f690d114d129263358a5e9477) (ReplayFast.packedGroup 6 0xcb45a986490b961aac37c83451961095663c82551975236e0f088da9bfb14e429d895f12c615ec4ae4d75970a28dc0f08966987735d461d4d8195f214e429d84d126d62e026bbcd77079e0f3466a4d77a06233925e8c5390a7a2f426bacc310aca310a660ccc119e533c62f7919f1fd9333629d853f21c1330663c856519a132ae42588ef03c2203a37cc5390a761be261ccc3917ad319e6798cc30a8a3172628cbf321d230b2626d0e9183d077e0ef8c67162f0cb4781888f8bba172c12441df962e223c59082270aa63d54633832d1e06314429c853b1f920f841dd868b0cf60e5c29f81f90b9619241b186ab03be3194631828f168a4d7c1a28f94968b28e41a2897883bf19242e586ab072e14ec02681df145e28e44bc8345189a08045a241df8c92172c3558cc103be32aa660c53b170e26fc1a28ca5051e0d244af4cab8c92172c35581e119560a3c4b44cab83c232ac1478cbd868a2452655c04d16892c5e633868b0b962c5c65583330546428a655c6530a76014c02b88ef093221f47ad88ae962f319c2d6868b0a760e5c29f822703f22c5c65e8cab072e14ec029884b11de203c7de81e1115e31bc5fd847f18d132ae63383331956174c2e58641089e428a65eccab0ba6172c6338641089e17747db8333214532ae65585d3197a177429d83970a7e089c0fc8eb6997b14ec1cb853f044e07e46558cbc84ab09546464cbd872e14ec5af895b144207841a48c649957319c2ee85cb065a0d8c781824898cf14ec29c85b1044e27042e99208980f27743368a8a97fb0f8c5b04b8b844e27025b0c22508950e5e5b083971716205c2ee85cb1e312e2e18b8b609713174c2e5864095df14e429e8c0f073613ec5774b3d8bde2cf25bdcccd17e51dce3b98b6a96e7095c6184b69843607da589c53b0a7e2c4a5b0c3970caa14ec29f835305f20dac589c2a1052e07da51dc6490d210a3610780db0519288e29d853d091a0ed246dcc490a8a319a45fc6550a7614fc17d826520851be690d8b7c883f195433185dd0b96192455b4397872e0c8c29d85390b622c4a1cbca3b05b6446c20f8b611446236c5b48c9f17e20e5c45f8c5b0416424c07780f31e5a058c61543978bba14e429f853d207e076c645808b195e3d1437c82b5072e261c66089b896d328ec511864911262be25a9c5390a762d4a46dc5390a76010c41788e311b623b2511c53b0a7216c432a8a2319792d9e15b909296c3195432482d2962728ec324889316252d6e1058ff88ee72ff459c40b38bb6172c059441f883e1954784835305f5107e51d8b130c92195416881190ba614e4449869114462c84110877307c6107a0b5c53f0a7a05aa305c6110c16257a5a9c9b90af626fa5a2cca9195630dc06e81490cea041a59ac34505752c9610d8f3a964314e429d8085010616d258bc53b0a7a45da589c79115f314ec57c416b82d63d6257ccaf90b0e15ec5c24af98a7214ec90b8b7a95eb2b4c54b850515b92bce07b8fba95df176c29c85cb0a7a0f6420d839a947714e42ee85cb0a7e28ec1b6831f062e2b960ed8248956f0934558d0a901623cb251dcab10a722ddc29d8b810c920a3c55b836314752b062be8790956f2ac429c8b770a762e0432a911105322e3479d82f916060c8c4e184d1068a15f46574ab18a7614e42d883230a7614e42d8864906da2a1634883e319a529c607f911e94771a3c268857d19e5288e29c853b0c9216c410d869107c616d250ec3df08b11996332831a93830f8422549ad8282068a4b0c3df1ed9255e2f58f34920b05fc18d48f3806607c41d942bd857a1a92478c5ad0b5e0232464c64b0d99231e22a852b270922360288053269921ce6ab887188563a523ebcea11d3210946ae47cf80e601dc25d47c980e601dc25f47a98c424a423bac59d0add1dce021914a8e970f548be80588d9b014c02b849c8d6321cc43880348d5f0ff421490468a9f015c8c444e39cae35dc2368e5e89531e3425444d1863613444f88b8a89a30c6c99f8b8909de2d1447988f109c6270435886cd12c21abc542854f21b62b045b983eb09a217bc97487988d5f4cfc5c484ef0d5e2d12366d33f171213bc5a290010d5e2a12271d33f171213bc5a283450d9a13ac542900109c6494c4b08ac102b208ac1f58509067d1b3699f8b89068a13bc5a286a30faa3d043de8ac08d6313bc5a284e915f11abe79b8ac08c7f13ac78b44ef89e2145427745e78cae16ce1a9938689df13bc76f93608a9f056405c817d09ef13ec18d44e3869a40044b0447387a60ed21fac0bd0d36176c1fa92a8866f1a6c95684e286370cdc59a816508e62d9c55b831a88e713dc9c785cf25321ab219bc54f16d20cdc5b384730d9647f427287bd1561153e19b8b670c0a2ac42a793571625153e19b8b6708e61b2c9ba84e50d5d02ce059841c899717bc3cd8fa0866f132c18d835b066d0d063668340899711cc36588c9118e2ac42658a7121b60c6c5a993bf0bde4dd42a78b128997132c18d454f86b640044ab822b0a4247643588cc515622d6c2ec8b610af6499c3d887a5203d132e27585f315623b4c4ab8f4f1e85112e29d85390b6d0e462f984eb25150c6e18d85ef16a617cc53885e709962d845b488c9053e0e444d692c902ce255c59a834d277e1f821c8c8c9118e436a18dcb6909962d842d9854f068a)) (q (ReplayFast.packedGroup 6 0x14e487983ad19d205c466682f105da30ac8798ce9199a0bc403281ff041a314c5fc915f18350bb6672820d18ad00066738cc300020fdc65e406f851e43c2000ccc317862f4462285390a7a1a4c5e18cc317a235dc0fc82ed00022b946228149060601bc1cd8c4b176a1b3c554916309ee2f940b88c2489ef2f4427b8171185913de5f38bd5084a108c5dc818b17d90e6e27b8cc280df2f0c6618bd11aee07e41768ae5188a052401c8f3280032b9462281490606330c5e880450a7214f4607839b00ee104c87b8c4b0d9e01bc5548767087a331c5d49163184e02ac8c98001179211fc5388c08989700e401d80371e762e4a572cf191b023f3a349d0f521ed1a066618bc309ef14e429e90f483f3330c5e185390a7a07e464a84f721ea2eca27bccc3178607e464a86490d2614e429e839b08262eac5d0868109ed07e62ee86550a72172c29d853f03fe07e41088213041a081c63e8c4b18c2076c1cb805515822b9477441f983fe14e429d853f193e083c102820b191631dc62d805503f22b040ed8397117e2b960b88ae4992b31147818cc317862f446bb8c95188a035401b8cc30a720eb48c18cce992b330c5e18bd11e8a311406a80371e0635dc65d918319293d1662280a70c921a4c7818cc317862f446bb8cbb1e8a1a04577831a9e8b33241098c4501aa330c02785390a7a0e6c7a1c3f70f950bb665d8cc284ff174c2ee853b0a7e08640fb81f91dc60bb4075827e98a714ec29f90f319d2314c0fc847f05e22fe279dcb9b21e62e826fec5390a76161c2c088d49703014c5c044a5879610f47b884a49787330c29c853d22ea330c6fe8bc29817052409d8c0a871f11fc1c74f339ff2311278cc04f009a31a2606cc0d19952f0e2e985cb0a6e3ee418d863b178633ca78bcf9706353c0e0a48c9b828e326a779c1ff1e7633a276ac0dd222d3aee570857d15bd3ae618d817f132530ae6158cd91826496475bcce52242333a4dec53b21f226f40fe85871375397e07a90e49caf0ac47844e55844e3bb24dec53b137a43e25b0c5d30a72172c29d85b116c21902728ccd9084a333a70cc161223137f61ec8c0e99a714e429d863919a536061788ccc9aeb14e429e9174981b338423f8c0c997b14e429e839a997714ec2b4475b8eb632ec23c847d180932ee664848318151ba637480a894470f545114caf8dfa4bf2652c0d522bd3246329849980a6015c24c4c7f81aa44c261bd03916b91aa62e586490d5130865e1831a98070f7c8714bc38a7214ec84c4b8181ee3cb2592cf8f25f9198e028866288e714ec29e847296272aa487d4af9894a05fc253409d8a7e14f401f809c9583085c1338f3a950b024c06b80a8938317c485f48ef812202a23d3c2b9021d1e8e29484ba8c1703349c044f381ba069220fc04d040e1b3a1cbc6550c920b4c81f430787762d8465f428781b61c4c143427d8ba6172c589827d164a18f213ec27d0b9631ec27982dd8436270213ec2970c9209543478fa9060d09561918ccc83fb15f42bd84d083bf14e413e825505ba14ec29f839703fa077c1a4841f150a2be414f8ac0883f0b742e985cb0af23e0c6fe42dd84fa0d1c16e8397083e17742e5828f049115fe02880550505107e2e985dd0a763b5c81f827a85bb15fc29d853f072e07f413e8255083e0b7416f8bfb00a61e9c3d18254883f23bc0e2827d04aa0d24305853b072e15fc29f81fd03be3184655841e91df077c32a864905a115fe13e834703be0e5c2e985dd0caa14ec324857f04f63b5c168457f83be0a5c477857f0f212d4e3188f250db12b0647785b0950b327c16e8c7684ab2b041cb827d068e14ec29f8a8503fa09544914a8583be09f41a383970ba617742e5864904f60c1c347863d150909f613e8af983be0db213ec27d1583077c5608af3853e23ba560c29f150b0e5c29d8a2f0a7228ac5608a3691df14e429d8649150a1a3a476c53b0a7e085c0fc4663808214fc29e809f01f200d22bfc1df0b9619242bc8c7b0d1e3602183c53b0a7e086c0fc427d8f4623b413e8ca503be324447786550c9215fc60183070cc60b4c07b818f1e5a30dc5e1808f028e02fe0679285017d0c1e183835712292b9632a86490cc60b44169823f15e515fe18381df19220e5c32a85390a7614fc324804b05c604f463181f903fa09cc76a8ed703fe086c5e18c7f05a232bc068882d13722d4c2bf828a860f0e5c29d853f060e318c1ab81fc860f077c648830705c6300c0c2818f184230dc5e18ab7819e4a1489148ef80a60154572427d84fa1e8c1cb85dd0b9614ec8888ab7051e092476b88ee956f32f44b4427d8f46077c32a864905a209f43d34ab197f6304c2b28c0491df174c2ee932c8f4f19240ef865505a207142ee85cb0c16093432a86630c922ac2305d1110a7214ec142828f053e25744b489631bfa17bc30587a684fb0e5c29d8ed70ba61774028880f051e09f23d3c7a7240523b629d9111170e1e8c4af88ed06ae3292476c53b11da23bc0ef85dd0b9619241a289bf051e2ada572cc0305c6318a3d1c1df06da19240ef87a30d1e1a441f1853b0a720a7c66947a384a60e5c29d87a30cda35d23d1c53b0a7e0e5c12981fd18f11be63d1831483bf077c67981df0ba617742e58ae50df20e5c29d829f170219dc5194ae58a7214fc31e8d8106620cb457246f995f2) (ReplayFast.packedGroup 6 0xe6e210839b08e601ec03c8019003a010c022807d00fe0ac43fc88110e4237e472c82b71c820cd497083550b763d847298e6b03ee151470b80c90ffe09746a547218ff20ac4210807b00fa1c82408c7f90562108403d804100fa35e4390c721066a0d5435c85c90bb243fa3fcc4210cb61aac3f5c5c926cd1c8640988108cc717a4390463189a219b441f4421869e2124466406380c6353c6a884231a990d3e1a788090cce18149a8831a869f198c0208043069e0d64422866d1ede23f21a7c6631056198c40a86310082010c210834f1ad510863fc864f069a198c47a897311be17a440d861704563e6c820904510521f043f586331e52108443b434f904a18c43fc866300860ad4408832306c621141a78dfe904b206c31880431be918c6318881b850a4902318c81b0cc601040218f750ff208ac331864f11ea206c4b988df0bd2010402288250f8218c42a28d8305723962412c7f90cc619cc4228323069a411415988109037198c40ac66711f9204e020804305660ad46b548118082010c6fb82b91ae11fe6239866310161fe4404c65b20411fe623987f88cc72094331860d0c0e17ac01f8043008a091c9218285083a10642728433235a49ea3fac3451f4d198e23986630fea1fca3fcc66710111fd641284730ff2199c40489730ffe2db43fa46638cc620942f5834d23d6204433986671f02210a408c6731021198e41285eb008200fc4098359069a47ac40a881d0cc605dc9d8881a902720942f5834d23d60d6440948258c9e20923bac61b0ee92096445864f10492e562848f9c904b2e543ea845708e62014339883f06b220945cec34d20392e565d182ad172a21649d98b9d116d2e8e33384d0974319b42684b9d808a2c3a327c5fb0c9d2e6e78787cc972f13a42f98fc30f992e5646b88590abb19742ae4663808200fc3314b938af202f47f0455d808601142ff855c8c6318343184b918bee4df24b9c043008a25ca424c4fd10912cee28390069563348474883fb1d4529c62f58f208d5b196c35649738cba3fca469cdc51bcd2126020803f03011e9e9b4831a8e4b212433689008d0f010c02285ff0d0d1b0e32b926e8d0f4a842ac865d0b71198e278816502f1198605e82a50fb111ce1479240873719848d94359817a0a94927428380aa01442f185d705050ce60728ef085ab039422a40a187a24d22016c0c9005a00ac05080a31dd64a341d9426ba13a413489c41e983d215a20efc0d32319073e2f890d280c7018c74284251d01018e21584291cfd016e622800f80ce000406a80cf1786003c87b8b9117a22b045d98b9d025e2e9c1b8856500c62e540ef8b9701ea016c0e783a90d8e400a0e7c12f174e11dc241847f175e2eac29483df02aa12ea02dc00f01aa018c5ca806721ee033c5c88bc315822e745e88bb3025e2e9c2b2805b00020dc402880cb0caa14ec3248b93039e11fc5d583df1ed60e5c5d082d5117e2e6c15b82e312e5077e000812f174e0dc4331818b17262ebc24181cfa2f61eea031c0d5001e2f0c87b8bd11766033c5c88ac1173a04bc5d3856500b60144538806280b7000429c853b0086016c4694063801e03540678b91172e2e8c19c818f1749016e2a28b9a801f2f0c06e803f047e003c76a8c5500a2026c5608ca918da016c0e78c2700c62e045f382b91df9073e11f8c550d0e441c5f3406381ba003c6048caf01ba003c5e18ed500a200fc04d8f2d01de2b046368063023e0b941cd405b81ba003c5e1823f18aa3b545608c6d00a200fc04d8f2d01de018c38c871f0dee073c604908b00b60b8c65b83631931073e654803f17021e9c5f3405b80c60b94845400f819e2f3c0078051007e026c0b08f2c801f014401f809b1e5a2f0c5608bd1047e016c065826b0192094c5ea812f039e003c62e41cf81de00042ed86530caa2fd40848bf917f63014558817503620dc484884e10d861c92097c53b0a7a4692007c00117aa151404d80cb01922f0c028803f1e5a2b0432986550a7214ec3248b81032204bc19b835908e6077c0078bed17b6073c5f2400f8136032c064835903be19543248653066e00042a28051007e3cb40778ac10a7214ec00782b9195a318c65381cf9ef2159459d400f80c6019429c810f0de21bdc384871f225e073c60e8c73001e3de40af4bd597862f4467946c3800200f429c853b03621514361815d16752f461f08cd284d7026c065826b01912f261b883a484d72f0c04d8051007e3cb43298655023a04241358caf01de2f0c560805100c6032c801811f08ee11cc5e482e505c632d464986e30446054c4b08cb8979303bc6328c6905be1b8c6308c6f0446462a5e1c0db19192efe176905a97730efc8474aef81e63bea349c3bf0f6d13de1e187b6873732dc13590f085db1bcc0fcc70d034d04568aa81148003330c7fa8cc31aea330c5e185390a7a43d40004069a1de08fc674400180020e6c10382ed03f2311403482ed00020e6c10681f903fe1a040328d8109ed1a062ee85cb049913de29d853f03ee094c66682db19862b0427b8bd917362fe45df93811d82442227bd11d06ee2bbc610406980d201945ed8b9d19d2205c15884f687370bb4000806900ca07e46228bf10736205c1588681176613de7709150873701a40328c4519d2333416d82f126f6304a176c00103f2330c5e18bd1188a))) (q (q (ReplayFast.packedGroup 6 0x13a41f5874c97b32bdc274813307d6125c4df819b068a05643a6c01f248a17043a64bd5868a056400f4bcf8a064e32374c3e90c7e13ac865459fa2b2024437443af83d6167c64b42ab8b66214a11cc3e108b507ce1ae81331d5e07cc3119023075e0aac0638238979302e49218fe2978f0b8c8984bc381d211525d9c3d908a92ebe2278536952b17bc54a87d0975713f45c84ba781fa487a5d2c3230d22193434a8ca30b6621c429a4b818d160db254cc32d06d92a565f7803b007a152a542c2591015286606b8203178e2a124b9d10705721c7c4b0c6f70dd909fe15a90928033006413f490780323862480c019170123f600c896082d700640b548f1803223c21fac01907e9153e00c854e8c8b006432248f780324cd247ac01920b1239600c933691c7006496048df80324b7a46bc01914310aae00c82aa919b00648ff48c5803249ca45dc019243922e600c8f4c8887006422144df8032137a224c019089122de00c9200914f00648fc4897803222e2445c01923ed21ee00c90da8ea300643a8487780323daa438c0191d9521a600c902c88c30064230429580320a5242fc0191f75216600c8c8890ab00647d8432780320c9a40fc019103d1f1600c87c490a700647b4484980323cc2422c0191e59210e00c8ee28db3006476d4035803200d2046c01901190e3e09f838e89b7136c36c41f78c4a18840fb483f80320f7c789482f827a047a415c5ef15311a4e0278692904b03548f342cd80760b3240ec5f1252d206e0bf9256876b3fd41da41df8092077a40ac5f126ed204e2f88a94902317c491546ed82721bb2406c3bd179101061ea804083c708040f1480b819e448a098c60d0261201605e91aa900302f485442d1817a0b4216bc0bd05ad0b4e05e82d28c8f02f483245ff8c8e192432582ca82cf17fc0b347ff81aa41da3fcc5cf25b506860b281a08fe700f47ea47f1a1ce00023b2c37522e51d0e2f6927c8e4b4a1489f46ed81e2043a349c0dd0d251ac61fd82a88d4304e40788483018243aa343c6c90e8a42942e0833c8c9f0a3c5e046318ce620ca30cc7cd21821f4a2dac1b104d515ee7c68af88abb02f478445598b3e3c3228bc0191d9d144e00c915a8997120c8af447387b6417a17ac0cf15dd03063768765018200441d242c385860bd2210c155023602f484383db22de46441bc82ca876b05541ed84c309761a2434591870596421c22f9190873f035406e8d1887370c9417c4359810a020c2dc42fb85fe405c17d434f8cce19bc5a042a981aa458a12dc3c5079a3a0a0edc03b204d06e605e82a905ad01fe09f812080fb091c12681b903b501ee00c808d1ed608943474079803203ac7658f6b0d1d018e2fa85a52385011617d826505f9010e00c80530fe10106246805900620ed201fc2df2211007e2748fc32539007601b80d52289006600c8359003a0d3c392801f007e010c92083630d7217242ec824e803f00640208043059d00767c08018803701e46af401980c601ec239839b00fe007400d8019003e1fca00ec043008a47bc2ac401980fe007403e847300f60e6c7b081f700f2006203fc07b07363d84327807d00fe096c2da40799cfa0974714401b80f60e6c7b0801b00c601e400fc39b00f6193c00f407990aa15ec429401988e6006403c80c9084201040218d391a4a0ae46a4439b86b601ea00fc079007e011403f86bb0d7217242eb9095083a149c22c401b80f627c4327839f11ae007400c801b003e1ac423988050c3201e403f8459073510b61a29300873f018c327885900f601f403f855d0d0e3d841aa86308737011401f80630c9e21641cd88f508e62014210860708320d1411583e50995018e031886913e201ea12dc043008a01f403f89730c0216e42ac406388e6193c0318805086a183c1cd880b0be60f9c03c807f07ee115403d8421003a010c03e825b0a061a8428b87dd0e861e7c216862f073e15e428992bb03ee20042b28dee8d43011474445178be61a8434f83ff0ff1144e2398043008a15e42a2928e84b711cc3278063100a10d403c807f07ee115403d801f1fca0ecc12d88711d41096e239801900f203246ab406380f6193c1cd87ff11ea096c462880d068e204403185170a26229c9c588b680c701e403f864f07ee115403d801908e6032401f801f008a16241d9806307f633dc2118cf490230d1c03d8473003a007c03e807f0852109412e851b0b1207dc1d98e1c901b1ffc406425b8c9e01e403f83f708aa006423980c91aae1ffc327839b11ea17cc210880d04b64bdc3ea90a4901b193c1cd88f50be647ac21047ff80f201fc32783f708aa01ec00c84730192010c21a87ff1a6e1f041ad8dfa8f8317b412c825b16fe4bdc3e047ff8082361421082b91cb91fe6020803f008633ec15c8d0480f70d3c03d88cc8fd7178c20c407b869e0e6c4838045112e01ec27684e910be2c3c45d407b869e193c47b887b112e1fac3fc890100f61ffc27d885e8fff0e6c1a7890716da25cc471407b869e193c47b887b00f201fc03d885f08aa10d474f407b869e193c47b87eb0ff2240403d80790086011403e807f0aba239474685451c191fe61a78043008a15e42c3928911c51fae1cd834f120e11cc406861110363c9a390c5eb0b770d248f54421903a0d3c4f8882e873710841cd87eb20310e6e1cd88491039) (ReplayFast.packedGroup 6 0x4ec6b1435f86be4d4a1cec3df082d0d7e7b4835f031a0e741af80f902aa324c08d47cf819e453a32dc4fb09710e7628d84b90a360e722c1c0011ff2370c1de8cc6873b0e743148ec91439147e06780d519f110e64ac894b09d6249a1cec39d0d160d7c0c68366873b0d7c0c686b9073a02e484a83db0f9e3b2428b8366873b0d7c6cb817310120d7c6cb8187031606347b08eff1a521ae42e48ed30a3e1f3c64b839d0cb609b41aa8d23047e07ec1b38f6d1ad20cb41dd84391aca160c74e4439887229ac6d28d9311a604ec7fc858b0392382a6cbc51f101214040c0465b9eaa196c355435f8a360d7a6c8c25b1ff239fc6d64d619ba2363c1718dca977b18b4744435f8c523b2450e835f01722ef2695cd2b1c7d2ef61af835b0d7242545f8817696e72dcc5de4d3d8c0e093269bc13b028e3672699cdb11b3618b46d54d2b9c26159471a40d19a6603421afc35f1ed1348e11f928886bf146c1af45839bde160c09d8ff9019e348c69b8d3c8b0736846cb8d611a56364412e8141019e160a1afc8090d32147c1ad85010d720d9c0bd85d302ae0cb49bf435586460d541af4f6f8d1e03f4165439d87b60e7425d865d1ef93d562808f549edb0da41b380e710ed01ee073807a9ed7342c690862d1a310d7e1af82fa9b1336246b74f698a3612e26c4cd890c5a36127adc223196d3d561368f539d3e38ec3168eaa9e9b38ec6b7846f1c6516362c68e3e88b70f7c22d4f459ea6057a79dc0e300f5168e2d1808c9db33b646e747eb8ba21faa79cc5cb0bb61052799c5cb0bb61072084c6550ca60422798c0f7260934a60258d289cff096c73f8ff89e5b022c04384be9e4f054470c41f7836e07da789c15706693c161128cb6955b051c782424f8b96177412742d9843a41a416c82f8848708f412185e494d72ab421a8a6a9e1f0d6c0cd4f0d8b9e3fda781c5c925e129de2c3858114ed3bfe1ea83b69dd300e4771c1411ff139fe1e483c31cfd3a4e42c836496df4e7c91a8b6e9143051c4504e87a2e241a47744dad9d260ef47434d29809e34a26d2c62925b1364e6d28dad0a8a364a16fc2df2261374e04c9286821304244224dc98a7a3e6263ac0dd009604ec8c68c7484b703740d2870f0e221b4c349825a9b8700f406e8ee29a67036c69940d181a234ca6c6c13b25ea068a068c0df01a135966c68d651ba6370c4b98dc89dd73bd47c89158876345c401983b09dd314fc32c4ee3878a3fe2770c3f914d53b6e71a84771fb93b560c38db89bdf08341038dee9d9f03640668d569d97036406e8d029d87024489f4d4181ba3502760cd1911de355a742d10f015202446a94cb780a232da741cdb91a161ac47194e819c7a11f46cd431185c60c4251fca3f1d460f0c74a4a3f879a0efc74d4439887610e451f4dcd80a203840464d41819e355a699cdcd1a6235025a9c5eb16a50bd66a18dcf1ade0bd46dc49339266249a068c0d11a650f4602b83d1011939f601481349cab05048aa4e29829e38a23a8c0550ea138a617881349a5301246944e1d829e3872091c0f102450e3e025838e9c3b010c18c81348ea31d4401a81b705ad2eee0a080f1177513de02784f6822b050408a4c9581ca325270cc0ff026937fe300865d1d8537ee06a9184995332a44d84de78dfa12ec23b87ba89830f542468151098137169e08aa68d2f177c2e68697083214026e0c5cb0bb610626bbc0bd058a19626bace15040638aa6a8c1b71dfd353e1778fbe9a8f05442a74c1d84264a6a0fac267042e07d200acbff08da003400a8c1c8d430efc21186a09a6f34dc4b98d469a3b353c6a88d1d07f234526a8c3fb07fa3a326a7ce891a320ffc74f4d4d9a86109471a4d498fae10a42118d549a73082c1078df49a4b14849c64c73845631ca64ac3d908b50a5625a829496ab12b479c47c5992a113422787c50a2e0a841b543dd96aa20244828ade85931e741dc8fc505920f74195885891fb014447e4d0581ea0f2c72f817f10b933ee10980390286418a67bc05707ae395267ac0e907b245a2669c14921111d663ac86e4999b03ac31c83e108a9330e0db826900aa0f742a882411092450a65ec0f120050a5625b8295178127fe339866f0ce227fa65dc349069a277265bc0e301190bfe029805505fd32d602a821b011932b60c4836899532684283899a9267255421a8932988318b46e0457f8ba217242bf491b923628841a4895a92370d341a5891a904307ec42185a1104215ba552cc411549329e1de91449933066499580c8992f022c04384ba992b113c22685170d2a18e41b54c93865a0d9a645c0bd063a1a3a644c20f1ff10fd61f983f498db31b40fa4c738c221ed2636c21904361a3a632c3891f12403a631cdab07f633fa62dccfd07f6361262bcd031bba0fec6f04c55869210b2629d29111d10aae1558ca2966f141c59b437986f20e625b3c0f316cd312e5fa82d1054e07d2616c0f1221930ae2068394984f04fc1e0847f15f106ae16f81ab182220ba612c1490715217609f84a710ba01fa343c3450d0d30768b283fb2105306e07a815e981f14e432e8658980b18048e14bf5854a0b425f8c15522cd2fbe07a847d02412fb62cc8be78cba1a3a5f2c3d323612f6e1918bd986a60d9a5d8c0a1176246bc24a4bcf979e140c262850924262d7c5ec933f170d2f661a98bd88e9b)) (q (ReplayFast.packedGroup 6 0x30ca2e8c5d119dd206e298881a96d315ac5b44a2d8cce19cc5164e098cd228ba434c49b00ae21a2069c0d3085240ca516c66f145930a60008beb185243a46704dad9b5a26921ebc0e51db9067e0998353033d0d661eb856b06b137961e5843d1ee237522d1c4b3096202322d0c5a10b45159e2b386269baf0c6c0bf893a9bab0f2c25345058a0a263203ec60700f937060ab84ba914f148c4534dad8cda25ba414c34d10523e6a498c9310a0e142449746e982b21ba2217c42f169535ce56c866d13d92dd6521866d13952dbe5b78b749a23067c70c819c9a1f216454c4cc7829e426a5f7c34d17dd0aae155832319460d4c25b84b505fe214a654cf1f15f931ee563866d13d531b604688530ab124d649a866d122d2fbe1a5891c936f16644db8fde966f1b2493d4ab387ce17b47974aa587d63c6c9ba45ad9cc6367c23e8e6885570d4c19186910d2a0bfc32685ad055507060e08c7a936f3f746ff49a18cba42e24c2c51706d9252e30f8291240d24ce5f78d12914f2a9473441bf837e31b23f0cdad16d5175e2e785d70c7518b63168e9a8ee7192c3474747840a083c709472f8a3e033469a43d787ae44dc65a46dd80020e0c6e0408181120202271c3d91fcd136e4db89a5132a18644c2423981d618e411c430f828a043a144c289101224ca144c28902fa05ec3f080b1016a32647988353033a3d54064428d853e2a62144c165154a0c3c14481650fc20a3405c81810232181c0b084e3120a136c2748eeb0ce628241a98ead254a3de4438921089c72b2c3388ae8861f0a240b287e104da2a94146c2b11bca3a940a481a712661c3c33d832d0e7a193c725830f062a0b6c102820b1c4642c4704428982c205940ac87e105120fdc05c90010302046c09b84e3051a1cbc6ea86dd1a1d1cbe4a584db045639b427492e289c7138c6eb86dd1a21138e26d88a71ae510e623c83c1094d0a366548b3715650a260b287e109c62a947328e611bae1dcc4d0814905124c5c21c4289834e1c443978629053e38b406d828d26860a24104874709b5138e55984e319522cde1a28b3689c73aa455986710ee505a60b484e295672c541a2899a850f083c14348c5a5b20d1455947e1918a1f82499c31b0cce1992462c809063605fc90786648fc31f8429148a7868a19c44cd47e182ca05f40bd80b11f061f8408b881b065a23141fa84e103a23da23f0c1651f064b9466388a7262e246c26d84511d3e4b643f089329f0705947c14f55851e0d441b44cc782ca3d547c1881a935f0d4c7ba8364914f148c7ca8fa10a0605ec40d817d25ca331c4d7832d07ea08fc12288a6935f3cc44d781971ece43c24d7c34706ae4b4c7cc86b50fce1a1c4d74f999f32264a7aac17d02f602d414f8f5506da138419988f126493e867ca8f8386a605f40bd8369051e08fc87888051f053ab618b81d117e91d1e1a6874689b726bc5b544398ee6268421c8ead069a26bc1a284da9ae70d144d847c1868a1f024d7c671162926864d789a109d626020b4c16908d211ac6b94f9582ca148a736cf3d15ce3e541a04d7d9afa39b27ccc9af09da26027cacae7068a264a040c08108b13e4606780f11f1b0ad493f4f8b819e0ad49404ea79d4e36bc23f8e969f1303d43714f799ef20d9236ec6dd20213de60c080f91ef1100e20184d09f073c240cb4097812e02543d04f81817a42da7bec0cf250d3de60c09087048d0fd6168865707ea1382453c17d01623fac40088a7006a118c27048a79fd6229a7bbc63906d903b605a80ec84bf097c5c74f7586420c7c04649298fea24a27b6ce9d04d93da623180349eab192c8d3868d053616b47764f3b846600d26e9c0cf1ba53bae59c84e915d12cde59b8b6a984330843c8471380020e0c62e8c7917c2319c897428d851a036c3894df1842208241018df0997732ec4964def8c3637bc9d04ba980020ffc1fc8ba89d5b2d8c59984eb14dd2d862e985cb16c218ea74ec001070602e47994e919d323ab42b28e269d134cec5a44e0b87be46c26f7c3e307be190a1cec3db0739370e00083c9077a333a6d8c353063e0daa428c88311820e24428482990524682660c4e9198136b63398a1e8fa31f442f78da1a7861f72660c6a30faa3d043de441b998223521f6c3ed0835365e0288f3a8f8317ac7d343ed87da49722efd1930f8245622e6c5cd0bbe10626c9c31b02fe292a6b2c0990e490ea61b883bd075130466088cbc9ac7342c6528db882431c2c38686fd1552414c0904d4981ea4572694c0f520051aa63548c2b99da05ac136472581ba1c9226dc60d09b510867fa842097df050477542c382922fba07dc0fb05853016100904a824704e409148c787b230aa2d5c5ab180907de10a81f680f30f7c03c44f989f2231a45cc35d1171231605e88c49a4709b46764cc796d629d42768ae89297252c49d4c1b8cba16ac34748b19106232c27488b0977b3f9c8b5849c954f11bc53d481b90360c6a50ec0e5143929ee7488bbd1c65256604c8c1a9297252c274895894ef083c45045c99d423ddc71e42af94ee29ea13dd21504f614242838a9e84f72a9c2858b06838317242e8827a837706ec15781c1049130160eb8c0494f7442c53d42d587be0b521ccc031073121ce1dd8ff88faf352443987d697cf03540554a6b841608146f948d3a44a41ac5f344178282) (ReplayFast.packedGroup 6 0x5400085390a7604b4428817111b622fc06f80a5187a2e6460c8c4307f6024c1578e8a814b22fc00780a4917f00542e985390a7648242d840a58296335429a80a5117e23b420d8ea51871236e096868090a304b412a4845802a00041c18b7b10470cd43c844db802a174c29c85cb0a7619042d84335802a14e429d8aeb104504b627d84f102ea05cc29a850310a2195429c823f05ae039c00a85d30a7602c49048299108a04242d8812d17c23e5c4de84da825b0054021812d0669154e000803d0aa5214629a83690162064c0844827855e29e2411c0150a7214ec57640a58bb61774480819101491d6e3ad884e902f11a4673438f88d20e3a368cdc30836300461a86d1185d106e20d8213040e318220dcc9f040a31da12ac90702ed00661058aac802b205c5798817002a19240ab868b04460954879882307be03ac00c80790a9e00041c185390a76319c20d4823865a19242e586ab04aa208c413800107063ce493c8c2a904f0054345800107060954879803d0a7614fc29e84ad272a2b94413831d21c23cc46748c4500b621446c84827802a12d4411825502ae205c324921f24f203e403d817c9047095435cd0f30b0705d41274255865a172c00a881704461a2c0ab8001007a0e0c2ed903f136a095486a8f390a9e0f7c00c8ae51b86010c67488231889095640b903f002a088c3458157049e039c2a78ae51b8609541ef8019008633a44138c4484ab005440b8223207e093c07385cb0d16174c31d825506460a3c6748c4511b6003c0ab854f15ca000401e84b50b06010c35c482380b6208a4dac817136a40fc05c824e936b205c00a868b0ba61cac4da83df0a5642024dac0150ba6205c147868b0e560c8c12a903f049e039c0b989b511b733cc66e89111b4a236a4dac015102e088c0ab8649096a14946cb8043033124466588bf30572317246dc001070614e429d89b5137625d446d89108497000401e824a911f241c0bd481794321924347888f065a205a50ccb810029214609d8c14904f016c000803d10473fe435cc14102762f4a056d0f301590a2e000803d001e3b8a125cff901af05040a38bde815b17742e5824a802b005451d409d978a2b0478c408f840a080c63e4015802a054c58b809d02fa02742e5801526fa023c0748f5902a6209c324868d1046089c2898cf70086324444f88b11819027600a808f02ea43cc0a98001007a14e429d86490d1a208c5e88fc90032035c646862918f23124026828b013a144c07b80e5025e2fdc5cf8ff901590a2e0268001007a014c02b8bf7173e3fe460c8a19173102b65b9828a813b144c072885e811f00548798153104e00041c185390b9614ec29f853d013a03e492682b1063a438435c8f3926fa05bc428816b006a09b40478cd718b22eb463883fb01591ae600a8171013b027400a80dfa1e6093a04ec015104e00041c185cb02ea3ce47ac937d1a45005600a80df104e060474e809c88a701dc0388452802b1924346801517a2037c0b9868081af003c61980d71731154e0078ff881bf005465c88270cf6154c06f8c2902f220240748f59001e00041c1853b04da30dc45880b30212053c6c0851300d204bc000803d15ca2e7c81784691ee5037e06f81768aa719ec5eb800081bf005441380010a7203a420788511046145a00ac82700020e0c66a85531e72037c04e80151752292c234846f17d10276000853910a205ac33d85cb013a4df4077826d17d633822a9c0df065a05cc88a40df904e174c06f832306c61ae45f1828f1235037e06f8b8919aa19ec324868d044e154c590900504aa1b6440b8ae517ba302a06fc00f187a037c6194827904e28ea58bc32d2499209e41386490d1a2f4458b484f800214e4427887f0712228a5cfccc90001209e324869117fe209c0b88536904f30c45ff832d0c921a34879815319aa14ec29f8f090236016c5fb80ef064643847528c39183e06b45cf870b06c61bf40cb8f05104e2fe408f8bfb04020b946274bfb98d21b8c6374bf997f208045fd4c39800200f43678ff9155230f460c917f173130c65ff81750a6d308e28c8f30983f30bc1008c30973f000401e81ad1ff21c346248aa9173e320c3588c1e97ff308c61c4beb97fe2faa5ebcc3f17ae43a460c4c238a6e05cc33d800118a2339a605ccb90cf6000401e87b71ff21e3c61f8c2317952f760008c49190e31345ee4bf798162fda0a5c14b193630fa5e2c04f00922f1266ac001078a0f1c66a4ead88d22f2a65cd1052225005633d800119c2335c5f58015175930e60008ce7078e19ec0008ce719ba2fcc00a8bb4984700041c18c3897c719ec0008cb917c643a4611414b8296052461a4bf7987e04fc5fb4ea5809a012c5fd4c498412080c6244e6d863605fc75d48a58aca22926ebc3cf2389230618d88c10afa230a602c5d30b96375c31e444b80ee01d422546d198622fdc02d8001007a3f3c368872918763012600cc01186a04f45fb4c018276051c6004dd7971619026bac13d028e363a3a3c7471ae91dee1df83a70ef610fa479c3d31cc90cd6044808b0669021604288f295bf0c6c0bf8a4b1bae2a44571866315bd3996207888499930ef41e38cc89cc33b941d94e4b840e13da716c353066938263368e089c23082c1098e109c4703748c64e198f222f844de4cef8a3e1cbc6814b7396e6))))) (q (q (q (ReplayFast.packedGroup 6 0x136e30c89c10a064d3a250c66d1245112e04f91b684cb33341324449850e3dfa222c61b11ed00060008634883f000466342438002090a20dc0011aed0ece0008f80874700047b743978002426a1c7c00119850e2e0008ba68483000412042eb80020baa19bc0010cc10cd600087d8862300048fa42638002098a082c00102090b2e00082ca860f00048c341018002040216ec00120dd03f600080fc85af000478042d380021792145c0010cb10a1e194832b112d06ae0d584d084fb17ac79a909684cb0d8c34a424f8eee10fa125d20d09a107f61a28b3c835719b4507416b94d210d4555414b8ea247ea097c66d13e504b62c3937282133c9493140fb8c9a1a4206fc3450681035e30b8828819b04ec0d540b3814e1cba056c0cd0b3d008609e8020814b199c704409d8a52382a047c2e901f501a610c882080b705242bd404787be13e2022c0db14ed008e0a3828680430814188401588d23092007c20b16cd000600a853b0042003c02a80570896000461d88c28003003c00a80210a7214ec4608015001e112c02b8dc300a6016c0388055008e01dc01080a5000200f41c185db19d6304c04e813b225201a47fc400f8042029400a80010706003c0118f3907be438c132400f8042005429c853b1cda003c052802119d605ac8888f6c801f0294010801500020e0c29c853b0a7a16c401183f71e7211145e88b8b05ba0ecc0a5808f063605fc5708a9119a20dc43f983a3001e0e2c61f4023814a1aa4010c0150ca6011405980210a520422010c0150896015c02980a5000214e43248c91025a02b422380d7109e3adc01084ed07124e1447040218046008400a8539089222442be8886815b04b405280150896015c02a805300020e0c2e980df015a3ccc034812f066a37f4234902f18a504be6e1805b000200f46728c13071e333a096cc91002a112c02b805500a6029429d8ceb18e2332c60688a481670054022844b0ba6172c31d80b282131b343e440d780ae014c00a844b1922213c75b80550a76216c42b827d094240ba059c045014a00041c18f3900a6016c00a844b00ae0154023803d025a02740978ba907f201a461e8c09027639fa04ec05100ae029400083831e7200542258cd9179a0fe4728884c808b44440fe8109013a04b405985cb0ba618f42a983df10a6195429d853f02aa05441cb804511da035a059c0a50bb6172c29d853d049639841258529014a005400083830ca6093c2378bf302aa473424e80b31201092e1ef800104960ffc5e18bb484970054097879083fb092c084412f802a14ec29c82af14f207f453f41098516174c2e5863b025a029400083831e720054084812f0f210a2e04e801517fa136a13ec0150a7214ec527425587f21102097c0150a7214ec5b783350fe213b42748a62821302940b5409d84ca029429b8255089a2ebc314812f173e174c2e5890702fa042431e809d247a08fc1694265814a223a12ac001025a205c127c015104504b60528cec8213005409640df80a6015c00a844b1922213c75b853901be02b2052c0a50212005403980770986029408480150896015c02985390a76324444f88c11d6d0426052805700a6005432984fb02121b343e4875a821313ec00a80a50896015c02980770a7214942938b61192202b44278eb701bf37f43f888dc815b324400a844b00ae014c29c853b1152236447381fd1d6d02962e586490d5604240ba824f014a00540568c0317a2005406f8f16815b04240ba80ac849f093c34040ad8caa192432980ad021205c419b80a50dba1402127c1750213042412a40d7800200f46228cf318f21c4c00780d707921c6c20f4109814a042411f865505ae00544888eb8821302942e985cb0212092c31e868101d2103c22d88448497005429c853b025a16c2084c5d30b96190400a8c20815b02b413e824b02ea05c41b3824f207e2004084424b84fa02b41458bd10a7e14ec1b3826508360e5c0978dc3013a064c12542d39f2e052c000803d070631146508cf318ce003c708859484fb1ae4056828b0aa62f440978dc3013a09545e8823f0bba09f4674830718890a2e05680a5104e0a2c0ba817105a640fc400885f032a0d9a169c0a5015a209c2c1828a8497016c12586d08517005432a839705a60a2a413c0ad117e1ae42e985cb0c76177411f82548bbb33cc00a80010706195429c853b18ce0b5c48889b28aa703ac1ef88768213065442f408f811e317c1078c60815b02b4084412d97163dda084c12d014a005434080b102e64ea408443079972154a145cbe11d7104b62e985cb025a005429d85390b6230142e985cb1eee1902096c63d10890296052812d05162f44295853b0a7e05d406f814b06ce099420d8c45025e2e7c04e8552825b0294145829f02590a2e14580ad82ea02b41b6428b814a00540968c0506d904b62958844814b04b436e85d3014a005400085390b9614ec1458bfd0c7633cc66e8bb50fe20fec413428b8d0204b60ba80a50b96174c00a8655025a08fc5fe82d70c763864052812d047e195416b801517fa32c4073800107060c1c111836302ae153c04e8f6718ba174c2e5863b002a3bcc5f982b9051626f4621412d814a172c2e98525210a05cc1b680150a7614e42d88001070632fc2e585dd016209240849103144601a45728abb05163112052c4fb19aa) (q (ReplayFast.packedGroup 6 0x13ec2728c0705920d640d49311035506a660385f307d231ec4bc8b450d4e3e749b8801f0fba140c50381590eda19a429a81c1145e10cc227844d0afa20742168a2b068e17d40d48c6c86b319b416441ab853e23dc22485d90c3614d4857850303550b2627d8301052e05b460385f309ca4c4451b857d0b0619dc47b861b05910d3e2788297060210ba14bc16d06024c4427d84e5052e199c1a7893516ea279c2f98c550cee26342228abc869f0fac3de87990ce6247c2cf89d8852f13c427d84e5052e4c4429f42978cce299c50885f318aa36b447b861b0cee2d020e0c29706ae4cbc28c853503362394846822703810c060b680ed89f603b20e8c1d1148a24b43e88a7c83a317cc35387dd0eda15b41c4895d27862ae20d5c5fb07d217cc3e681d10f3215e431d85d90c1248bc9da87a081db0a7c78a81ab06da190c7d6833301da23c213ec9f70cee2bda132d2710335074630c8b710cee28aa0d5c7c5089e1134132898482db02149d184fb012f146c9aa93690a6a3d8c225408589e213f404b8085169a05b427884fd035619c458441ab8a322e943338b4882db13c427e8b4d09fa13c43398a12810b05b427e8097010a2e340d58519174a2e8a0d5c4fd012e02145c68671164d05b627e8085012e2e343398a3082d70744168408582da3d540b6835302d614640cf8ec50266499404f865708c2126c1808085019105ae0b6816b012e13f45ed86710cce2caa0b6d31702d6025c27e84fb02da13f404b84e502d618342f68673124208ac4f487bd25861e620b6c67313b505ae04b84fd09f605ac0b68353151a2c0428c819f1d8a04cc9328ba5013e192c32b846109360c040ac8b8f22d60d640db9223246105b627e8b2f09f6139429c866b171d05ae98b84fd1472097c27d8a8d0bda2c0427289690c2208ac0b58679165d05ae5aa84330cee2e1c564816d20122df204bc09704fa13c45a384fb14ca17cc272816b06a606ac4a6834f03e314640f88ec4869f13c43388b04835717cc1a6842d1346324c5d1416b8356283c98b894d18aa40144d1409784fa05ac04b41f18cae04cc1ae930b0bc905ae278835302d62f6c1c88519033e3b140999265013e195c230830103e20d3a1c8cbdb09e219c43338b0682d70d4c278816b0a32067c762813324ca2e9404f865708c20c045a5866903e22d0a0b5c4f109f629a456e82ad0fba1e7c3b685eb09ca2c2c0b58aab16da1d0c59f838307224c5c4a843918c2218bc2bc8dff0cd62d2a04bc27d0bd613c427d8391012e19cc4e8409789ca13c42f583910a7a174c129927b0fba1e7c3b6860d0ce6278c1f3843516fe498c2028211012e1cb22e9c5eb0ce6199c48c8a110fea402c4b7453d8bd60e4427886730ce227e21c8c4f109ca2854217931712a2315480289a684fb13ec13e83910a7a0d4c333901b09a114f654385f307d22bec29e8b2927162b0a29ec353092e49945ea89c2872309f41c8853d09ca13ec338895706a6174c2ed85191d8a04cc5d286572046290c3348a408bb713944ab84fb1479174e1a985eb0ba6146424b819f1d8a04cc932809f0cae118418081f10cde24a44c145d38ba62e943338a5c8a7b0e44272895704fa13c41f487930ce214f49db8159055a1f7428185eb06a62e94932819b033a049c9748931018a2a7c9d7866915362a7475790750b361b6229ec67112ae2a3c1a986e924c90e462f5827d09f613941a983910a7a1a7c3ea8f410bb64c2c2ee8a5f1d8a04cc32b85e588c207b4180453d86a617ac278853d17364edc156850302b21f745d292650f3e09ec3358aa30cd2498c9498bce8a7b13c429e8ba515fe179456986691d8a04cc3618af68bcb11dc57a87928723139427d827d06a617ac1c8892d0456177452f849724ca261c0ac80de8bbb17ac34f87d51e824dd452245db8a063af4522439184fa176c15687dd0eda2e6c2818353276e05640cd92f30a6a3c2421992770721176e1f484e50bd624fc8f9822b0f361a7a29ec50325e614f44cb45d38a061e4c51e45cb8cba16643008f2a859319b45c2427d89f6139413e93170592134433384028b3f17cc97442c98592167c33989d68b3f17cc5f78673123a10b4338897520162802164ca871466258c2f98c55200a270a13ec4fd09f61394164931704f9136e2bc926284fb136c2cf866704f9167e2f58c0718f615f46d082ac8b2b433c12345838cda31544e3457d8942259a26dc5eb0262136c2be89570ce6272a2bec92d148a160c115900b154a297a26dc5eb09b6255c8028673122e1fd44b644db87d204c42f590050b2a10d426d8979168a248c21686a7172e007c3e8822b068e1f74281815914560674309853506723f7c51744db8b3e08ac62a84db0d1a19740b689b889b715e426d857c8b3f24541a286a726e21f744a4876d0cee20744af895d0cba16646404595926e27ac62a898e8b0732ec496842d130d15f662a8677137216644df42c989f6139498b85830592294c33689cc859317ac2be8957127e2bfc2bd938b0cc62b4c578851905921e748b58eee8b0717ac2c189570af9160e802857a8afb2a5c33989de8af727dc49f8c55132d14fe48c866d129d14f61a290068a770c8c34a4539951a2c0419186950d2215e432e8b7d09b70fa41c484da89f31714917444b86b6344422591b71cfa3c3a097c12f09a1) (ReplayFast.packedGroup 6 0x27c0ba8d0b03f2373c06e813b013e0694385870d0dfa2aa413b9165015638cc1fb916b1c6a0bb471e84cb04350bb604f81710a4a36e47c48e3884ef027c049821b82e236e20fccdcf01ba04ec6b7813f81e2069438586fd0a7e400a04fce3b1b9e027c13b852903f238e471985191fba138471a8d6f08fe04fa0fcc03d013e373c09d804b1c7614a471c8469078e07e46a180cf229e06946698ff91ade1c34387847f03fe165c3c68e351a162f2c02b83d301d205bc7768db91c560c2489841f9813e14a471c8dcf031636e429c8d0b23d243c204fcdcf1c7638f429885330436027c71981f91ade05bc685882507fe1c34554901083f304ec17682d6813f15ec04f81e9834e30446b7409f8b3e350c04f813b02aa05bc47e8d0b03fe00dc06a88250e2207a471a84f703f238fa0f4c569236e0eb42cd81e88b3f04ec71d80cf213e1c2c3868f8f1552160c6858091232645648a383f7085638cc8b58e348b0704ec84f870b0dfa033c0b78d6f229e1eec7a68483236a38d213bcdcf027638ec71b853309e61c2c38686fd155209dc6dc818b1a864654685816f1ade1eec29fc679221109de6e78e3701ba457c33c913084e306541b4421b9b7203d46e78e3b0a5238f4264821b1a1620940498f44843714a408e8c8f0436066c0cc90f104e209dc16e421b9b9e36e41ef85291c7a2f0c2c180e9043614fc26591311c6a015c1db8449103e3f94336827a8a7f373c993853e843714a46dc8dcf023a066c2948e3d0bf6156477f8e350996086c0fc92fa8b0711dc6578d2889c30f6471d85831a1610340b78db91fba38d41e0847f1cbe0a9c27684e71fce488496284e11fa22c222c1c14901aa14e40d28db90e1a062c55488ef1a8514e671d814901aa069438685971c661bcc38586fd006e1d540498ef91ade0fdc29c8d9b01ea457c3718eda8a73323c61180f7029a14e42cf848f0b05167e07b8149034a1c2c7c7870f032638c40c8800b1a863fe489e8e131c5238ac8de8d39207a38fa2cbc3c708d245222c1c3b30235028671d8e39014205bc6b785971a86033c2c145978316060c71e8d9b08fa04fa2c1ce391c7602840b78d6f08d6453c2becd9b08a306141b440a19c7638e40a48d0b01aa0694385870d1f1e2aa42be859f1c7a14c42c18d43012245648c9914708560fdc71984511c6a02842cb85688b3f06341b4459d88ee11fc2c4cfdd1c69160e387878d0306366c613847d1c6a04841fb8be48afb38e40a48e3b01aa06943868aa91c6e14dc1e5919500b6350c0c581831d0115ee23b84830eca38d22b7c9ad0adb379c3854445888a37d229fc0dd019e38dc47e8d4289130f2c1df83c51c7238d471984891fb914f6067853b8322350a29cc3c7078238cc71a837520ad14862788536844b121c145421b819e350c13b90f083f308941138e2b044237d410d8e130a421c6c0fc45219c5e0acc81544dd9d9e3b047678e84893314940d4441589da1a9a164c4ad0592320432584990d2a1054321844d089e145a20ac4ad05921a541118c810c96126429d83330352225c29b42c98a320b242d7859d095a14d43e38896859312b428c82c880c702e403185a509f641f2031d31b088e175c27d8f490bf2105429b84dd004e489411f806289bb4c6c22384fb0a6e12dc25a885288970ff477c406780ce0692224cf5709b9111676b81b71e1615ba202c0f505ca047a1f3c09101aa43721c8c70d155202a21b2c259017d0d8669f82e31a590d660d4853084fb085c13e434f86360c060bf81f685af03c423781108593014c7d9428d878e016a0fbc1f715d20b5c8ed41f7851a2b8c0fb899305924d5c1af900485930a341648ae285af07dc9798992851b0a349ae8ae8851b0b5c0fb828d132507de0fb8ae91e7a0c0457387f5262e24ea180cae910120b5e333831a83ef07dc9ae8ae283ef3cf40fb88091da62b9c49d91eb068e3d8435d8ae10a4219d456541f785ae07dc4f742d7a6ca4752164c31b02fe495c0fbc31b02fe3cf444186290d320d841648ae7060242944c980bd054a0c5c58188050c9e0b5c1b28fc5036e07dc120884915bd0c0618d817f06022b2c1648ae715220d843ea8f410cea2b843108589258e140c56a879307d64dd46c984d509ca4812180c31b02fe4d6c8ee42c9863605fc314835b26ca3b9c8f88ed10b622bac5488451059210d475141f1895a07c2164c4fd1b250a9e1648353054e406c52e42a794b20a9c3338a5e859329641538a5f0ce6273a153c51b0d6e4e3452d835f012d0a5e93584f108ca179c08d930682d70a9c0b5427da162312a0e0cf6103263f920d5c2351e7504fe09f80f10f7611ac82a40ed97b627c427280ed02da13ec2788525038209f425684b5096e07040d586730bd619e44a48c551a1e267a13ec27d13ba28542568a07096e12d434e81ab12460a5c1a38c93168a4dc44f542978bd610b46878978835712dc25683570356344213ec4ad0ce227e44ab89e0838312b424f81c104fa12b433c8b2884fb19cc0e0ca3313e628044eb8a0f0a0e2cec7e587e5068a28941c1879d12e906ae25a8295018a145a076c0ed096e12d42958853170219120d4c16d0c3a13f40d481ab0602097a0d5c1a909fa0c04333903a83530a5c0d4816d035623dc30d827c835713ec52b85f309ca4c442bd41a982da0d3c180829709fa))) (q (q (ReplayFast.packedGroup 6 0x38c40ce819704ba384c1b580f7080902b66e780cf1ade39546b78dcf0282374c6e78d6f019e26b46b78dcf20b605640818d9b01e6026405d870b0e1a1c24554815f098a07a41a3819d0382353471b914126f2077c05641c18052124c2918fdd03823bfc9bc41e9813235bc079870b0e12057c3868aa90206366c6e780291c62064c71e81e90856132471b8e351c7623cc05641039b9e040c38586fd1a5219e417741039ade373c06789ac811f373c405808f1b3604ec7c7870b213d023e17b8dcf10163e3c3858c8f0696103c715808f020638e40a4909e820703dc2ff81030515103e7c7870b23ca373a202c08f1c52123c2ae828a8697373c4058f8f0e16033c1a543b58782016a185c2e305dd0bde6e780cf1016384c1858df50dd60ed47c7870b0e3a0bdc158902a876b3e3c385834b1b9d0c2e6e7880b1f1e1c2c067830b069726b46b7430b9b9e202c7c7870b019e0bdc16391e51c550bde6e78f0905eb479c6cd42ef827640d2176cc6b197901ae20784131c6e388c7194015a62a005202cc04f007a01061de8ff8802b07fc0438083011638ac421821f044e384c6fa8e3f0362373c020806b002a38dc02c8e3505da0fdc17784131c6616341b8838d0eba1d5c394876121223e1c12990f11a990bbe6958e3701ba37d401d8e13009a00a46478ff9027605240a08d9b1c7235bc07b83b50bfe1634914855b0ae62d3a176ce3701ba089c035821f1bea00ec041808b010e210c709804d03fe00a464782ed1c763fe409d81490282366c71c8d6f01ee0ed42ff8e330b1a156c77042ed83fe0bb40a081751add0bb606e803b009a1b3c38d81751ade441c71740599c56089c020806b043e37d401d80830116021c4218e13009a373c00a8e3701ba07fc7fc808300ea022c014813b029205046cd8e391ade130407b832700b100567158227008201ac6e7821f1bea00ec041808b010e210c709804d03fe00a40ef8e330b1a221483f8e6507ee1044314936d1c76156430f90f11a86033c17691a50f7e0dbc23b838d002a1d4c71c86cf091a04ec6cd42ed9c7e38d469583710b221ebc1c6427782de36e20efc02919e901ae71f8029079a0f2471b8cf51c6501067158dcf1a16035410f8df50076020c04580871086384c02682271c7e07fc13b8e3900820f241e18e331c6a0dd40148227043e021c04584c30d124642020c1ff1c56089c041808b010e210c709804d043e37d401d8dcf1a1603540208ff91b9e01ac09d81490282366c71c8d6f03260614177818f01ee38f46dc8f3100b2350c23b8e351a5602b42158759075501066e78d0b01aa087c6fa803b0106022c04388431c2606c402682271c7e07fc0148c8f1c6201046a181df1b36060c6dc82771c720bd417681411ade0ed42c680ad0dbe1c7472b912e85eb0f241e18e3308e638d2176c0d51ea2384a13bc149079e3fe20efc1ff0106022c0438843044e087c6fa8e13036200ec6e78d0b1c6201046a180d51c7e04ec17281df1c7244cc3818125080a079623e8db9031638f20efc13b1a1603541138e3f0106022c04388431c26087c0ff802903be35bc2b681a283bf37d401d804d0052323c1da8e3307921b3c38d81cc815b43f4685404181aa384c0268e3f0122097489e86eb0e4e42840f282db05ca157c6958d9b008238e40a49330813f1a447598fa2805300a404f8e390292373a04fc029013e366c6478dcf028e05047158d6f01ee02940148dcf028e38ac04f8d9b028235bc07b8137026a353c8768f08814b121c1654029813e366c01484511b7100a66e780ad04ee38e40ef85291c7a02946e98d431c7613240ac809f1b3600a4256851102663712052c0ad1c7609dc71c81df0a5238f426483df02b2027c6cd815100a60bb40c780e505ea00a4256851102661aec1b58513108634ac2ba80a5168100a604f8d9b015a09dc71c81df0a5238f471d84c905ea063c71880e507be054402982f7026a00bc01484df236e4da41b58513108634ac8e98a0d0696484a17bc09f1b3609dc71c81df02a236c447e42f582a223f46d8874a85db02b471d82771c72077c2948e3d099205646e7809f1b36350c0ce8099213e10ac3858e350e121c5c2468eff0e96057c2af82db05ee0bbc0098e130e8e079a0efc0ad1b9e09dc71c8e3b013e366c71b853301ba13cc245870b0e1a1c447c787530efa0bb40c981911c62350c6a6912322a63f74129825d00660dbc7198e1307f2077c1e2838d16d211042c58e3e85db02b46e78e3709e61c2c7c780dd0a66027c6cd90330a7509de6e780ad013e366c24f85310a7a0694387873d04ee35bc61182db0a6e05340c38193032236e47188d430a722adc685825d01d2384c1788e2b239238fc1f08cb484ef127c0568e3b013e366c2358dcf0a6214f477d80f31da9086e387830b095102b66e7809f1b3602b40fcc18f06d102b604f8d9b00a6350c06781f91b72086c0a68f09056202b471b85270a5606740b681a9112e0b6c17781ff0cbe38aa056c1751a1609dc2928e3d085202b213bcd0b21be38e210dcd4303f236e406784fb1ade0bd40a081a50e163e3c819821b1c6e10a46a68e3d22d614949bc421b813e366c02985270a5638f40d49379085604cc2c441f9813e15f20f4c1411ac9027e04f81f91c6e14ac71c85271c7a11f46e781e902e205d46b141f983f2) (ReplayFast.packedGroup 6 0x14c696808f1a4e1bb437b871f00aa40ac69f408f8562014c696813b0042351402b8d5500aa34fc0138077058e34ec04780a119f240ac166871d077a1b7c6a98251015d028604780551a7e00846a282c71a76080401d80531a5a04ec02b8d55004e002c5dc8d57118e329c6a9408f8a3e036c0b78015004235141b190b4804301540298d2d06c2008405080b3011e349a059c0a10042015402983611a7e0814696813d016605bc69a8d2f0e0a34a2050c303014234ec059823f06d902ce69a802100aa014c1b08d2d0a3e3632050c2b31a9500860298d2d00ae3554039807708ee11fc2418d591aba1e8c01080531a5a015c6aa847f1ab211dc02a83611a7e081409e807300ee033439f84bf0cf60c4a010c0531a5a015c6aa847f1ab211dc3e480a100420ac4029830300aa009c33d82fd24f21934693868f056e02cc69d8103a0d6354a010c0a10206014c69680571aaa11fc6ac847700aa34fc05080cd0e7e008433d87c8819b015c6aa8d5700aa014c1b087ef1a5a34fc102813d0199040e0298d2d00ae355423f8d5908ee355c3e480571aaa014c02a83031a5a34fc102813d0cf6008417e873f054a1fb406640b39aae014c02a8d2d00ae355469f8205027a00f405980210e7e03363498d34816700f402b8d551aae0efc0298d2d00aa0d8469f8205027a002c6a582b31a763c1c7678d31047e33e2055d2791a4d028602b8d5500a634b423f8d5900ee01cc23b84830f463572047d029024501b61f081ff00da080c1008d45002a34ec07580431a5a11fc047846d08d6354c6ad840b2079023e1f080eb00864144696406d878234d40a080b3006e002c10287b70d9e1bdc554871b00da11b46a9808f1a760adc897830f0a8200348c090ba811f3d0c81e406d801602cc69a8141006e1b3c55490610da901ae236846f1ab2356c0ab868b0a56475a033c04d1f8d00fe1fc8714805b1bbc81940298e0e1bf43bf870b00ce2be200ac0291b9e023c6a180ab1b36005471c803f1a1603540358e37005a36e40c580a11c7a11f40368be508160a34719406d802a38e40558d9b011e350c0168db9031638f423e8dcf007e342c06a8029076a38d2016c08f1a8601ac71b8dcf007e342c06a802d1552005471c80ab1b3604ec01480f505520fdc5f28e3518d61b8a035c03f005a2aa400a8e390156366c6e7802900d636e4741859d1a0901ae00a8e390796373c01f8d0b01aa02ac6cd808f1a8600a40c58e3d08fa016a01fc03f011e350c00a8e390156366c23e815e807f373c0558d9b027600fc37e870b0382023c6a1806b007e1c1c3bf80151c7202ac6cd802917ca309c71a406b807e1c1c3bf80151c72373c0558d9b027600a40358db91a0a38dc0ef8e33078e2be2035c03f0e0e1dfc38180151c72373c0558d9b0276012c01480a100d601b457c403f8156366c0668dce805b02ac6cd8dcf0dfe00b401f80cd8f7634a413b8d6e807f1bfc01f8e310156366c06682e51c2600b438680151c72373c09d808f1a8600a4647847f1c6a43c41378275020607062798e3682070b745f240cd802a38e46e780ab1b3604ec0478d4305de0794092403f802a38e40558d9b011e350c6e78189032a36e41618e3c805b373c68580d50e1a02ac17a40158156366c0478d43002a00a464780cd1c6e23f40aa81571ade38ac081803f221238c41718e1304e600b43dd81951c6a120c71e402d81ca2f941eb85f90059040e0558d9b1ade03c471586ff0de6443471740cd9b9e02ac6cd813b01ba040c6b782ed0156366c0818d6f01e2373c06e808f1a8607a40c48e31019a38ac0ab81c11c7a04ec01484831c6a06941ea856c83d3070471e80ab1b36040c6b780391b9e037409d804b005236e48f391310996457c38782db1c6a11dc1ea8dc11c5630745e38e3f0d7e384a0e0c0ab1b36040c6b78dcf01ba04ec025808f1a860054014818b032a12246dc8e312502479c16f913122be0ac43888e2b05b60b9423b91791d92055c7098e3f0a9e076c2224103811e350c081815f84e238f2081c08f1a86040c6568db8820705546e780ab1b3604ec01481031a16329477c847707f62fc471941038156366c0478d431b9e00540708dcd0a9e0f6c71a8e33090645343638d28815b11e402d40ab811e07e46a1408f9b9e023c6dc8369030a366c09d818d1c7a02b40678029015605c40b98d6f1a1603c404887251c6e0f7c08181570add040e7178dcf019e3e3471540ab9c5e373c0478db906d206146cd813b031a38f405680cf0052427c385870d0dfa1bcc055858302de38dc6b786a1185a32f471a8e2b08ee0f546e040ab9b9e023c6dc8369031a38f40c28d9b027638ec84f870d155202b40678d0b0302024435791470156040c71b8e3307ee0f7c5de4103805205c40b78bf11c76342c7198091228d02ee07891de815b373c71c8149213e1c34554808f1b720284067817311de342a047cdcf015a366c09d81590176066404780cf0052040c1ad81a30a461c2c262870912b1040e0568d9b1b9e04ec06784771a9102b604780ad1b9e323c07b81030292051c71c8e2b014a353a081c0ad020605d468583e71b9d040e0568f090132373c04781931c7a1c9471b814d00a6056400a80291c7641c484f870d1ba62aa42158e3507a6023422480e904da37ec685408f815a023c0ac80bb191e)) (q (ReplayFast.packedGroup 6 0x6c01a404780360232013c01b0a2d00962f684da804311fc6d1401b804e19c400d933f0042006c02a88650a2a227401388ab004a1fec1ab8103115201cc4ab40258042009c0288053004a05640238196804b00841158027069a006c02a8515113a21941f580250ce60cfc41b834525e6206202ac02100aa009a012c021004e140c012850700ab119c023c3530ce620da012c503004e02ac23383530245006e00d834f00ea230c0108675113d008602a802100ae014c012849b003601448e0852b008e067c059402180ae014c012849b004e006c0288055238214ac038819f0246008427480af112101c69818055804a009c028819f0ce620ea012c01b00e201dc28c84590a3221ac01380250a3201540ac8503031a040c0b3834d0ff9059e0138f3f0fce1d141a182292725015628c8054804b0144029819706ae0d4c28c801b00e201dc22c8057004a1dc401386730cde20f2059c8470cda23fa055c503111901d6038805700ee01d2039c89d016622aa010c02700a2014c0108de91d5236bc06785090276069438586732345011e03880ab00e6011a03ac77508b1009e03a89f1004d033670b82e31c8101ce03980770a520792013c075267e006c03a81670a52149c485889b019a21842768519004e22ba066c01b00ea059c281844710fa145406641679216226c03a805700a2014c010888d033222f40ac84e9276e218427d887d1d2e10ac75440ab80e201dc5c891a908a902962f880a480eb006c038807711a24d7422c405588a6006a013c05700a63a9a00dc02703f2078c00d80510042015c6ef8d410276068c3858f8f0dfa01540f4835306ae01d417181c106c6005412b8673101d01d66c686711095015617282812279009e00d887d004e19cc41982ff0646059a013c3530c61006e00d89f110d5006e013801b00ae0144010835b03d1006e3d4805700a201d403b820100aa19ec2dc801b100e200c2c080211d363a8c21287f6803701d43d4807700aa19ec2dc80510156006c010825d03c502ae3d488e706922104692867511510156100834700aa4e943fe405586920d1c96580ab068e4e943d4805300ea0d5441d401b8f52006c2c0886e80370d1c02a8051003508061a382830c4a1a642bf823105a502ae055831a83f30144010805700a607e2013c0271e2907e69c88da883d339d42128e72815701cc03b851b03f1009e02b8051004e140c3eb80ab10d6140c35b887d05922194283888d10cd02ae02880570a061f5c055887903d2218c299850300a2014c27d84f1109a219c9d8819883f312fc29a41e980ae014428187d710ea05fc43140ab80ae014428187d710c602ac43a817f00e601dc27e852d270a079646484be81572eac4354027a6ba02ac013887d06ae078c02b877506a632aa0f1c0510042015c02a8e1f084a3882055c07300ae009403a807706ae0d4c2fd829f0ee2190c2e8824906da16dc0ec8e2c804f199c01380ab0cde23a20efd12f209e078a0e0ce47084a39120b3c66710e9009e1a3805700aa01443ba80270fae3a647138ea1038221bc2b287e90fce3a443d586c90b4a21b40b388791fda17bc2a3886b07f2018c42641679bb621343e98862804f015c3ba86b3068e009c6ed806303821f9c0b3851d1162077c46586b302ce147402b8775068e07043f386c90f2a01cc038807500ee3fb43de939d1165077e43388790b7e218a0b3c0631fe2148a013c02702ce433446541678592009c02b8775175622ac33a88ea804f015c3ba834703821f9c364879500e601c4013807500ee059c0f281df09ca3fb41ca855511661ef443641df8592015c3ba80270a6e492c2aa81df00ae07a20f2c2c900ae1dd41a381c10fce1b24013807709e20e542aa81e503d33fb474b88a31ef623520f2c0570eea077e0ef84ed111219d443f41df854e19d442b41678d66015c3ba8166838319bc79f886e82cf234433788c282bf13b40fb41238ce620e2081c05500a209e2066c8fb121622f4538889a816713a443f40af8cda20d2055c05700aa186c2bb408f82fa4c740c0406d8636023c03689c4814b0fa47ed408f811e2694994831a81433fc458783d9017241ec2a6816700f9023e04789c701421e9c48940a1811e271c05093570a0a2672050c08f138e0c6c9d1851b06b625dc1a48e7a811f0c6c4ca84e90ce2267428c84bd09f63c74754406d8fc64d42035c16d0a5d010607b80a5026900866a58d3500ae355402a8d3f00a634b409d808f014234ec7d58541008233e428f92791a4e06040558d5306e2008410382030e9e357c00a83f707f6355c03682390a563562010c0571aaa354c1de80531a5a04ec0108d4500e601dc00587cb0c6e0fec2368d571ab201ac2958dff098502ae02b8d5500aa34fc00585511abe081c1e187cb07ee02ba020c08f014234ec02a8d3f017208fc00a820301b602ac0298d2d0276015c6aa800b007202bc0208d52815f009c03b839481430284693808f24f1028602a8d3f00a625cc696408f80aa34fc0298d2d011e349c050851f01b6005411f89731a75028615880531a5a023c69386ed0dee1b843798039027600846a280571aaa015469f80270016392c6af80a11a760b0405786cf20d6403402a8d3f040600540108d4500ae355411f8cf909ba01b48e8868b1ab102be02b8d55004e0ef408140a18562) (ReplayFast.packedGroup 6 0x10dc21a810711f2233c45682c91205024e1768a570a8a150c0e284c5151a4abc1a286a50fb61e0c23a8471021a0adc0e8867d15160f3c1a287371e8215e475a801f08f6297c04987b5148a183c54382c914e9024e52f81590a06127c115833b125a024c4ee867715064c8c0ee885d05cd024e0e181331d8e031c43440178366131404985c10456005c52b892d05da2a3495783450d4a1f6c39a82d30575005e0888f41012608b411785c50b8206cc02f824f113222540da84eb068a07f43ee87db0f561cd42a582bf05760e140a1801701e6134a00bc0172201093e1c484e71022403c409939905ea1eb423d867d0ede1e1c200814501b20bbc6ea4093812604460d987a50faa044480781b503fb13ac1a286a68223295c08881cf85da2a32088c3450e65024e0d9805f098a115c0888a5705da2a341a285ef255e0cf435280930fb60b8439a8b348223017c1f485f10f6a158408881b50712139c8078813273231943d683cf08f61dbc20080d90c56109c12741b585da2c02088c5f107d21ed430481b31e82017c2bc84eb068a1a9c2698a950fba1f6c0ad815d0f561cd4807854b057e0aec44c8af7070a050c08885710de207740da86c081270d1c2628a5713ba0bb454685ef255e0d1435287db0e6a0aec33f901b1515017e0498a5700be17a40e787d505da4b5c54641cf8126017c0e781d187d629120e7c5e918e64c5c49640938126139c30c8ce308f6024c27383e9039e10cc02f862919c6127c30c850303a201ac0bf41d18c32139c67183e9039e0f2c3e987ad0f0e051421a84a70f121c8c287409380be17a41768b0109d649ec3ee879f24c62a5a02fc1b300be2bec04b82ed16020d14275829f0bf617c435287dd0faa1eac90181c504924ccc114893f25ee2a5a02fc09300be2a1c0fe81b3151a13a42f78541068a1a943ee87ab0a92071414f931124b610cc0e841fda67a2a1a049ca7500bf06cc02f87d30f5a1e1c40a87a51e8248b4273814519c60fa40e783cb01b200dc87d86df0da623e417281fd1211017e0d987d30f5a1e1c9c1810d102a1e947a0922d01260e24273861919c60fa40e783cb01b200dc2f8805f21f61b7c3728767087e109c21187b506e608b436241b3930e265c1f484e7036620543e981cf01b21e943d68f410f0e48b49c1814501263d9494141b3930e0c0c4cb85f109ce0e241f481b30f0a1e649c18471028a48b41e792830df61dfc17f84010ed61d7c187925f08f6129a187c9871362270c4cb81b30fba0ab499e89c885ff265c4c381b30f3248b43c29383028a4a0c37d877f0dee1df4379838909ce11c41e7882d10620bfc367858b0b1e10fc9ba8dd485ff261c21b898e836715e44cb85f109ce0e241f487ab0eda403c2009025041a03641e682ff012a41740d942ff932e0e242f8876d204a0fa4273840101b210cc181882d10624b0c93a8609084e270c21f8c1705fe1de44e48aa9028a1e047a090fb2539051627383892706051423843038be2265c273838907d220b441887cd0c323f2c9cc87990f2e1b2c2bc820d079e1db43c187df080240949c1843301b20514367871b03664b0c93a860913860bfc9d989c885ff17dc31d41b38366072a17ec4e70a6214cc24f843301490aae155851524d6040c0b286030a621194015844f253e326217bc23324750bd67918470820b400449b40fd81fa04140bb42ef96261e2a176c60510124d441a742e5a19a4cf41a742df8e560f8490442a3863207545fa40af81fa046a04bc0af14ae025c9ab82a6812f0a8c0578a5708ee0d7c31481f72746025a169c3030c9d02be057931712490b0e32e88931fb22fb464085571fbe0cc48b583b0815f0a8c1618a550bd60b4c16f8a53172602ba16fc2a3015e15e42c38a4d07720b7a169c7f512f90b0e05782a31012294c2c38a4d0bfa0b0a057c2df0ce6273418b822b069a2fd40e280af14aa202416940af862e0a8c30685eb23c2293490193730f4a139475887b50d6a0f9428184c7015e0b0216fc97d0546199c52988090f822952161d35103ed0a8e1518a5705860b4a151c2a314a10b0e0fb8a5105920b0a169c66714a50b0e1618671148d0b0e52b82a38c3a07da150c6430a6e0a8c1508054858307dc16089f115b90b0616081f705a60b0c4f642dd865a193a160d1fd03ee13f41608add05ba0b4c6b942dd81da2b6a160c2c126aa4e8c1af81a885a73d5456d893905a62b5c2f587f525e62642169c2ab0cce2b62161c2c30ce62b72161c9f103ed0b0630e8ad68553054411c42a58c2e3eba06fc22b01bd028607e92b68037006c050406b803601aa14ac01b09310a3600d835883e7006c0f941f1803607c20d5c01b03550a1e00d828682db006c0b64085803602120d4c01b035103b600d80ec8513006c2a9428380361682140c01b0b4509e600d828884ef006c7ba4275803626ba139c01b07e909c600d921080f7006c03d426f80363a4a12bc01b0529094600d8ba48473006c41f4079803601e2101c01b0a25080600d88f083f3006c47a41e98036235a0f2c01b0ff1078e00d88cc8383006c45c41678036110a091c01b09bd040e00d88b68167006c44b40af8036222a055c01b10f5023600d887680ef006c438407580361182039c01b10b101c600d885480af006c19340558036207a029c01b10a5014600d8eec806b)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec227844d016638745fa822125b902fe784814d008639a465980bf1cb6108c2158e5d1a96063c47e83670632010205fc48d22a61d2c1be83b28137010c734842b0e96396a02dc3d5083e164c175404380b637640218e5b017e061c0c98dbd1ca6026c0c88d4b020a05046bc8f311e120c740304105956e097470b82f10e95026e6ec805b017e061c6de81931ca6026c7318149034a1c2c7c781911a96026455b8a85227a094c7178e1704460bc48648e28817f064c1b34043820a390402181871b7a02fc6bc8dd9028200e40a8804f01364a040d28f9f0e161c3c7c78cfb228239ac72e83e304420efc89d80471912352c0718e2e820b010c0c38dbd017e35e46ec81410072054402d809b034a1c2c3888f8f228245bc72e8e6b22761a4c72582111a9607fc70b8e2f196e099c17891c6817f061c6de815100b632cc07b81931e62064472982db1a9602fc7148f090842385c15882c71cb209748b78df91cd615140ef40bf8132376472081471ba602fc1b2842504ba38bc72e81051c2d010e02d8dd90136398c0a48043029a064c79881870322394c16d8dbd034a352c385870f156e3e3c39e825904ba44ec7178e171cba0bc403b8e41239239aa021ce6307823764027809b1af2053c0c38dbd01e6064c77d92d11bb2026c7318149030e36f40d2870b1f1e394c0c88d4b22762a1472e80431c5d053e6bc80391bb2398c0a4814f25a23fe4088ce41041604420aec62902d9053e6ec803902923fe47208dd9029206b410d8114822304446fc405b9bb2026c02d41379bf2106c784409b819e06446a5405b8916398c2498e5b0782376423b851900b5008e04d80e100460322056c3c1015902ee0b685308047008c2fd83391cb6057400a82451bf208240708bb305aa02ec72c40238462094c0ae801501c232cc12481b11cb2008c735934704220ce416a8e5b0177398c6ec80db02920162011c15d002a0f841108dcd1bb204dc06d8023034a3904386815702a6053c3798d7925a202ec6cf41b187b22ecc9a383110aa2450a0aec0e1047e37e48788ccd04a60a441338e6b17660ce470b8e591cb606c40e6904f212101be06d80cf1c5e01bc6a541119c8232cc102820f0426385c71781111cd502767ee8e5a803300ec1ed8dd9013a32cc02581b302ba39745f881550a4a12fc733867b038636f407c8421023639041588018838704ec025803b08963fe468981ff0412011c0738e2e82bb06cc72e8dd90276012c01d809d02ba45bc735820d1ff905766bc81c502b906ce0e283db1bb202742948bf11b8235e40aece411f3e41b44b0409d81ba03540678e5d1a26352c206809c82b703745dc414594ce13a4544414399163c22098c629176504468358031071d043607c817c82170b6c6c640eb8dc61b1c23f83a88087088c1ec80eb0085042612081e506fd041e1ef9066820b085c11c40d9861a031e39e9340805b10ac01640a58c1a4d8a04acbed0b320cb416140858bda0424156408381ba108c895407180aa05b4038405f802e020c2a093ad0106005c27f801700be020c042809527662daa04acb6b13621f6c39a87dd0f5617bc04a80b9014a07143d940a58bde480c59a867f158e2f6c4f58c55020902563ee93c325cd021627284e90cca2e445b54083802e0bb40418b8d0bd24004042809385da2daa042c2ed12d208ac00b80b90a82494c91b8ac902b2058478483eb2786046c3a48799010e0d0c26a807d068e140c96a4083802e017c0419001122a02143ee93b2810b17bc9e1898e8107017c27485ef002e0d1435287dd010640044b193c31585020e02f85ef068a13a435287d508ae024c0ac87db0e6a1e0c3ee879f002e02e4042817702160af415f81310105024e930801e810b400400b40838bd2071415b824708ea0a14919405f836a15044cb80170bde017c05c829f2002020c49f405f95f617bc2a08997002e02e4800893f23e6017c142808380fa022c04182750109017e00b9001127e265c1a285ef00be02162dd89f680bf017c5ed8afe80bf161c5a9401780be06cc26280170a8602143ea809314ae0bb454692af068a1a92049c0850faa1e043b4805f002e15140d981c90a8600ec1f481fd036a139c8129383028a11c420080d905720f3c04986cf155243ec054809524a9024e1768908810b017c00b81b31e82024c04280a5099e06d2052c0850366017c00b80930a8a071c2a1803b014a22641f48f41036a13ac0fe84d30fba056c0ae876d0802101c1e680d9018e43ea052c085113206cc02f801701260fa47a08545038e150c01d81b509d607f424084d30fba1b5c0ad815d0eda1b1420084070dbe036487d40858366017c00b809307d23d042a281c70a8600ec27387cd245a056c0ae82ed010a120423d86d7014a11c43c287830eda1f6c81281fd01b243ec48486da810b0bb40d9805f002e024c7a0922d02ba056c3e684e707d215140e38543007602140528471079a1e143c1876d0fb640940fe80d921f62424063c6df0ec61b1436b84230ac60eaa042c1b300be005c2a1854501263d043e682ed0a06139c1f48541098a127c33e80c708021dac3b687830fba4e0c0fe810b05722cbc5c78bb1010a14040b440858592021417e40c780be0f3c24f85030366005c0e4803b0866031c0a287830fb607f429a8b6a818f129c3c487230a1e) (ReplayFast.packedGroup 6 0x2bbc0c18dbc807301bc6ec4009800e00446ec80091e623c9c6bc8bbf1b7900260a88011001212fc0048151000e004402183d507be39740fb809f264100260038009096a07da004c0111bb232cc00482f10d16015c344831d1c2e39ac065805b1e1201341038e5b1af20f0c77440098cf60b6c0038dd91c82051c0228e2f001202f432e8f091af201bc08a8efb1f3e03cc16c81851b7900260a88dd9008639a403c8d9700f639746a58d1301221c92003c0110046376402c8e6302a2001c1a78ec9192e12ec6a383bb07b60f7c1f18e5b1cb23974735804f007a03740468f27026a01046de802f04b6374c10882071a9638bc0fa8e16800f016473181510022008c6ec809b07aa018433d874b05b6001c8b790490d0a02fc7208e591cba051c02283c50e2a38bc1fd807b1a25001e02c8e631bb201bc04d874b00c20f540a88e6b1916020c7848d79007205040d2870d0e1e2aa437980c306ea396423783c91cce3fe4033852b000e00240058e171cba459408782f11a263e7c10a8dcc818700448a9409b9bb201bc02c8e6302a2004401180431cb6013c04d8e5d0a660efc04f8f311e4e04d40208d791b7a00c40d287150072374c385871107ee3fe46a587610efa492c0ff843f1cb20dc41fd83a71a261614060cdcd07c639aa04fce5b077e013c6ec806f02a20044011809f097e46fc1f18e591cd600f41b880831ff2051c0a08e411af20bc407b855d1c2e15d427d8175210e1594689855b0ef60fec15740838426081c041409f85b637640378151002219ec25a808d22de1a147208147008a0694717870b1e0a01ec7c7809f1a2502366ec8c8b1e1235e40a081a5011a1c3a04dcdd900de01647318151002214ac8e680bf1cd60f0c04d81410082050c6bc40bf82a200448e6867b1bb232cc8b780770202390400a813505b6011204dc0591cc600446ec81a50e1e026c7988f2702f5026e0a88011239a19ec6ec82db011a45bc03b809b1c8102367358c8b1e1235e401c8cfb00ce020e72082f11c2d016600880231bb2010c734849f0292016429a828d0a6205b40a7844f089a06c409381a5076e011c3888e5b03fe0f0423c912a80b337640a4849f0022008c0218e6902fe0d3c02c8d7925a211ac7338fdd1cb60f0423c84390f121e3c3b0877d07560e941b791250106397202ccf31202a3c22008ccb3017e01640088e5b09220234060817f25a23c2418d80f7017a0b2c34840c1817e07da04fc02322b2352a046c0111cb612440218dd900b2398c05f8477004632cc04683f701823974206840b02fa060407f81f7120a0b2c04f40c182920374252817f1bc90236008916b1cb500466ec80591cc6052405f847700460f0457c87890f161d84554880d074a39641b78011011a39741ec83951bb20fdc2068be71a25023623b802300b2398c1e08dd9029202fc0218e6915f21e243b083ab074a0dbc4068e590f1e1df4041c0dd010610fc21e858507ee48fc7354059811a0162037c0d500de344a04dc04500290236099804080b302fc0fb817f063612c40118dd90186397409b8dbd1ba6352c072818f00b2036c717808d06cd01660618e5d02a2008c6ec8137017e123472d8487018207dc0bf8dbd1ba6352c47e81ff01ca0c6c027809b1ff2016473383c31cb239ac2058201192904de0618e5d004637640c18d4b019e026c733817102e624cc6bc40c388ee12340618e5a818332cc01c803b026e35e205fcdd9018235e40a08043017e14d42468e5b1cba11dc061c3bf0046376427987150e160fdc3b0918f22c239641b7924a818302fc72e80430a6a123472d83bf009e121c6ec80dd0a6632cc07b82cb1e1205d40998e410836344c0208df9006e2d6a05fc043017e04cc14640bf9bb2053c2958e67013705442468e5b08ee04cc04d804182a237646598147028239040208d788137008c6ec80431cd2069438587111f1e1c8c28684c91b7a06140c18e531a96030406183c304b239ac03b8e2e8047010c73480bf0136008c0c881b3091a14ac72d842b1a96060c0bd41b39bb206440a780bf004611dc04d80431cc614c40b68b0d089a430c72c92d1078e334a011c09b1bb202fc6bc8141008639a401181850306394c6a580cf085210ac72e8e5b1fba0f4c1db909f1cb21c2c7c781b11e4e14ac73391bb001a060489e80e91c2e07ac6a341b1851a14c40b68127075e02ca011c09b1bb202fc6bc80431cd236f40798191029e3bec0bd852b25a205dc27d8fdd0046396c2158d4a8323026c0218e691cba14d421184291cb6352c030874b031e406a04dc0bf1af237640218e69013606446de817702f603cc0d88e5d01ba108c2148efb1cb6352c7ee80e125a2325c6a341b19af2053c67a8e651df60f7c96841918136010c734818501fe060c0b28d4b114e10a49c686bd1cba020409a409b826604a46ec80bf1af2050401c80431cd207dc0bf831b0322123404d8e5b1a96108c72e814f01ca23f450e81a503fe080438884f71cd506466bc8e6325a211ac7338191075a15a47598fe8832339a472d84950846117c8928e5c829f32cc06d80d5019e38bc6898d4b004643c4204841104c502fe0a680f71bb2010c7348cb31e1202f405f8e63020a3cc4146834f0d221a3416584911cb6108c0568e5d0196080a082c0431cd204cc9c69015069e14d4994853102da)) (q (ReplayFast.packedGroup 6 0x2de20fec2ed151107d61768ac483df0bb459541eb85da2d8a0f2c2ed1691077e1768b0883bb0bb450f41db85da2d720e8c2ed147107361768b1483930bb45c141c785da28d20e1c2ed12c906fe1768b8e83670bb453941b185da25a20d2c2ed165d06461768b8683170bb4593417f85da2e320b6c2ed1699056e1768500829f0bb457e414385da27d20a0c141028639bc2358d7a828711b42348d7e828335f473b40af8d3602ba09fc2ed118904de0368139026e27c475c41398cce01b209bc66d12f104ce29882390a650486191938906a2467208fc05f137104560a8839682232a7c33689e080c34c8c97f81ef117501660308058821f0d4c5ec8f5b06d1042e0b19248820b0a8c080d2470c0e02e40b382f704e103fe5e78f2080d70f8c1f0806a81ef055403940f392a6072a000c3e100021162077c639215903961128f30819b05049bd40cb819a032c51540cd81ca27f406687b91449039650b80e50a3619c451540e5942e11dc0668a25051a039450581e30c0613c40b2802b089e113415584bf02a23262072ca17019a289435b8a2b0a0e0394514879326262752072c0cd267a2892066ca17019628ac28d935506be0a32065ca170ce227f428c8667144e030e256828c818312b402b40bf835214da04fc32b0652011a040c629010102765a3805f16ed026e0a9924c811b020c74484e71951020e275807f89da0b0203cc16d0a6d005e00b8a7c80b7016c227844d004d01be14f84e506da019e16483330662019c059916f00b5019e19980b3054101865d580ed0a4a1adc295849f00c60b2403084f100ce2d345808a8d165e3f2c5be90c70cea2e1a033c2c900c6127c29580ed00c213c4338939d16120a9c5688fcb1635018603080ed059213c4550406181da149435b82c9165e13c47c28b4c80b714dc02ccfa50351015e28c80ba808b0d14003404388c60e02020c0f104fd00fe326868e807319340df403182720b5a014c3611a89008e5be805f1699006603b82390d29004625a85a90d29002605c8247179222041ec8072800f001c6cf80091af204e46ec806f027d002600480071b3e376409d804b0022398c00c8dbd004601bc8af9131034a11dc23f82db0e1a1c3c3888e5b052a2aa43a9878d1cce14dc7ee83d31cb20f1c2348ead0ffe449c1848d1303fe390407480508047376400880191b7a008c73381751a26001c8f18d9e8047001c6cf8e63027607dc2348e59004600a469440239cc6001c6cf847708fe027200ccdd900de00240038d9f0276062c6a581a50e1a2aa40b788ef1a2500460118e5907b637640378155000e367c09d8cb3007236f48af81a508ee1c3c25f873d0cf600448b786851c8204441c582b1062900466ec8155002200242948e5d004639641ed806f000e367c8af8477097e04ec0d28711009632cc73583cd03b637e402188d30ee600c408d83db02aa12fc05e80071b3e32cc1d1841b209237e472d83bf0031008e6ec806f000e367c011847722be36f401cc16f0071008e00480110a5239742928e6707f20f146ec806f02aa001c6cf813b007205bc6de9131034a1c5463a870d0e2207fc3a9877d0046095472d8371084a0e346a5858b018100e600480110a5239742928e671bb201bc689817d000e367c09d81a50e1a2aa48ca818b1a9500460aa80071b3e376409d801102e205d46de8d1301aa32940d284770e1a2fc40838aa91cb21ac472e401183ee24140aa8009000e367c6ec813b009632cc73380391cba0374008864b090a12ec5f883bb07aa0f8c72c8e5b1cd61a3c01e837107f2010c6fc820d1fa64a8a008c1f7120a32cc01f80111c8100fe01c8e5d02aa001c6cf8dd90276012c01f84bb17e20f541f18e591cb639ac01e821302b500fe6ec80391cba037473380071b3e11dc8af8dbd02de344c1fe8040807307dc482817f02aa00240038d9f1bb204ec65983df097611dc24280111c8200e490f80f91b7a053c8af403982aa0ac405e841b00f2005469c80db0df1004618382ca801337647348011001207dc0bf831b0072399c356803f08ee3b7c13683f700de01060038d9f027606948af81211b7a05bc689403f8072399c0aa80071b3e04ec25d8bf107760f541ef8e591cb63974211803e8073001c6cf813b009605c46de81751a2600dc06a8ca5034a132c89884770e1e1c4472d803900461b4a008cdd900de001c6cf8e6902760694385870d0dfa2aa400884770906396c0209131023e36f4006817102de399c2998d13228e1d9472c40418012004423b8e69000e367c2418e5b0082376409d806f034a1c4402580391ff2008e0aa80071b3e012c659805d004639ac10981db1c8237e4021c307210d010601e80371cb2344c3b281750a6500e60118e6b07920f3472c87651cb9008e16d80071b3e45bc35f80cc8023001c6cf8dd9027601bc0d2870f0e7a1c34554870b0dfa00240aa8cb322be400c6de80ef001a05c40b78e670a66344c8a383df024239641fb811b09c60ac40088421097e3904088867b062900461fb916b000e1272004c0071b3e37642d68009051a01bc0854009800e16b47318dd9000e367c09d802900fe34a40068dbd02de344c41280d50721001e00880071e62053407b8009020a3c22003c0391af237640048e630292001c01180411a96427c3738efa808337640038d790072) (ReplayFast.packedGroup 6 0x3d487d88b5105d00b60168d01178e44c401dca491a1100b68f3870d15521c2c37e80a921fa0034417835305c642c46db401d800a08fc0188d751b1e33fc06a81a30e1a2aa405490fd0122362c0c48d2c801f0b6c6a88d60800b0a3c14c8031000e0d8c00780051b1e371c09e82b30416007418687390e761bf438d81cb002620ba00ec2db1ac2312c0564005800a06240188007028e007401682db02de147c0d6870d0e1e2aa439e803b0566082c186403b9a7623bc683402d803a00c40a3800f000a0624005829d051e0a64003835b06c60634016803b0566082c02a8c4b018e00a408c80cf10e6011a016c147000e365469d8e0f019e02648f38e030e161c3c39e802d14d637cc1718d8d23460c3428582b1041d00b607c8c4b03f615ac90f869502e2206a00ec00f000a0624018800706c60b3c02a8d951a763e446b5400f830a001614e828f05320d8c00782b124da20141688c4b059e195c08c8047003a04d40c78193000a36cc6e38dcb1a6a37ac81587191f1e034c6f082a907a61252002c28f001e201400e818f00160d8c93682cf023204d423b819305a20a6414e8047007e0eec0188c4b14d6051c0298ff9007a00ec0028e011b6a34ec707802d07a2380a029c51f1a8205d4154881a803b0a3c007803106c60a646258a6b056200746c78dc71ac204f4063401d85320a740078363059e046402383bb051e00c46258a6b0562051c029803b018e007402682e3059a4d1467f80cf21e200a200ec031001e0ac41b18299051e312c535814700a6031c14e82cf0232011c1dd8d99003a342411e82cf05a220143d8811902ea011c1398e25007e023404b866d0289031e18687390e761bf438d81cb2056004c4178d9880a7051c5358d951b6a37cc17187050615003e14f829d051e0a64018800706c60d4c0078053015a051c02a8d951b6a012c07a82e31be606f498f81fb006600bc2af80c7056a0c146b5811b243e1ec40448e07072a380401e83c701d63fec7018ef11c09031e1a98299051e07ec07a829d006204dc33d80c700ca384494091e70ad60a0c6b5870b1c06055437e86e31c0d031e0a380c706290156018814706a60a7c14e8299000e0d8c159820b026e19ec02a83150e761cf438d870f039640ac77a81a3035e037498f8e211a1203bc05c845a815b001c6c78dc71ac204f4159820b263e04dc0d7867b01e5014e1a9803106c6063c78480531b66371c6b3826b0b6a06bc7c98dca80a7001c0a380fb0566082c09b867b062a1cec379871b01b2072c0d7931e801f00c40038053031e3c2400780ad01f736d469d8f8b1ad5014e1a98007051e00c407d80ad1b2a36d40298c7f21e2341a056c2b3015903ee6c78db31b8e04f407a82b304161d0433d813681b3072c8158013221a35b2007cd671b66003c6e340ad8416051c06c40539b8e365469d92cf1b6900c61b18dd1027e34340298189031a06146a28e4f1a6e367406781a30e161c3437e86f3013239140188cbd02de35c2018c47702de05cc6b88e4d0062093a04cc0cf03461c2c37e842b09063df4006900280a70d4c1b18dd11b7604746ce818f0326351472780cf00a602645929032813310ac3a58e4480a70d8c6dd811d1b3a063c6a280991ba2033c0c98e4f01f60d4c09f8d0d1c920a340a48905015a1c945778e451c8e35c409583d3029a014a08ec3631b76374409d811d032a351406781a322621c2c37e86791a51093e7ee8e42823b0d8c08e813f261a343209fc3631ba2035409f81a681f70d8c6e880fb034e374468680d5027f1c3455490fb015236ec04881891a8903ee14c80e701f6015614f835306c601c402a828d003206349298f6281f70a7c11f8363000e093c07d80ef05a204fc723424f853e0d5c1b1823f1bee039c6e88353034e02e4386845b0e36391c12782b104fa40ac70a424f853e001c09fc0b9027d03be073836301de1a5201cc2e9007107869d28f61198a4eac965825504b20d7c4a28b1f06ce0c8c500824f03c20d2470d4259998a4b2c12a8259274a2c4212cd3a52756406c8028255259607344a1899b0e4227ea12ad3a51ec219d466286bb0a06465c0ed8b590bd62abc5988f2103ed06ae0d58d3c84a710b44ad42518252066a127cc9703f5016e345805a845f014c1178f14807f03ec1f1803e84971ad41308f47012d0926156863f0581091e14f865d0aaa16947da939b07b61a3c2278026818712b412880c283df1a1c3f383450b863d742de408583de0214036c04500d90916115834d2089021612281ef09a22b3c2f5831b048e0a141478299128e18441258433010a18cc40087c304922cda125c31b09a201e41af8b2d0ce64bcc501424989ca13b408082a6848f0c6c2688acf06da1854501808500f20d7c3398b2c810b0cac19481ef02ce2a7c1538b6d010a494458c4245853e091418d828706d9091614f85fb24b619040ea81d91bde0d3c30a80be847302d49764231853e455a030d30926160182117c36d053638b2116ca7502be024a074c0e907be009a112c62900ad01fe9dc807f14cd088e0aa823884430f8c0ab8046829700ac017814a82471454091408d85da0232052c2ed0149008e176802284370bb4125414585da051210ac2ed0fc10846176825e841f0bb45a2420985da09b2103c2ed1645080e1768aa084030bb450241ff85da))) (q (q (ReplayFast.packedGroup 6 0x5c191802317da19d40c840178cd606fa006c0170366003400b89f1039d005e00b801f8052047200bc017001a29d200bc9f1002e016400680c106a6301a00bc00d13e2003c534801f00820a9c00686751506004c0068095002d007e2f5800d13e2003c534806706a601141a280a9054e499404b8159020a007a054c00d13e219ac5454067801a301a022c00d25e6261a015c0e70056004200cc0a901aa03240728884801b03bc97980ef17b60064033800d008a0d1406b8667125501160918115001a00644868067069a185c125400d8246140c0068045020625fa022c04500cd03761a99264803303bc00c81f301b9006607781230032199c3378a808247048c1a680ef01ba249c0f9866f14d9048e1a7806701de048c0f78671054e039c79487e70d92260419b820924f5048e33882a701de10c400e8a60822b003c4bf41038a1225ea077c67301de25ac4e98103001e2742081c067068a272c660809681df19cc009866713b100fe077803e80cf06cc03380dd8ce20a9a00cc32301ce328c12b829300f2037400c40678082199c0fe405980b2019c00840f381ea2a62019c033029501ee5038349129100be25a868900f6023a015c32101e5003e28a800da60600340f1802b001e180c8db934c801f00340b2932a801b1a6c006810309e20594935864b0cae14cc298815107be04548e6835d038207b41cd400d801a1a6c278926b0a5e192c0078114801b13c4091802b005e46dc0b2800d1a9e05ec0b5930e823b27c41a74113822619cc33b8b84822728b451b410f81ea01c207bcdbf01ee0052084c1d303d101fe03f81e503fa139c0a741058b8a0d0207dc16502b50136026804b1b3100de01b8ad281f3362403840f7988201c2029c80100a5016e2ef860a803718a400d400580b6001207ac29f000903ce117800481df08e400240eb848e0012021c0430009011e023800480d718a4035405980b20012037c06f0009019e033800480f318a403c40e79f4a0012072c2df0009018e031800481bb18a47b140d9850e001206ac94b0009034e2e88004819f08c400240c986ee0012063c1f90009030e14d800481833c5400240b38166001205ec555000902ee2ea8004815f169c00240ad8b4a0012054c61f0009028e2fd8004813b18a43134099889e0012048c44d000901c6321800480cb18b474a405792ba017c4a8405582a602ba029c4fb0209011e14f8c9c80870a7c7af40418a32030a01fc227044100ee1f9804280631a6c104402d82263a1a002c005152600b4018803b0a12001498b893d069a00fc3388acc807f001406085191cf60d4c097403b93e2001457d403180762e84018403b805200c4002867315f500de98181f680630014160800513e6003c016c00503ed00761a98ebe80230db40008366801f0d4c14b92ef062e0682002c01d000a134433384ef13e2100c4f892f31386003c1a28b4706a613444f8801102b249943358b28802327c4007874d158500164f8800f01da03040098037005a027432e803b06460d4c65180312712306c5f680110ca212dc12b807b05f60e2c0028178807727c45948679146500de00992ab024614540b2835706a600ac0178603017646dc94f8198805b03045ed802c8063328c1a98323002616cc17c919b042e3c2400c813300e2061c0738178805b19c43398a0080530d6c0f0401d803a0d3c0f0835b003b2d9401489ab005a255400e88050ce6286a00ec00f0c2e08ac1a6801d038a07645a885ef1fda171c67887dd0faa29bc1c187a11e823ac422b8b0f054a1334599402d805226ac16e834e8053003c3398a1b068a007435187d5048a2554766834e803b003c2748b3309ca00a400e8679143500761a9801c80533b7c588401d869e007400784e9166613b45378b0f07de13947f183d900520d144d580ab06f23f02014d00112aa003c3398fa7143617bc5a891e1003500760f08b64801f07ac0078029095e12ac00e8519021e067a014c057001d00760078519001e086c25680ba801f062c007867102fd003628a800c80272a640008c92801f062c1ad8254801b05940ce400582a2061c09940038ce20802000c353001e02f40008185000a08fc006812900e608740bb817d058a000c15483db0956039419a8696801f0004002823f030a49c2006cf3102ed000e0008193051a40141a74001803a001411f829f051e00c46ba821d000e0d6c1b1800119de000c623800f1a0634d401b809101521b7c37a8701185a04946b38477001a37b40098fcd0ace45b41bd824080270f8c07b400d8096084c60e8dd71bc2088c6f14003809608fc00391e70e161c3438786fd0e2e2aa4379873d185a00b401d800d176e33f407c80291b1a20bc23b8003002600fc68481b721620bcc02082131a42191c1348109051501067fc88a1061a128c158921f1a3500fe23b820503ce3fe42af83a107760edc68b402985b60b8c8588d08801b1c34554870b0dfa02a40068091105e0b6c8588028807734044778d2e805b2f1c89890fb0075000600e8005047e0a3c0188189005a000406a8d0106a642c46848caf06150006002823f005a3b2c0328189003a08ec14f829d051e00c46ba821d000e0d8c623800f1b66378402080f51ace1d040ca80c90446028c39880bb000100b60c4801d000a08fc147803106c600b40078d031b66) (ReplayFast.packedGroup 6 0x42c058817702ba05542558011013e01cc03340338022002c11284ab013e12bc24b807300ce4c5c05a8f0302c248e4049803311c5019e05a8594805f003c0054007805e00ec00682490fba1e7c01d800d06a6001c1b48345050a2dfc487403b89f602e403d402f8386199c01740098172139401d8087011600d414c800903ae019c08d818080cf181c05c8f0d0732107201dc0b909ca00ec0868180807702e4272803b030203d403e80350236022404086070172019a03ec0b9006a139403dd23702fa026c008406787da2f241f881088077181c05c803509ca3c340d5839300f900d6272803b006a491c7a58009022e07540804035802600d400692f3011900ee01a84e504123d2c08c8009058e004201ac00f09ca01ec76f816500ce045c08c8bf1097600040be83d502d602c401d803480f71394983401f803e01ea049c01f022500de00f803680af007c02b408f803e047a03fc01f094101d600f8c7a80df007c2174069803e0842033c01f04f1019600f820e80c7007c4fb405f803e28ba02ec01f1291016e00f899e80ab007c55f404f803e2b1a026c01f1695012e00f8a068093007c4d34043803e254201ec01f168500e600f8a148063007c555402f803e06c2016c01f163900a600f8ab88047007c57f401d803e265a00dc01f15a5006600f8af6802b007c49f400b803e002c00c80150ce62ce200ac1f7003219cc00f801b002a024c4ad822b10562ad200dc01f120a006400a867305ba017a00cc01f001607dc48280231412077451084e9003203cc4ab89e48033007c00a802303ba17bc0fb800b141228844b88345172a2792005c00b00260d3a005c01f003a00a4005801b068a007c00a85ef01460d3c0fb80e7018e003400c815f082a246c97c87dd045213e200dc00b014600744cd834f008619d44d4400b803600340fb8015000e00b45b6800a805b007c00e8029812619c40e6401d803e005422e81651f823b7c77b800d09ca173c1f285e303ee007491787dd055a085200ac01500472f6c1a74015869e00540098029005a008c4db89fe8047180432e8023053a02d412685e1046608d407e80750376303a011c5ab0502008a016c02d005e006c300802d003e00344d88a21045a007c1a285eb18aa1a944ad87dd1ffe1db40538ab3156900be01685eb005e00c400f8a210b9619dc5af4031803e26c4800891b04a500be00f8eea805b03d406780ad017a01c467a8f028053007c065867316ad00561ee801f042a0d4c00f809306020c6c19186710cde07340ed89a1096612c4137400b868a262a000c00102ae45bc005800122de043c014800101761a240ab916f07be041c14484bb002a02cc0378325065e086410f8eab1d1a37a420f838b009a35a41e48417256500a6000815707b612ec03180eb235d002e8e6810e8003055c8b7800b020e00a425c8f2d00ba196c8df8525001a000416d802d02e205cc033835318ae069c1cf870b0e1a1d847c78aa9005e361468c8e75019a016c6d581831aad00be1cf8ab1147e10d40178d171a2a33f402783711dd216141d3402f87f63b0c6c18d53019a060c6d3402d8052002c0ab805d097245bc0838f2d0a4a00049798353033a09947aa90f08003196c006852502ae46fc78982b100023cc4793813502ee06e411f8ed901ee3bf46c44001805a066c0008ed91a66005407b85c901b6132c032402d82e205cc0168de11b5636141cf8bba805b10ec0168c6318b60fec078927f1a0500b66ee8d831776369a014c32302ae002c083916f005213c427d80ed0a4a02a400b802d0002038c688402d84061722014c32d06621a240ab800b020e45bc6e083db005213d405c86070fd6173407e841921b20dfc016402982ae0cc4764854f06461a24005835f22de056c34d841f005203ec1478001065a015434d81770336135c26c8243051600e42ba809c80531a24191800b02b61a6c20f832d00aa37041ed83bb02ae0cc4764810722de3b646c48d3306d2012c01485c909ae00b48dc8357032a01a406880151be23ba2014c36900161a24191815b0d36107c19680550a0603ec9a6835721e205da005c0290016029419680a9016e023a014c00b02ae025c25f400b82ae00a48e684b9001a0d7c00592f3001e023474f8435022219c463d400b82ae00a425f83db239a12e41dd805d1e5a45bc716800d1a3a003c0178e9f1bd23a347558e97086a069c38587611f0e002c7a98e2504ce43c2005c00d1d3e10ec7558e8d1bd234740058369047e38341068ee918ea361c7848dae805f003404180170cce01fa014c32d005203a40474029805e0cb41918689001a45bc7a980310a6602a425a802914f6492c01e8cdf07fa02d47b5403d9fce3722014d16f1db20ffc1fc8f6b01c2355c0148cdf083e0e2c69987cf01f100a61fc8d57009200f476c838708de362461180a11a66336c0148c84806345bc0fb8dc100620f6c1c58094805f0cb4191868906be055c000802f051e246c73c820900620e2c98340a9896a009a052cdc1012f02e41ce4095954e03e2033ce8f1a3e0fec75040458cce19bc10381f1039100a609d92b280471974008868d0b52009a00bc01f014a007c00b8093003e074400782110026008c04a86770321005e006801f01263d5400b80dd036a06c4115800f02da17b43414017803e0694049800f25e6)) (q (ReplayFast.packedGroup 5 0x26006800b00060db406c80d300e2185401f80be800f000c00380f50012011a006c00301e900260058003000e0024190831f016601c2003c00700060304001800b05620034146801101863c4a006c00b0006002407a807101220264006801101860142006c00b031a0a540bd40098016000c00480110642055c14681a902a64ce406040098022001c1588003044e38b40604007800601640054003800e004c0048003002d002600c800b000e004c004800f0bd6000c020931700b6017400f842c8013002400684ed001e000c01b8082801f003c004800d005e002a007c007002611dc2f58003000e4c5c00c800b01da004400a83330662000429880790a0610cc0b3800d001e006c1a3818d02fa029c7888049085a010a00dc00700220ccc1988477000201e4001810b236e003c0b3836921ae01cc666813107a637fc02b801b003a3c249268196803b000c0b4834900c9006e73b81411ce23c240104015803a018c62a80148007000c005401997b6001a001c0070082003c00980030ce2077c01985eb0ce63e9c4fc80231281000e0058007008200645ed8002803300640038041002617ac33892d709d21f544ab8457131219cc5ce89e1004624ba00cc0070036009400686711e6e00645474025800e002c009803a8037001c5ed801a8047001c191825717821a540908079024e01da001c6730005006e3398142803301040054007800e0064306800b001e006c0f28023004a070c1a6822b03ea0fac85e87a10fd10096003801b004a071c0058019239e0112012c6730031008e0058007003617b42f4800d03fe02ac01d401b8cce00660038019002f005c01d800a8033001c9798068800f008c005804d003600b40038497062e201401a91e100a60714006812d0049001e014802d0046002c007804d003617ac3348007239e0062014c02d0016003c02680290faa17ac01d800d07d231ca016c0230016003c026801b005217ac33487d525e600f402491cf0086037c0ac9253001a3d3c0184019803203fc02a40298bd649ec01a8009001a13ac8528048804b00a49c5802c80370134005800f00de00e41ab804d0016008c2f580750c1e0fac00d92d70cda3c8496687dd0faa140c025879f1e824c2c9848669253a017c0ac862300c20674128806b046e031465a88de8037013401c807500364004006401b809a0d5c005800f00464e2c124801b0cd21f7428c80190f3e00940304039804619b40268023001601fc03a800f0bd600e40318da125ad0136333802280670d144cc402f801e020a011c5eb00ce00cc042802f009a008c966804e80cf00cc3388084806701b4005803302c6) (ReplayFast.packedGroup 2 0x4400380090006002c006800100e20264048802704ee04da000c0070012000c0058001000a04e2000c003001601640048007026e0024003800f00920024001800b26060044015800101221482007c0070012002c0068003011e00ac04880af00e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28079 : (runProg 6 (evenMask 217) (s28079,get4 s28079 0) p28079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h59 h64 h78 h79 h86 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u93 := (R u29 Z1447 29)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have good : Claims4 f s28079 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4234,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z5477,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1945,Z6190,Z1945,Z1945⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7545 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4562 u48 48) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1180,Z5699,Z1180,Z1180⟩,⟨(R u59 Z2206 59),Z6468,(R u59 Z2206 59),(R u59 Z2206 59)⟩,⟨Z3072,Z7800,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),Z4726,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1393 u123 123),(R Z5788 u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2395 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3425⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z5356 u48 48),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1706,Z5865,Z1706,Z1706⟩,⟨Z2671,Z7143,Z2671,Z2671⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4291,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5493 u48 48),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1979,(R Z6254 u94 94),Z1979,Z1979⟩,⟨(R u117 Z2843 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4599,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1226 96),(R Z5723 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,(R (R Z6530 u64 64) u128 128),Z2245,Z2245⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z7841 u64 64) u128 128),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z5220,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1426 96),Z5808,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u79 Z2446 79),(R (R Z6883 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3495⟩,⟨⟨(R u79 Z757 79),(R Z5390 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1773,Z5986,Z1773,Z1773⟩,⟨Z2700,Z7259,Z2700,Z2700⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4356,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1115 86),(R Z5658 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2056 u48 48),(R Z6340 u80 80),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2909 u128 128),(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4652 u48 48),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1316,(R Z5747 u103 103),Z1316,Z1316⟩,⟨Z2293,Z6622,Z2293,Z2293⟩,Z3317⟩,⟨⟨(R u4 Z557 4),Z5277,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u29 (R Z1472 u25 25) 29) u61 61),Z5829,(R (R u29 (R Z1472 u25 25) 29) u61 61),(R (R u29 (R Z1472 u25 25) 29) u61 61)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3586⟩,⟨⟨(R u65 Z854 65),Z5412,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z6052,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4512,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1156,(R Z5680 u48 48),Z1156,Z1156⟩,⟨(R u121 Z2125 121),Z6406,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R Z7760 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4688,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u59 Z1348 59),(R (R Z5769 u48 48) u106 106),(R u59 Z1348 59),(R u59 Z1348 59)⟩,⟨Z2346,Z6674,Z2346,Z2346⟩,Z3376⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5307,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1598 79),(R Z5847 u48 48),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u59 Z2618 59),Z7047,(R u59 Z2618 59),(R u59 Z2618 59)⟩,Z3642⟩,⟨⟨Z935,(R Z5455 u103 103),Z935,Z935⟩,⟨(R u68 Z1863 68),(R Z6130 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4242,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z5481 u48 48),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,Z6210,Z1954,Z1954⟩,⟨Z2806,Z7561,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z172 68),(R Z4572 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1206 u22 22) u32 32),Z5705,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2220,Z6484,Z2220,Z2220⟩,⟨Z3094,(R (R Z7807 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z436,Z4731,Z436,Z436⟩,⟨Z1403,Z5794,Z1403,Z1403⟩,⟨Z2415,(R (R Z6817 u64 64) u128 128),Z2415,Z2415⟩,Z3441⟩,⟨⟨(R u79 Z745 79),(R Z5364 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1729,Z5869,Z1729,Z1729⟩,⟨Z2678,(R (R Z7172 u64 64) u128 128),Z2678,Z2678⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5497,Z1023,Z1023⟩,⟨Z1986,Z6278,Z1986,Z1986⟩,⟨Z2859,(R (R Z7632 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4608,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1271 121),(R Z5730 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u48 48),(R Z6546 u94 94),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3205 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z526 79),Z5253,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1431 96),Z5813,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2485,Z6910,Z2485,Z2485⟩,Z3505⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z5398 u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1789,Z6006,Z1789,Z1789⟩,⟨Z2706,(R (R Z7277 u64 64) u128 128),Z2706,Z2706⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4366,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5664 u106 106),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2071,Z6350,Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4664 u48 48),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1329,(R Z5752 u103 103),Z1329,Z1329⟩,⟨Z2299,Z6634,Z2299,Z2299⟩,Z3331⟩,⟨⟨(R u4 Z564 4),Z5284,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u29 Z1564 29),Z5835,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2582 u49 49) u58 58),(R Z6999 u94 94),(R (R Z2582 u49 49) u58 58),(R (R Z2582 u49 49) u58 58)⟩,Z3594⟩,⟨⟨Z879,Z5417,Z879,Z879⟩,⟨(R u4 Z1834 4),Z6078,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z7417 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4526 u48 48) u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1162,Z5686,Z1162,Z1162⟩,⟨Z2147,Z6422,Z2147,Z2147⟩,⟨(R u59 (R u57 Z3001 57) 59),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u59 (R u57 Z3001 57) 59),(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨(R u68 Z373 68),Z4700,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1369,(R (R Z5773 u48 48) u106 106),Z1369,Z1369⟩,⟨Z2354,(R (R Z6688 u64 64) u128 128),Z2354,Z2354⟩,Z3384⟩,⟨⟨(R u78 Z634 78),Z5312,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5851 u48 48),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2646,Z7087,Z2646,Z2646⟩,Z3671⟩,⟨⟨Z950,(R Z5462 u103 103),Z950,Z950⟩,⟨(R u53 Z1879 53),Z6150,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4254,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5485,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,Z6224,Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4580 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1212 86),(R (R (R Z5710 u48 48) u103 103) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2230,(R Z6494 u94 94),Z2230,Z2230⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7817 u64 64) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),Z5204,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1418,(R Z5798 u48 48),Z1418,Z1418⟩,⟨Z2428,(R Z6845 u94 94),Z2428,Z2428⟩,Z3472⟩,⟨⟨(R u79 Z749 79),(R Z5374 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1739,Z5954,Z1739,Z1739⟩,⟨Z2689,Z7209,Z2689,Z2689⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4311,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5504,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2001,(R Z6298 u80 80),Z2001,Z2001⟩,⟨(R Z2881 u64 64),(R (R Z7659 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4624 u48 48),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1288,(R (R Z5735 u48 48) u103 103),Z1288,Z1288⟩,⟨Z2276,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2276,Z2276⟩,(R Z3209 u94 94)⟩,⟨⟨Z535,(R Z5260 u103 103),Z535,Z535⟩,⟨(R u96 Z1438 96),(R Z5818 u48 48),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6934 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R Z5402 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u103 103),Z6020,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2713,(R (R Z7292 u64 64) u128 128),Z2713,Z2713⟩,Z3795⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4488 u48 48),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5668 u106 106),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z2077 u103 103),Z6370,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2941 121),(R Z7739 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4672 u48 48),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u94 94),(R Z5759 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2319 u61 61),(R (R Z6650 u64 64) u128 128),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3352⟩,⟨⟨(R u68 Z581 68),Z5291,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1584 96),(R Z5839 u48 48),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2602,Z7013,Z2602,Z2602⟩,Z3620⟩,⟨⟨(R u86 Z895 86),Z5446,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1848 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4538 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1169,(R Z5690 u48 48),Z1169,Z1169⟩,⟨(R (R Z2157 u41 41) u58 58),Z6434,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u59 (R u57 Z3011 57) 59),Z7778,(R u59 (R u57 Z3011 57) 59),(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨(R u1 Z389 1),Z4710,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z5778 u106 106),Z1375,Z1375⟩,⟨(R u78 Z2378 78),(R (R Z6708 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3412⟩,⟨⟨(R u78 Z685 78),(R Z5320 u48 48),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1663 1),Z5856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u123 123),(R (R Z7127 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3680⟩,⟨⟨Z958,(R Z5467 u106 106),Z958,Z958⟩,⟨(R u117 Z1907 117),Z6162,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7499,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5489 u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,(R Z6234 u80 80),Z1973,Z1973⟩,⟨(R u53 Z2822 53),Z7603,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4587 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5718 u48 48) u103 103),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2239 u123 123),Z6510,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7831 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z478 78),Z5214,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1422,Z5804,Z1422,Z1422⟩,⟨(R u79 Z2434 79),(R (R Z6873 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3488⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5382,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1762 u106 106),(R Z5970 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2694,(R (R Z7226 u64 64) u128 128),Z2694,Z2694⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4340,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z5508,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2040,(R Z6318 u80 80),Z2040,Z2040⟩,⟨Z2904,(R (R Z7681 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4644,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1305,(R Z5742 u103 103),Z1305,Z1305⟩,⟨(R Z2289 u106 106),Z6582,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u4 Z548 4),(R Z5269 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u29 Z1450 29),(R Z5822 u48 48),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6957,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3581⟩,⟨⟨(R u65 Z843 65),Z5407,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u103 103),Z6030,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2717,(R (R Z7342 u64 64) u128 128),Z2717,Z2717⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4498,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1137,(R Z5673 u48 48),Z1137,Z1137⟩,⟨(R Z2081 u103 103),Z6386,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z347 4),Z4680,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u94 94),(R Z5765 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2323,Z6666,Z2323,Z2323⟩,Z3359⟩,⟨⟨Z599,(R Z5296 u48 48),Z599,Z599⟩,⟨(R u96 Z1588 96),(R Z5843 u48 48),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2609,(R (R Z7030 u64 64) u128 128),Z2609,Z2609⟩,Z3633⟩,⟨⟨(R u86 Z908 86),Z5451,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1857 68),Z6114,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4548 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1176,Z5694,Z1176,Z1176⟩,⟨Z2194,(R (R Z6446 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u59 (R u57 Z3015 57) 59),(R (R Z7793 u64 64) u128 128),(R u59 (R u57 Z3015 57) 59),(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨(R u65 Z418 65),Z4719,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u123 123),(R Z5783 u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2388,(R (R Z6730 u64 64) u128 128),Z2388,Z2388⟩,Z3418⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5326,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2666,Z2666⟩,Z3690⟩,⟨⟨Z967,Z5473,Z967,Z967⟩,⟨Z1935,Z6178,Z1935,Z1935⟩,⟨(R u117 Z2782 117),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4214 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z5478,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,(R Z6194 u94 94),Z1947,Z1947⟩,⟨(R u117 Z2787 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4564 u48 48) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,Z5701,Z1181,Z1181⟩,⟨Z2207,Z6470,Z2207,Z2207⟩,⟨(R (R Z3078 u58 58) u64 64),Z7801,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4727,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z5789 u48 48),Z1394,Z1394⟩,⟨Z2401,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2401,Z2401⟩,Z3427⟩,⟨⟨(R u79 Z742 79),Z5358,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨Z2672,(R (R Z7151 u64 64) u128 128),Z2672,Z2672⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z5494,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1982,Z6258,Z1982,Z1982⟩,⟨(R u117 Z2845 117),Z7627,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4600,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1228 96),(R Z5724 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2250,(R (R Z6532 u64 64) u128 128),Z2250,Z2250⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z7842 u64 64) u128 128),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨Z517,Z5221,Z517,Z517⟩,⟨(R u96 Z1427 96),Z5809,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2448 u103 103),Z6895,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3498⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5393,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1782,(R Z5990 u94 94),Z1782,Z1782⟩,⟨Z2701,Z7261,Z2701,Z2701⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4358,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5660 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2067,(R Z6342 u80 80),Z2067,Z2067⟩,⟨(R Z2910 u128 128),(R (R Z7711 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4656 u48 48),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1317,(R Z5749 u103 103),Z1317,Z1317⟩,⟨(R Z2294 u106 106),(R (R Z6626 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3319⟩,⟨⟨(R u4 Z560 4),(R Z5278 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u29 (R Z1473 u25 25) 29) u61 61),Z5831,(R (R u29 (R Z1473 u25 25) 29) u61 61),(R (R u29 (R Z1473 u25 25) 29) u61 61)⟩,⟨Z2573,(R (R Z6981 u64 64) u128 128),Z2573,Z2573⟩,Z3589⟩,⟨⟨Z859,Z5414,Z859,Z859⟩,⟨(R u4 Z1828 4),(R Z6062 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R Z7405 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4516 u103 103) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,Z5681,Z1158,Z1158⟩,⟨(R u121 Z2126 121),(R Z6410 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2979 121),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4690,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R (R Z5770 u48 48) u106 106),Z1349,Z1349⟩,⟨Z2347,Z6678,Z2347,Z2347⟩,Z3378⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5309,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1637 96),(R Z5848 u48 48),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u59 Z2621 59),(R (R Z7052 u64 64) u128 128),(R u59 Z2621 59),(R u59 Z2621 59)⟩,Z3645⟩,⟨⟨Z938,(R Z5456 u103 103),Z938,Z938⟩,⟨(R u68 Z1864 68),Z6134,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4246,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),Z5482,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,Z6214,Z1961,Z1961⟩,⟨(R u53 Z2807 53),Z7562,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4574 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),Z5706,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,Z6486,Z2222,Z2222⟩,⟨Z3098,Z7812,Z3098,Z3098⟩⟩,⟨⟨Z440,Z4732,Z440,Z440⟩,⟨Z1409,Z5795,Z1409,Z1409⟩,⟨Z2418,(R (R Z6828 u64 64) u128 128),Z2418,Z2418⟩,Z3469⟩,⟨⟨(R u79 Z746 79),(R (R Z5366 u48 48) u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1734,Z5870,Z1734,Z1734⟩,⟨Z2679,(R (R Z7187 u64 64) u128 128),Z2679,Z2679⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z5498,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1995,Z6286,Z1995,Z1995⟩,⟨Z2865,(R (R Z7642 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R Z250 u14 14),Z4616,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5731 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2273,(R Z6550 u94 94),Z2273,Z2273⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z529,Z5255,Z529,Z529⟩,⟨(R u96 Z1432 96),Z5814,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2491,Z6911,Z2491,Z2491⟩,Z3536⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z5399 u48 48),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1790,Z6010,Z1790,Z1790⟩,⟨Z2707,(R (R Z7282 u64 64) u128 128),Z2707,Z2707⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4368,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1125 86),(R (R Z5665 u48 48) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2072,Z6358,Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z7727,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,(R Z4668 u48 48),Z334,Z334⟩,⟨Z1330,(R (R Z5754 u48 48) u106 106),Z1330,Z1330⟩,⟨Z2304,Z6638,Z2304,Z2304⟩,Z3337⟩,⟨⟨(R u4 Z566 4),(R Z5285 u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u29 Z1566 29),Z5836,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2585 u49 49) u58 58),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z2585 u49 49) u58 58),(R (R Z2585 u49 49) u58 58)⟩,Z3595⟩,⟨⟨(R Z885 u22 22),(R Z5443 u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1836 4),Z6092,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4528 u48 48) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1163,(R Z5687 u48 48),Z1163,Z1163⟩,⟨Z2149,Z6424,Z2149,Z2149⟩,⟨(R u59 (R u57 Z3002 57) 59),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u59 (R u57 Z3002 57) 59),(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨(R u68 Z379 68),Z4704,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1370,(R Z5774 u106 106),Z1370,Z1370⟩,⟨Z2356,Z6694,Z2356,Z2356⟩,Z3385⟩,⟨⟨(R u79 Z638 79),Z5315,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5852 u48 48),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2649,(R (R Z7094 u64 64) u128 128),Z2649,Z2649⟩,Z3674⟩,⟨⟨Z952,(R Z5463 u103 103),Z952,Z952⟩,⟨(R u53 Z1885 53),Z6154,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4266,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z5486,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,Z6226,Z1968,Z1968⟩,⟨(R u53 Z2818 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4584 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),(R (R Z5713 u103 103) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2233,Z6498,Z2233,Z2233⟩,⟨(R Z3102 u123 123),Z7821,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z464,Z5205,Z464,Z464⟩,⟨(R Z1419 u32 32),(R Z5799 u48 48),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2430,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2430,Z2430⟩,Z3473⟩,⟨⟨(R u79 Z750 79),(R (R Z5375 u48 48) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1744,Z5958,Z1744,Z1744⟩,⟨Z2690,Z7211,Z2690,Z2690⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4328 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5505,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2030,(R Z6302 u80 80),Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R (R Z7666 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4626,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1299,(R (R Z5736 u48 48) u103 103),Z1299,Z1299⟩,⟨Z2278,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2278,Z2278⟩,Z3211⟩,⟨⟨(R u79 Z538 79),(R (R Z5261 u48 48) u103 103),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 Z1439 96),(R Z5819 u48 48),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6940 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3563⟩,⟨⟨(R u1 Z817 1),Z5403,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u103 103),Z6022,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2714,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2714,Z2714⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4490,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R Z5669 u106 106),Z1129,Z1129⟩,⟨(R Z2078 u103 103),Z6374,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2942 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4674,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u94 94),(R Z5760 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2320 u41 41) u61 61),(R (R Z6652 u64 64) u128 128),(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,Z3353⟩,⟨⟨(R u68 Z586 68),(R Z5292 u48 48),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5840 u48 48),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2606,(R (R Z7015 u64 64) u128 128),Z2606,Z2606⟩,Z3621⟩,⟨⟨(R u86 Z897 86),(R Z5447 u48 48),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1851 68),Z6102,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R (R Z7447 u80 80) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4540 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,(R Z5691 u48 48),Z1172,Z1172⟩,⟨(R (R Z2160 u41 41) u58 58),Z6438,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨(R u59 (R u57 Z3012 57) 59),(R (R Z7781 u64 64) u128 128),(R u59 (R u57 Z3012 57) 59),(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨(R u1 Z392 1),Z4712,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R Z5779 u106 106),Z1378,Z1378⟩,⟨Z2382,(R (R Z6710 u64 64) u128 128),Z2382,Z2382⟩,Z3413⟩,⟨⟨(R u78 Z687 78),Z5322,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1680 u41 41) u49 49),Z5857,(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨Z2662,(R Z7129 u94 94),Z2662,Z2662⟩,Z3682⟩,⟨⟨Z961,(R Z5469 u106 106),Z961,Z961⟩,⟨(R u117 Z1914 117),(R (R Z6166 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4282,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z5490 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,Z6238,Z1974,Z1974⟩,⟨(R u117 Z2833 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4588 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1221 86),(R Z5719 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2240 u123 123),Z6514,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7832 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5215 u48 48),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1423,Z5805,Z1423,Z1423⟩,⟨(R u79 Z2437 79),(R (R Z6877 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3489⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5383 u48 48),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R Z1763 u106 106),Z5974,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2696,(R (R Z7237 u64 64) u128 128),Z2696,Z2696⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4344 u48 48),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5653 u103 103) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2046,(R Z6322 u80 80),Z2046,Z2046⟩,⟨(R Z2906 u128 128),(R (R Z7684 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z281,Z4646,Z281,Z281⟩,⟨(R (R Z1310 u25 25) u58 58),(R Z5743 u103 103),(R (R Z1310 u25 25) u58 58),(R (R Z1310 u25 25) u58 58)⟩,⟨(R Z2290 u106 106),(R (R Z6598 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R Z5270 u48 48) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u29 Z1461 29),Z5823,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3582⟩,⟨⟨(R u65 Z845 65),Z5408,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6036,Z1818,Z1818⟩,⟨Z2718,(R (R Z7352 u64 64) u128 128),Z2718,Z2718⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4504,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1143,Z5676,Z1143,Z1143⟩,⟨Z2082,Z6394,Z2082,Z2082⟩,⟨(R u121 Z2973 121),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4683,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1341,(R Z5766 u106 106),Z1341,Z1341⟩,⟨Z2342,Z6668,Z2342,Z2342⟩,Z3372⟩,⟨⟨(R u29 Z618 29),(R Z5297 u48 48),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5844 u48 48),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2610,(R (R Z7033 u64 64) u128 128),Z2610,Z2610⟩,Z3637⟩,⟨⟨Z914,Z5452,Z914,Z914⟩,⟨(R u68 Z1859 68),Z6118,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z7464 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4550 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1177,Z5695,Z1177,Z1177⟩,⟨(R u59 Z2195 59),(R (R Z6448 u64 64) u128 128),(R u59 Z2195 59),(R u59 Z2195 59)⟩,⟨Z3052,(R (R Z7795 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z421 65),Z4720,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u123 123),(R Z5785 u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u78 Z2389 78),Z6742,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3420⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5352 u103 103),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u65 Z1698 65),Z5861,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z7137,Z2667,Z2667⟩,Z3691⟩,⟨⟨Z968,(R Z5474 u48 48),Z968,Z968⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7533,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4238,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z5479,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,Z6206,Z1948,Z1948⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7556 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4567 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z5702,Z1182,Z1182⟩,⟨Z2216,Z6472,Z2216,Z2216⟩,⟨Z3092,Z7805,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z430 65),Z4729,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,Z5792,Z1396,Z1396⟩,⟨Z2412,Z6800,Z2412,Z2412⟩,Z3428⟩,⟨⟨(R u79 Z743 79),Z5360,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1718,Z5867,Z1718,Z1718⟩,⟨Z2673,(R (R Z7162 u64 64) u128 128),Z2673,Z2673⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z5495,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,Z6266,Z1984,Z1984⟩,⟨(R u117 Z2847 117),(R (R Z7629 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,Z4604,Z225,Z225⟩,⟨(R u121 Z1265 121),(R (R Z5725 u48 48) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2264 u48 48),(R Z6534 u94 94),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3183 u58 58) u61 61),Z7843,(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨(R Z518 u15 15),(R Z5248 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1429,Z5810,Z1429,Z1429⟩,⟨Z2481,Z6899,Z2481,Z2481⟩,Z3500⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5394,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1787,Z5994,Z1787,Z1787⟩,⟨Z2703,Z7268,Z2703,Z2703⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4362,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1121 86),(R Z5662 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2068,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2068,Z2068⟩,⟨(R Z2911 u128 128),(R (R Z7717 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4658 u48 48),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1322,(R Z5750 u103 103),Z1322,Z1322⟩,⟨Z2295,(R (R Z6628 u64 64) u128 128),Z2295,Z2295⟩,Z3321⟩,⟨⟨(R u4 Z561 4),Z5281,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u29 Z1507 29),Z5832,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2576,(R (R Z6991 u64 64) u128 128),Z2576,Z2576⟩,Z3591⟩,⟨⟨Z864,Z5415,Z864,Z864⟩,⟨(R u4 Z1831 4),Z6074,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R Z7407 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4520 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1160,Z5683,Z1160,Z1160⟩,⟨(R u121 Z2128 121),Z6414,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2981 121),(R Z7763 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4692,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,(R (R Z5771 u48 48) u106 106),Z1358,Z1358⟩,⟨Z2348,Z6682,Z2348,Z2348⟩,Z3380⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5310,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5849 u48 48),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2623,(R Z7076 u80 80),Z2623,Z2623⟩,Z3647⟩,⟨⟨Z940,(R (R Z5457 u48 48) u103 103),Z940,Z940⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R Z7483 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4250,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z5483,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,Z6218,Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R (R Z7563 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4578 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5707,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2224,(R (R Z6490 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7814 u64 64) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z450,Z5196,Z450,Z450⟩,⟨(R Z1415 u32 32),(R Z5796 u48 48),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z6838 u64 64) u128 128),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3470⟩,⟨⟨(R u79 Z747 79),(R Z5370 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,Z5871,Z1735,Z1735⟩,⟨Z2680,(R Z7196 u80 80),Z2680,Z2680⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4309,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z5500,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1998,(R (R Z6290 u64 64) u128 128),Z1998,Z1998⟩,⟨Z2878,(R Z7649 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4619,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u121 Z1277 121),(R (R Z5732 u48 48) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,(R Z6558 u94 94),Z2274,Z2274⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7852 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z531 79),Z5257,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u96 Z1433 96),Z5815,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2501 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3546⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5400 u48 48),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1799,Z6014,Z1799,Z1799⟩,⟨Z2709,Z7288,Z2709,Z2709⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4472 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5666 u106 106),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2073,(R Z6362 u94 94),Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R (R Z7729 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4670 u48 48),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,(R Z5757 u106 106),Z1334,Z1334⟩,⟨Z2310,Z6642,Z2310,Z2310⟩,Z3341⟩,⟨⟨(R u68 Z574 68),Z5288,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u29 Z1568 29),Z5837,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2600,Z7009,Z2600,Z2600⟩,Z3596⟩,⟨⟨(R Z887 u22 22),(R Z5444 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1837 4),Z6094,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),(R Z7428 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4532 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1165,(R Z5688 u48 48),Z1165,Z1165⟩,⟨Z2151,Z6426,Z2151,Z2151⟩,⟨(R u59 (R u57 Z3003 57) 59),Z7771,(R u59 (R u57 Z3003 57) 59),(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨(R Z384 u80 80),Z4706,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1372,(R Z5775 u106 106),Z1372,Z1372⟩,⟨Z2365,(R (R Z6698 u64 64) u128 128),Z2365,Z2365⟩,Z3386⟩,⟨⟨(R u79 Z640 79),(R Z5316 u103 103),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5854,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2658,(R (R Z7106 u64 64) u128 128),Z2658,Z2658⟩,Z3675⟩,⟨⟨Z954,(R Z5465 u106 106),Z954,Z954⟩,⟨(R u117 Z1903 117),Z6158,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4274 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),Z5487,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,(R (R Z6230 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u53 Z2820 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4585 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1216 96),(R (R Z5714 u103 103) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2236 u123 123),Z6506,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7822 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R Z466 u14 14),Z5207,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1420 u32 32),(R Z5800 u48 48),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2431 79),(R (R Z6862 u64 64) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3475⟩,⟨⟨(R u79 Z751 79),(R Z5379 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1760 u106 106),Z5962,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2692,(R (R Z7214 u64 64) u128 128),Z2692,Z2692⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4332 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5506,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2033,(R Z6306 u80 80),Z2033,Z2033⟩,⟨Z2891,(R (R Z7672 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4628,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1300,(R (R Z5737 u48 48) u103 103),Z1300,Z1300⟩,⟨Z2285,Z6574,Z2285,Z2285⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z543,(R Z5265 u103 103),Z543,Z543⟩,⟨Z1444,(R Z5820 u48 48),Z1444,Z1444⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z6945 u64 64) u80 80) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3566⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z5404,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,⟨Z1815,(R (R Z6026 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2715,(R (R Z7319 u64 64) u128 128),Z2715,Z2715⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4494,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R Z5670 u106 106),Z1134,Z1134⟩,⟨(R Z2079 u103 103),Z6378,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2943 121),(R Z7743 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4676,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,(R (R Z5761 u48 48) u106 106),Z1338,Z1338⟩,⟨(R (R Z2321 u41 41) u61 61),Z6654,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3355⟩,⟨⟨(R u68 Z587 68),(R Z5294 u48 48),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1586 96),(R Z5841 u48 48),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2607,(R (R Z7021 u64 64) u128 128),Z2607,Z2607⟩,Z3629⟩,⟨⟨(R u86 Z901 86),Z5448,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1853 68),Z6106,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R (R Z7449 u80 80) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4544 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1174,(R Z5692 u48 48),Z1174,Z1174⟩,⟨(R (R Z2161 u41 41) u58 58),Z6440,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R u59 (R u57 Z3013 57) 59),(R (R Z7786 u64 64) u128 128),(R u59 (R u57 Z3013 57) 59),(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨(R u1 Z398 1),Z4714,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5780 u106 106),Z1381,Z1381⟩,⟨(R u78 Z2383 78),Z6724,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3415⟩,⟨⟨(R u78 Z696 78),Z5323,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),Z5858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u123 123),(R Z7132 u94 94),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3684⟩,⟨⟨Z964,(R Z5471 u106 106),Z964,Z964⟩,⟨(R u117 Z1917 117),Z6170,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2780 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4210 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4286 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z5491 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,Z6242,Z1975,Z1975⟩,⟨(R u117 Z2834 117),Z7615,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4592,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5720 u103 103),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2241 u123 123),Z6524,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3158,Z7838,Z3158,Z3158⟩⟩,⟨⟨Z493,Z5218,Z493,Z493⟩,⟨Z1424,Z5806,Z1424,Z1424⟩,⟨(R u79 Z2440 79),(R (R Z6880 u64 64) u128 128),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3491⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5387,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R Z1764 u106 106),Z5978,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2697,(R (R Z7247 u64 64) u128 128),Z2697,Z2697⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4352,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5654 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2052 u48 48),(R Z6326 u80 80),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2907 u128 128),(R (R Z7686 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z291,Z4648,Z291,Z291⟩,⟨(R (R Z1311 u25 25) u58 58),(R Z5744 u103 103),(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩,⟨(R Z2291 u106 106),(R (R Z6600 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z5273 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u29 (R Z1469 u25 25) 29) u61 61),Z5825,(R (R u29 (R Z1469 u25 25) 29) u61 61),(R (R u29 (R Z1469 u25 25) 29) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6965,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3583⟩,⟨⟨(R u65 Z849 65),Z5409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),(R Z6042 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4508,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1146,Z5677,Z1146,Z1146⟩,⟨(R u121 Z2121 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2974 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4684,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,(R Z5767 u106 106),Z1346,Z1346⟩,⟨Z2344,(R (R Z6670 u64 64) u128 128),Z2344,Z2344⟩,Z3373⟩,⟨⟨(R u29 Z619 29),Z5302,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u79 Z1596 79),(R Z5845 u48 48),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2611,(R (R Z7035 u64 64) u128 128),Z2611,Z2611⟩,Z3639⟩,⟨⟨Z917,Z5453,Z917,Z917⟩,⟨(R u68 Z1860 68),Z6122,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4552 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1178,Z5697,Z1178,Z1178⟩,⟨Z2196,Z6450,Z2196,Z2196⟩,⟨(R u59 Z3060 59),(R (R Z7796 u64 64) u128 128),(R u59 Z3060 59),(R u59 Z3060 59)⟩⟩,⟨⟨(R u65 Z422 65),Z4722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u123 123),(R Z5786 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u78 Z2390 78),(R (R Z6747 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3422⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z5353 u106 106),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z7140,Z2668,Z2668⟩,Z3692⟩,⟨⟨Z969,Z5475,Z969,Z969⟩,⟨Z1939,Z6184,Z1939,Z1939⟩,⟨(R u117 Z2784 117),Z7537,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4228 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4240,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),Z5480,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,Z6208,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7560 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4568 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5704,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2219,Z6474,Z2219,Z2219⟩,⟨Z3093,Z7806,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z431 65),Z4730,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1397,Z5793,Z1397,Z1397⟩,⟨Z2413,(R (R Z6805 u64 64) u128 128),Z2413,Z2413⟩,Z3430⟩,⟨⟨(R u79 Z744 79),Z5362,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1723,Z5868,Z1723,Z1723⟩,⟨Z2677,(R (R Z7169 u64 64) u128 128),Z2677,Z2677⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z5496,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1985,Z6270,Z1985,Z1985⟩,⟨(R Z2857 u103 103),(R (R Z7631 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z228,Z4606,Z228,Z228⟩,⟨(R u121 Z1270 121),(R Z5729 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u48 48),(R Z6542 u94 94),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3184 u58 58) u64 64),(R (R Z7845 u64 64) u128 128),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z525 79),(R Z5251 u48 48),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1430,Z5812,Z1430,Z1430⟩,⟨Z2482,(R (R Z6900 u64 64) u128 128),Z2482,Z2482⟩,Z3501⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z5396,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨Z2704,(R (R Z7271 u64 64) u128 128),Z2704,Z2704⟩,Z3776⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5663 u106 106),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2070,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2931 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4662 u48 48),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1328,(R Z5751 u103 103),Z1328,Z1328⟩,⟨Z2297,Z6630,Z2297,Z2297⟩,Z3323⟩,⟨⟨(R u4 Z563 4),Z5282,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,Z5834,Z1553,Z1553⟩,⟨(R (R Z2581 u49 49) u58 58),(R Z6995 u94 94),(R (R Z2581 u49 49) u58 58),(R (R Z2581 u49 49) u58 58)⟩,Z3593⟩,⟨⟨Z873,Z5416,Z873,Z873⟩,⟨(R u4 Z1833 4),Z6076,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R (R Z7410 u64 64) u80 80) u128 128),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4524 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,Z5684,Z1161,Z1161⟩,⟨(R Z2131 u106 106),Z6418,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u59 (R u57 Z3000 57) 59),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u59 (R u57 Z3000 57) 59),(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨(R u68 Z372 68),Z4696,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1362 u25 25),(R (R Z5772 u48 48) u106 106),(R Z1362 u25 25),(R Z1362 u25 25)⟩,⟨Z2353,(R (R Z6686 u64 64) u128 128),Z2353,Z2353⟩,Z3382⟩,⟨⟨(R u78 Z632 78),Z5311,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5850 u48 48),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2645,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2645,Z2645⟩,Z3651⟩,⟨⟨Z941,(R Z5461 u103 103),Z941,Z941⟩,⟨(R u53 Z1874 53),Z6146,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R Z7484 u80 80),Z2753,Z2753⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4252,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z5484,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,Z6222,Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R (R Z7565 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z175,(R Z4579 u106 106),Z175,Z175⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5708 u103 103) u106 106),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2228,(R (R Z6492 u64 64) u128 128),Z2228,Z2228⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7816 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R Z461 u14 14),(R Z5197 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1417 u32 32),(R Z5797 u48 48),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6844 u94 94),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3471⟩,⟨⟨(R u79 Z748 79),(R Z5372 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,Z5872,Z1736,Z1736⟩,⟨Z2681,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2681,Z2681⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4310,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z5502,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z2000,(R Z6294 u80 80),Z2000,Z2000⟩,⟨(R Z2880 u64 64),(R (R (R Z7651 u64 64) u94 94) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4620,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R Z1282 u93 93),(R (R Z5733 u48 48) u103 103),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2275,(R Z6562 u94 94),Z2275,Z2275⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u79 Z532 79),(R Z5259 u103 103),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1435,Z5816,Z1435,Z1435⟩,⟨(R Z2502 u80 80),(R (R Z6931 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3548⟩,⟨⟨Z811,(R Z5401 u48 48),Z811,Z811⟩,⟨Z1805,Z6018,Z1805,Z1805⟩,⟨Z2710,(R (R Z7289 u64 64) u128 128),Z2710,Z2710⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4480,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5667 u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2076,Z6366,Z2076,Z2076⟩,⟨(R u121 Z2940 121),(R (R Z7731 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4671 u48 48),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1335 u94 94),(R Z5758 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2316 u41 41) u61 61),Z6646,(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,Z3351⟩,⟨⟨(R u68 Z580 68),Z5289,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1571,(R Z5838 u48 48),Z1571,Z1571⟩,⟨Z2601,Z7010,Z2601,Z2601⟩,Z3613⟩,⟨⟨Z888,Z5445,Z888,Z888⟩,⟨(R u4 Z1838 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4536 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1167,(R Z5689 u48 48),Z1167,Z1167⟩,⟨Z2154,Z6430,Z2154,Z2154⟩,⟨(R u59 (R u57 Z3010 57) 59),Z7772,(R u59 (R u57 Z3010 57) 59),(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨Z387,Z4708,Z387,Z387⟩,⟨Z1373,(R Z5776 u106 106),Z1373,Z1373⟩,⟨Z2376,(R (R Z6700 u64 64) u128 128),Z2376,Z2376⟩,Z3390⟩,⟨⟨(R u78 Z683 78),Z5319,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R Z2660 u123 123),(R (R Z7117 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3677⟩,⟨⟨Z956,(R (R Z5466 u48 48) u106 106),Z956,Z956⟩,⟨(R u117 Z1905 117),Z6160,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z7495,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4275 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5488 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,(R (R Z6232 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4586 u106 106),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1217 96),(R (R Z5716 u103 103) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2238 u123 123),Z6508,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7829 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z5211 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1421 96),(R Z5801 u48 48),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2433,(R (R Z6868 u64 64) u128 128),Z2433,Z2433⟩,Z3483⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5381 u106 106),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1761,Z5966,Z1761,Z1761⟩,⟨Z2693,Z7221,Z2693,Z2693⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4336,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z5507,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2034,(R (R Z6310 u80 80) u94 94),Z2034,Z2034⟩,⟨Z2897,(R (R Z7677 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z269 78),Z4634,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1302,(R Z5740 u103 103),Z1302,Z1302⟩,⟨Z2287,Z6578,Z2287,Z2287⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z546,(R Z5267 u103 103),Z546,Z546⟩,⟨(R u29 Z1449 29),(R Z5821 u48 48),(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6953,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3572⟩,⟨⟨(R u65 Z840 65),Z5405,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u103 103),(R (R Z6028 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2716,(R (R Z7331 u64 64) u128 128),Z2716,Z2716⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4496,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z5671 u106 106),Z1135,Z1135⟩,⟨(R Z2080 u103 103),Z6382,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2944 121),(R Z7744 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4678,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u94 94),(R Z5764 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2322,Z6658,Z2322,Z2322⟩,Z3357⟩,⟨⟨(R u68 Z592 68),(R Z5295 u48 48),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5842 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2608,(R (R Z7026 u64 64) u128 128),Z2608,Z2608⟩,Z3632⟩,⟨⟨(R u86 Z903 86),Z5450,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1854 68),(R Z6110 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R (R Z7450 u80 80) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4546 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1175,Z5693,Z1175,Z1175⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R u59 (R u57 Z3014 57) 59),Z7787,(R u59 (R u57 Z3014 57) 59),(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨(R u65 Z415 65),Z4718,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5782 u106 106),Z1384,Z1384⟩,⟨(R u78 Z2384 78),Z6728,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3417⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5324,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u65 Z1692 65),Z5859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),(R Z7133 u94 94),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3689⟩,⟨⟨Z966,(R Z5472 u106 106),Z966,Z966⟩,⟨Z1924,(R Z6174 u80 80),Z1924,Z1924⟩,⟨(R u117 Z2781 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4212 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z5492 u48 48),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1976,Z6246,Z1976,Z1976⟩,⟨(R u117 Z2836 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4596 u48 48),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5722 u103 103),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z7839 u64 64) u128 128),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z5219,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1425 96),Z5807,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u79 Z2443 79),(R (R Z6882 u64 64) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3493⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z5389,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨Z2699,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2699,Z2699⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4354,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z5656 u48 48) u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2055 u48 48),(R Z6330 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2908,(R (R Z7687 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z302 u15 15),(R Z4651 u48 48),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1313 u25 25) u58 58),(R Z5746 u103 103),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R Z2292 u106 106),Z6606,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u4 Z555 4),(R Z5276 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5827,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3585⟩,⟨⟨(R u65 Z851 65),Z5411,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z6046,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4510,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1151,Z5679,Z1151,Z1151⟩,⟨(R u121 Z2123 121),Z6402,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R Z7759 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4686,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,(R (R Z5768 u48 48) u106 106),Z1347,Z1347⟩,⟨Z2345,(R (R Z6672 u64 64) u128 128),Z2345,Z2345⟩,Z3375⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5306,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1597,(R Z5846 u48 48),Z1597,Z1597⟩,⟨Z2613,(R (R Z7036 u64 64) u128 128),Z2613,Z2613⟩,Z3641⟩,⟨⟨Z926,(R (R Z5454 u103 103) u106 106),Z926,Z926⟩,⟨(R u68 Z1862 68),Z6126,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4556 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1179,Z5698,Z1179,Z1179⟩,⟨Z2198,(R Z6454 u94 94),Z2198,Z2198⟩,⟨(R u59 Z3061 59),Z7797,(R u59 Z3061 59),(R u59 Z3061 59)⟩⟩,⟨⟨(R u65 Z424 65),Z4724,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1392 u123 123),(R Z5787 u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u78 Z2394 78),(R (R Z6763 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3424⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5355,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1703 65),Z5864,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z7141,Z2669,Z2669⟩,Z3696⟩,⟨⟨Z970,Z5476,Z970,Z970⟩,⟨Z1942,Z6188,Z1942,Z1942⟩,⟨(R u117 Z2785 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28079 ok28079)
