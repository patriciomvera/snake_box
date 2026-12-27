import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s13751 : Store4 := (node (node (node (node (node (lf 548875) (lf 11584834533905444192282) (lf 16040911055) (lf 1671326)) (node (lf 5435957263) (lf 7047028807) (lf 2089087) (lf 136353804124246)) (node (lf 10805829785) (lf 729171) (lf 3359091) (lf 1035951072080609338)) (node (lf 131403519221903) (lf 135805189808295) (lf 131951999623280) (lf 131403519221903))) (node (node (lf 303109) (lf 69823216705583) (lf 974899) (lf 131953073193006)) (node (lf 10403111059) (lf 1695947) (lf 3162383) (lf 139654620758136)) (node (lf 56628540203047) (lf 1108004270019068054) (lf 3383707) (lf 15571116136)) (node (lf 1974449) (lf 136905372803273) (lf 1026919680013271092) (lf 1974449))) (node (node (lf 1253511) (lf 12819243169) (lf 8523817079) (lf 14362001462)) (node (lf 1677910037) (lf 52232238784527) (lf 3440955) (lf 927843788423544890)) (node (lf 15637749925) (lf 1720474) (lf 442373) (lf 96766955749396)) (node (lf 31339638464533) (lf 1941675) (lf 112162669371450) (lf 31339638464533))) (node (node (lf 10403045515) (lf 125907840344261) (lf 2039929) (lf 13826097230)) (node (lf 10671579283) (lf 132505178595533) (lf 3391845) (lf 1008908582789791790)) (node (lf 846773498378748044) (lf 1859779) (lf 16107217008) (lf 127554489745446)) (node (lf 93696104730989123407855654) (lf 1957999) (lf 1080981565829988357) (lf 93696104730989123407855654)))) (node (node (node (lf 1597573) (lf 846779546229620890) (lf 16040714415) (lf 15302115428)) (node (lf 11879456911) (lf 14564270279) (lf 1720444884026638398) (lf 16107962480)) (node (lf 1008894837821472912) (lf 729157) (lf 3375481) (lf 9150666042126304673878)) (node (lf 8781505959783715651726) (lf 9076870067985174806694) (lf 837765197128482862) (lf 8781505959783715651726))) (node (node (lf 1351813) (lf 17114325179) (lf 2007267) (lf 102266661453876)) (node (lf 14161240211) (lf 114912724033677) (lf 3277079) (lf 963865988372807726)) (node (lf 1035923583082487942) (lf 1777753) (lf 95666571689989) (lf 8560027918612425900046)) (node (lf 3691421747) (lf 9150666052579047833768) (lf 1144013270325116980) (lf 3691421747))) (node (node (lf 1253509) (lf 12416589985) (lf 8523800679) (lf 16107044918)) (node (lf 10268893333) (lf 131405666967751) (lf 3260743) (lf 1116994972773449786)) (node (lf 1400875) (lf 69825364418639) (lf 12482723845) (lf 7305793440084505690132)) (node (lf 11363446580124630417428) (lf 1859787) (lf 1080966174076698682) (lf 11363446580124630417428))) (node (node (lf 13624369291) (lf 1026932878448541828) (lf 13872496543862660726840) (lf 15436709990)) (node (lf 12550627467) (lf 123709085556881) (lf 3359079) (lf 1080987067549089838)) (node (lf 1062952877562298508) (lf 13134568226422340206628) (lf 16644104312) (lf 107764756545596)) (node (lf 11511025036863824265240) (lf 7584210991) (lf 1117018060839911524) (lf 11511025036863824265240)))) (node (node (node (lf 1335435) (lf 173726931304500) (lf 13577312605488510992432) (lf 17046945918)) (node (lf 11879587985) (lf 15638012101) (lf 17114775742) (lf 131956697071716)) (node (lf 99517145063587) (lf 1531272257321074708) (lf 3473785) (lf 15235153968)) (node (lf 62125695688721) (lf 66528037642343) (lf 1116988374025961518) (lf 62125695688721))) (node (node (lf 581639) (lf 140200551866543) (lf 2023635) (lf 15033860148)) (node (lf 810731505810817156) (lf 1062963875027697804) (lf 3309873) (lf 1116988375703683118)) (node (lf 3825606697) (lf 136904298930377) (lf 1294341) (lf 8560117990604973473806)) (node (lf 12148170915) (lf 892971) (lf 113254932594693) (lf 12148170915))) (node (node (lf 1646737) (lf 104466222547104) (lf 7986798647) (lf 113262180548666)) (node (lf 10805780629) (lf 1071971074416656526) (lf 3391829) (lf 139651668230270)) (node (lf 1532075) (lf 15101264032) (lf 1671301) (lf 114359142055956)) (node (lf 9002857885867424759956) (lf 925805) (lf 131955086631024) (lf 9002857885867424759956))) (node (node (lf 9961593089371192508422) (lf 98530627489893313900199942) (lf 136905641107641) (lf 15034073166)) (node (lf 105014166282395) (lf 8855378520966094717072) (lf 3441003) (lf 139651667968054)) (node (lf 26941189316623) (lf 9003074085041039229092) (lf 95668115906606) (lf 12751454270)) (node (lf 16711622825) (lf 8523735119) (lf 1117019160351539302) (lf 16711622825)))) (node (node (node (lf 1597603) (lf 1548469) (lf 1085498367919390896) (lf 13691633710)) (node (lf 10134659219) (lf 1663051) (lf 3482023) (lf 136354877866086)) (node (lf 15369412773) (lf 103367511432038939215151126) (lf 3416479) (lf 15235416144)) (node (lf 16174686383) (lf 136905372803303) (lf 112162266718260) (lf 16174686383))) (node (node (lf 1630343) (lf 12819341489) (lf 1108019663920054450) (lf 139650057355316)) (node (lf 118208171548823) (lf 52232238784587) (lf 3473719) (lf 117658348077110)) (node (lf 12416524455) (lf 1117015867454570648) (lf 12080021509) (lf 108861181181966)) (node (lf 1482805) (lf 13355938164704931299370) (lf 126452763508790) (lf 1482805))) (node (node (lf 7379454317793767374980) (lf 14161600707) (lf 16712130775) (lf 126456320278586)) (node (lf 14563942553) (lf 62127843434569) (lf 3424599) (lf 131956429013104)) (node (lf 11879669925) (lf 827491) (lf 1835141) (lf 114359276273686)) (node (lf 34638441930803) (lf 1974509) (lf 1080977167783411717) (lf 34638441930803))) (node (node (lf 7600770206283894702214) (lf 8486466154191170060422) (lf 1121531563521802424) (lf 15034138710)) (node (lf 720663361889681550) (lf 1761491) (lf 3408241) (lf 1144026468021420090)) (node (lf 91277957943849737030778894) (lf 108203214782563847118798918) (lf 13691502597) (lf 13288325190)) (node (lf 34638710399027) (lf 17114734831) (lf 11678236718) (lf 34638710399027))))) (node (node (node (node (lf 1138821) (lf 855787295844221098) (lf 16040911023) (lf 13825720398)) (node (lf 5436219409) (lf 7047094345) (lf 1720444884563640414) (lf 139652339056726)) (node (lf 15100813471) (lf 5973368901) (lf 3391859) (lf 1080987068354396218)) (node (lf 7010555477762724118670) (lf 9076870068535266394310) (lf 139648580960261) (lf 7010555477762724118670))) (node (node (lf 565253) (lf 69823216672815) (lf 811059) (lf 136351119769646)) (node (lf 12013723795) (lf 13893197963) (lf 3260687) (lf 95668115259438)) (node (lf 783718705347707014) (lf 9076770979996205891734) (lf 3408255) (lf 81373255860236)) (node (lf 16174686377) (lf 136905372803241) (lf 1035926879268028468) (lf 16174686377))) (node (node (lf 1384583) (lf 12685090993) (lf 8121147495) (lf 1835062)) (node (lf 3825410071) (lf 43435743043599) (lf 3473723) (lf 963872585442574394)) (node (lf 12416589993) (lf 1654938) (lf 1089590) (lf 103364025614356)) (node (lf 33538661720085) (lf 1958115) (lf 123157785649210) (lf 33538661720085))) (node (node (lf 11476787339) (lf 918844288368394372) (lf 1693419988264484952) (lf 14362968150)) (node (lf 10671579275) (lf 132506252353743) (lf 3424613) (lf 1008923975952810030)) (node (lf 1062952877965000868) (lf 1859747) (lf 16107233392) (lf 104465416306736)) (node (lf 93696104730988573316399126) (lf 7584211047) (lf 1080981567239487574) (lf 93696104730988573316399126)))) (node (node (node (lf 1138823) (lf 855786745484361882) (lf 1974385) (lf 15436333158)) (node (lf 14026940559) (lf 15638012103) (lf 14093884494345342271550) (lf 16644833400)) (node (lf 11208532131) (lf 729109) (lf 3408249) (lf 1080990369439416422)) (node (lf 8781505959783715618958) (lf 1908841) (lf 1026916381478387758) (lf 8781505959783715618958))) (node (node (lf 1613957) (lf 12819226783) (lf 2007251) (lf 13691682868)) (node (lf 1220629) (lf 1062963875027697860) (lf 3408175) (lf 123156980547630)) (node (lf 1384489) (lf 8120901719) (lf 9060139013) (lf 8560036925811680657422)) (node (lf 3959857203) (lf 9150666052578913616040) (lf 102263507337270) (lf 3959857203))) (node (node (lf 1384581) (lf 855787295642878112) (lf 8523800663) (lf 16643981366)) (node (lf 10805780631) (lf 114912858267791) (lf 3178833) (lf 113263389163598)) (node (lf 3959808043) (lf 123709622460577) (lf 12483338298) (lf 107762072190996)) (node (lf 134702591025301) (lf 1663147) (lf 1116994971095728186) (lf 134702591025301))) (node (node (lf 13758472331) (lf 1630279) (lf 136905775456473) (lf 16107798640)) (node (lf 837756402512576650) (lf 132506252353737) (lf 3408231) (lf 9150666020136072118318)) (node (lf 1062952877964951692) (lf 13134568224772871192612) (lf 17046683653) (lf 118759872987196)) (node (lf 12416622761) (lf 8523735143) (lf 1144039658604183652) (lf 12416622761)))) (node (node (node (lf 1597579) (lf 12685107381) (lf 13577312605488510795824) (lf 98967723868206)) (node (lf 14027071633) (lf 14564335817) (lf 17114710206) (lf 136354743648356)) (node (lf 12148056227) (lf 1761367) (lf 3187075) (lf 12348842040)) (node (lf 1369121227842846736) (lf 66528037642341) (lf 1144009971790233646) (lf 1369121227842846736))) (node (node (lf 1171591) (lf 140200551866527) (lf 2023603) (lf 126455917625396)) (node (lf 98966046916740) (lf 1062962225558880396) (lf 3424565) (lf 1080962877219536948)) (node (lf 7046897705) (lf 136904298930329) (lf 1294471) (lf 8560136005003482988558)) (node (lf 12148170899) (lf 909411) (lf 117656670355510) (lf 12148170899))) (node (node (lf 1384601) (lf 104465954111648) (lf 7986667575) (lf 117660227125306)) (node (lf 12416393365) (lf 1071971074416623758) (lf 3424597) (lf 1117005967889727566)) (node (lf 12550791339) (lf 15101198496) (lf 1671303) (lf 9932881940)) (node (lf 9002839869819446395028) (lf 893029) (lf 139651667968005) (lf 9002839869819446395028))) (node (node (lf 113810124955787) (lf 127008023109831) (lf 136904835801273) (lf 131955220676686)) (node (lf 105014166282391) (lf 8855446076609906933904) (lf 3457387) (lf 1117024657037197366)) (node (lf 34637770711055) (lf 8707908163813707907236) (lf 98966650789940) (lf 127556100358206)) (node (lf 16711622809) (lf 8523735087) (lf 1144040758115811430) (lf 16711622809)))) (node (node (node (lf 7158066364012550996100) (lf 1564735) (lf 1085498367650955440) (lf 113261375242286)) (node (lf 10403094675) (lf 13893214411) (lf 3260681) (lf 139653412798566)) (node (lf 8412526037914533249156) (lf 103367511432038389123694614) (lf 3441021) (lf 1044959922616074328)) (node (lf 1450153) (lf 136904835915977) (lf 927840484519739397) (lf 1450153))) (node (node (lf 79791760605869320014184452) (lf 12819341473) (lf 16712114405) (lf 12482723894)) (node (lf 711652314142883974) (lf 44535523139599) (lf 3309881) (lf 15033679926)) (node (lf 15637749927) (lf 1117012018962432152) (lf 12080685108) (lf 114358739402766)) (node (lf 33538930286643) (lf 1958125) (lf 131950321729590) (lf 33538930286643))) (node (node (lf 1812062219) (lf 8338874188302428700867) (lf 17114783975) (lf 131953878499386)) (node (lf 14564139161) (lf 62127843434513) (lf 3318163) (lf 1080989265498603620)) (node (lf 11476967565) (lf 843875) (lf 1835143) (lf 8560181053094384680996)) (node (lf 31339772796951) (lf 15906676941) (lf 1080977169192976462) (lf 31339772796951))) (node (node (lf 7600842263877932630150) (lf 8486466157489772093574) (lf 1121531562716496056) (lf 125358687682646)) (node (lf 855771900802187414) (lf 14430134467) (lf 3441009) (lf 1008919578711539770)) (node (lf 97318524510351) (lf 108203214782563847118798886) (lf 113260301500421) (lf 127556637229126)) (node (lf 34638710399019) (lf 16175194319) (lf 12080889908) (lf 34638710399019))))) (node (node (node (node (lf 1204357) (lf 855787295844221082) (lf 17114718415) (lf 14362591318)) (node (lf 9731956877) (lf 13490512069) (lf 1720444884563640382) (lf 15302656100)) (node (lf 15100813465) (lf 5973368853) (lf 3424627) (lf 1144037463137697850)) (node (lf 8781505959783715651750) (lf 9076870068535266394278) (lf 810743599364210734) (lf 8781505959783715651750))) (node (node (lf 1155205) (lf 12819325103) (lf 1666396739890462770) (lf 139649654702126)) (node (lf 14161207443) (lf 1663171) (lf 3277077) (lf 837765198806204462)) (node (lf 8486285992611741450374) (lf 1108004270018969750) (lf 3441023) (lf 8559955861018387841038)) (node (lf 16174686353) (lf 8855486620552901755048) (lf 1080962875541815348) (lf 16174686353))) (node (node (lf 1646727) (lf 12685090977) (lf 8121147479) (lf 15301640246)) (node (lf 3825410069) (lf 52232104501263) (lf 3309885) (lf 123157785854010)) (node (lf 15637815465) (lf 14094516378) (lf 442375) (lf 7231979442191768993812)) (node (lf 11363464596172608782372) (lf 1958091) (lf 1026922976333217797) (lf 11363464596172608782372))) (node (node (lf 13624270987) (lf 8412634141899923931268) (lf 1693419988264484920) (lf 1835212)) (node (lf 12550660251) (lf 123709085556937) (lf 3457381) (lf 8855401021365870575662)) (node (lf 1062946280492531852) (lf 1876069) (lf 16643981317) (lf 107763951239216)) (node (lf 1515577) (lf 8523751535) (lf 1035953267547095140) (lf 1515577)))) (node (node (node (lf 1597575) (lf 1548349) (lf 62129454063665) (lf 16107421808)) (node (lf 10805715085) (lf 14027399365) (lf 17114775790) (lf 17047486590)) (node (lf 8338730055520019054755) (lf 5973254165) (lf 3424633) (lf 9150666050922397696102)) (node (lf 1450033) (lf 62129454243941) (lf 1035923580733145134) (lf 1450033))) (node (node (lf 122887) (lf 17114325167) (lf 2007219) (lf 113261777895476)) (node (lf 10182836929063844724740) (lf 936861435992506508) (lf 3440943) (lf 1035923582410866734)) (node (lf 3825541159) (lf 123709622509769) (lf 125353386082309) (lf 8560081961807954444302)) (node (lf 3959873587) (lf 909421) (lf 13690650629) (lf 3959873587))) (node (node (lf 1646725) (lf 104466222612656) (lf 8523800631) (lf 17046683702)) (node (lf 12416393367) (lf 1071971074416656582) (lf 3342673) (lf 117661435674710)) (node (lf 1433771) (lf 15101264080) (lf 12483354682) (lf 8560181044298291658772)) (node (lf 6936804533563976614036) (lf 1071986468854513834) (lf 1144016568860000314) (lf 6936804533563976614036))) (node (node (lf 13758505101) (lf 47834058006599) (lf 136905775325369) (lf 16644669560)) (node (lf 88521357615255) (lf 132506252353681) (lf 3424615) (lf 123157785034806)) (node (lf 1433647) (lf 128108474179749) (lf 17046741118) (lf 107764890763326)) (node (lf 12416622745) (lf 7449927759) (lf 1144039658738401380) (lf 12416622745)))) (node (node (node (lf 1335443) (lf 1548475) (lf 1085498367919587536) (lf 11677384750)) (node (lf 14027202705) (lf 15638077641) (lf 140204243271870) (lf 139653278580836)) (node (lf 15369281699) (lf 52232641372183) (lf 3375485) (lf 12751495230)) (node (lf 1450159) (lf 132506789404901) (lf 98964972421172) (lf 1450159))) (node (node (lf 1237127) (lf 140200551768223) (lf 1859795) (lf 131953475846196)) (node (lf 98966248267908) (lf 1062963875027648652) (lf 3408183) (lf 102265185058870)) (node (lf 11342766245) (lf 1117015867454570696) (lf 11678031918) (lf 8560145012202737745934)) (node (lf 12550824099) (lf 909355) (lf 125351036895237) (lf 12550824099))) (node (node (lf 1646745) (lf 103366442483872) (lf 17114800375) (lf 15033909306)) (node (lf 14563877013) (lf 1071970524325265550) (lf 3490133) (lf 1080981568917209174)) (node (lf 12550758563) (lf 123709555343520) (lf 13825064965) (lf 127553281785876)) (node (lf 9002857884217955877012) (lf 16175177957) (lf 139651668025470) (lf 9002857884217955877012))) (node (node (lf 113811198828687) (lf 7896134315035445444742) (lf 1121531563521933528) (lf 136353267253326)) (node (lf 105014032031895) (lf 1728595) (lf 3285391) (lf 963882482926272570)) (node (lf 91277957943850287122169894) (lf 9003056068993060733092) (lf 10604290102) (lf 127556503011396)) (node (lf 1116994424494424216) (lf 7449731119) (lf 1144046255204073477) (lf 1116994424494424216)))) (node (node (node (lf 106501) (lf 34638576148527) (lf 1085497268139327664) (lf 117659421818926)) (node (lf 12013707411) (lf 1679563) (lf 3293449) (lf 136355548954736)) (node (lf 1368103) (lf 1108004270019068102) (lf 3473789) (lf 14496325720)) (node (lf 16174686377) (lf 136905372803301) (lf 927840488210939956) (lf 16174686377))) (node (node (lf 1106053) (lf 12819308721) (lf 16712114357) (lf 1671222)) (node (lf 963853893275631750) (lf 52232238784583) (lf 3359035) (lf 126454441230390)) (node (lf 11879653541) (lf 9150593986187843141784) (lf 12080021511) (lf 9530228750)) (node (lf 33538930286629) (lf 1941731) (lf 136348368306230) (lf 33538930286629))) (node (node (lf 9597722763) (lf 1613893) (lf 17114783959) (lf 136351925076026)) (node (lf 1269787) (lf 1513254010252492816) (lf 3514795) (lf 1117019162029260902)) (node (lf 11879620749) (lf 1876195) (lf 15435874309) (lf 127554355527716)) (node (lf 34638441930775) (lf 1941733) (lf 1080977169327194190) (lf 34638441930775))) (node (node (lf 7600842271574514024582) (lf 5436416071) (lf 1121530463204868280) (lf 126458199326806)) (node (lf 855771900802187406) (lf 1728707) (lf 3457393) (lf 1008923976758116410)) (node (lf 131403519221927) (lf 108203214782563297027211302) (lf 117658348077061) (lf 13959413840)) (node (lf 11584834534455804051498) (lf 16175194287) (lf 1294390) (lf 11584834534455804051498))))) (node (node (node (node (lf 1335429) (lf 855787295844155546) (lf 17114718383) (lf 1835166)) (node (lf 10805715087) (lf 14027399367) (lf 1720444884563509310) (lf 15436873830)) (node (lf 15100813457) (lf 680005) (lf 3473779) (lf 9150666037728258162766)) (node (lf 8781442908838841073806) (lf 9076843046387410583718) (lf 95666437537838) (lf 8781442908838841073806))) (node (node (lf 1220741) (lf 12819325087) (lf 2023669) (lf 12080037940)) (node (lf 12013756563) (lf 1663115) (lf 3293461) (lf 927837191353778222)) (node (lf 1035920284480454790) (lf 1108003719927611542) (lf 3473791) (lf 7305586271203111387150)) (node (lf 1466419) (lf 9150634525732254580904) (lf 1116991672560844852) (lf 1466419))) (node (node (lf 1187973) (lf 12685025441) (lf 8121147447) (lf 15435874358)) (node (lf 5973155865) (lf 114912858300559) (lf 3350935) (lf 1080966175754420282)) (node (lf 15637881001) (lf 14094516378) (lf 1105974) (lf 104463537258516)) (node (lf 11363464596172608782356) (lf 1958059) (lf 1026922978548154426) (lf 11363464596172608782356))) (node (node (lf 11476885643) (lf 1026930679425286276) (lf 1693419988264353848) (lf 15302492260)) (node (lf 12550627475) (lf 132506252353741) (lf 3506533) (lf 1035951071275302958)) (node (lf 1062952877965000844) (lf 13134568226422340206660) (lf 16644087928) (lf 114361021104176)) (node (lf 66524279136309) (lf 7584211023) (lf 1080989263820882020) (lf 66524279136309)))) (node (node (node (lf 1204363) (lf 4094124085) (lf 13577312605488510992464) (lf 16644292728)) (node (lf 14026940557) (lf 14564270277) (lf 140204243271870) (lf 126459138850916)) (node (lf 1351717) (lf 565269) (lf 3449251) (lf 1044959918052671508)) (node (lf 62125695688745) (lf 66527500755045) (lf 1080959577006932014) (lf 62125695688745))) (node (node (lf 188423) (lf 17114325151) (lf 2023651) (lf 117659824472116)) (node (lf 83572884127876) (lf 8707800064226900869260) (lf 3457327) (lf 1080959578684653614)) (node (lf 7046766631) (lf 136904298930391) (lf 131950455947269) (lf 96766553096206)) (node (lf 12550840499) (lf 893027) (lf 13691297846) (lf 12550840499))) (node (node (lf 1253521) (lf 104466222612640) (lf 7986798679) (lf 13691732026)) (node (lf 14563877015) (lf 936862535504150670) (lf 3375445) (lf 126457528696934)) (node (lf 1400995) (lf 123709555343520) (lf 1671173) (lf 108861583835156)) (node (lf 9002857885867424759972) (lf 7584194661) (lf 131955086458885) (lf 9002857885867424759972))) (node (node (lf 918813498284261508) (lf 56630687948871) (lf 136905641238745) (lf 17047322750)) (node (lf 88521357615247) (lf 8265082710607389065360) (lf 3457383) (lf 117661435084854)) (node (lf 34637904994343) (lf 9003074085041039229124) (lf 17046757502) (lf 118760007204926)) (node (lf 16711622837) (lf 7449927727) (lf 1080990363332509798) (lf 16711622837)))) (node (node (node (lf 1597587) (lf 12685107381) (lf 1085498367919587504) (lf 102266258800686)) (node (lf 1543675923) (lf 15638143177) (lf 3416479) (lf 131956831289446)) (node (lf 125906229436579) (lf 103367511432038939215151174) (lf 3391869) (lf 15235317828)) (node (lf 16174686383) (lf 136904835916005) (lf 837768495663366196) (lf 16174686383))) (node (node (lf 1368199) (lf 1144019321196232862) (lf 1728691) (lf 136351522422836)) (node (lf 10256777027746147745798) (lf 1695823) (lf 3424567) (lf 113260301500470)) (node (lf 11879653543) (lf 1008925627905540248) (lf 11678048302) (lf 104463134605326)) (node (lf 12550824083) (lf 811051) (lf 125353251864630) (lf 12550824083))) (node (node (lf 1646761) (lf 13356277955) (lf 16712130791) (lf 125356808634426)) (node (lf 12416458905) (lf 1712209) (lf 3408215) (lf 1117010365936238678)) (node (lf 12550758539) (lf 123709555343520) (lf 14362001413) (lf 101165136543766)) (node (lf 9002857885867424645268) (lf 16175177933) (lf 139651668041854) (lf 9002857885867424645268))) (node (node (lf 6420178585566483398790) (lf 8486430125394151096454) (lf 1121531563521933496) (lf 139651802185806)) (node (lf 105014032031887) (lf 712787) (lf 3375473) (lf 123158994042938)) (node (lf 91277957943850287122169870) (lf 9003074083391570215076) (lf 102265185673274) (lf 114362497499206)) (node (lf 1531963) (lf 16175194343) (lf 1144050653720461432) (lf 1531963)))) (node (node (node (lf 172037) (lf 69823216705591) (lf 974947) (lf 15033810990)) (node (lf 14161191059) (lf 13893198019) (lf 3326217) (lf 139654083887216)) (node (lf 56628003282983) (lf 972895731106496662) (lf 3359103) (lf 811102)) (node (lf 1450129) (lf 136904835899593) (lf 1026919677798285317) (lf 1450129))) (node (node (lf 1187975) (lf 12819308705) (lf 16443547829) (lf 13825065014)) (node (lf 963857191877664902) (lf 44535523106831) (lf 3391803) (lf 131951999451190)) (node (lf 12416524453) (lf 1720522) (lf 12080701492) (lf 7305649324896429572116)) (node (lf 33538930286613) (lf 1941707) (lf 139646903238710) (lf 33538930286613))) (node (node (lf 10403029131) (lf 125907840311491) (lf 16577781975) (lf 139650460008506)) (node (lf 102815008776339) (lf 123709085573325) (lf 3375461) (lf 1117024659587399792)) (node (lf 15906250917) (lf 1892579) (lf 15436144742) (lf 104464745218086)) (node (lf 30239992635415) (lf 1941709) (lf 1026938369496236037) (lf 30239992635415))) (node (node (lf 3288473615) (lf 5973286983) (lf 25502253116) (lf 131955757547606)) (node (lf 855771900802154638) (lf 1728659) (lf 3482023) (lf 8855401027962940342330)) (node (lf 105015240155279) (lf 128108608413863) (lf 125354929586181) (lf 127557308317776)) (node (lf 11584834534455804051482) (lf 17114718439) (lf 12483543098) (lf 11584834534455804051482))))))
set_option maxRecDepth 524288 in
private def p13751 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x49a13cc03904f109de01c827684eb00e413a427b807209ea037c02500dd04361b1810c8167009c05940af804e02ba03dc03300f501f6019807c87130d7c1c440bd806a02f205fc035017d01de019807680f300cc03c40b1804e02c205dc035017502d601380b486e30d741b8437586ba0dd21c3c35f070d0e161af838487070d7c1c1411b8052046a132c02b04c9098e015826284d300ac13442678056099a1b9c35d06e50dde1ae8376811700cc045450587b2211a032c02b0f0d018e03b806300ca0f32277c12107221d82163c3eb06f5022e04582c700ca01e20c3c033006e061a12cc25900720c7a0b8c73702e21d7a23ec013054620b212cc459063e0c8412c827688f711ec213847c898712f41ab425b85120a3c12d44bd866220c2257c0cf019a11e21b7c3fb05360b4201ec847004e00a4422803c85330d6c1f7845110b900f642a802b06de2164257884f007a16142d085970b520f4c0a4c14b029100f625788590079052611085f2807b213c42a802b06de00f42c585c70bd6068441e822107e61f4c1c585130bca130c1ad844909fe13bc1bd81210b6d00f64278855004a00f4003802900960f4c14c8123107612f42c485930b1a06840b2821f07d6052428f44bd90aa12f410e82230b9912f60d483d306b22154012802909790a662c3884f10aa0a642d582210b7d0a661e9884f10aa0094014829907e606840b281490a3e21542d544af90aa2164015836f007a001c025821b0a86048c41d85050b0a16842cb85a306b20f4c0a581ad03fa048422883ef098605e427f84af0b39141642c85050a8512be25784ef07f605d4426837a8a0b00f40258007024620ec10d885500560dbc282858b0b8e179428981a106b6048422883ef098620f427f838b09de0dea282c53507a60d640d4821b10aa0094014885b097b0a6422681a1107a05941c58149078e10642e182e70b82144c25e84c10a42143c26f850506ce0c1c21245c387e60f4c28f85c290bb04841bd485b88aa1ffa42cc0250052083442bc1a102d517ce1f9851e853300ac1b785eb03421f4c14c85f290ab00a4012885090a70f4c23f483b86be20ea428c1a102a20592427c455107d21361c5818d082d212e012802b05ce0ad2289c14b0a2520ee1cc845710751f6e1fd82e308311f4e1cc83f7082d147e23f87d30a3d0a661e98359004a00ac3ed8299056617523edc5cd0b26052c0d581fd07de1f6a424c14b043a07f2423c0250052065c0a68164908b07bc421c219039921063e884c28f6b1ed4212483f87f2123a41ec0250052105c1e3816490770fdc1c2483988b20cbc23a483787fa066420b436f86ba10ec1ce836e89cb13fc2724071805a01c241ac3eb06f120ce271850f0a3520c619980588a0714642818424905f033c05d482d84f20b52415c2ed00b112de28784b69053143c2828424904f203c2614093812601622f6c5eb0bda0162412c08b00b1208e06d8058834b06940d180589043065c1fe81888187030c0638318903f0be412c8274903b10141508495103710c419f480b86860d041e2880a9033116c40bc3ff091d136628784d8902b025402c4813832a0612408c4b9101f13fc27747db87721f6c26147d9843e1f6228fc51f097a1214210c42103f920363d68514901710c424a47dd86b61f72404c44907d6120a403c3c9086a0d12402c26f06f11fae14d82aa8f4f0a4402c47838f4e08243c181b50fd5126e24d803a8977136c25d42318462124a401c3e5090520061fe841889e713cc1dc47ff87f212323f3c45d0919145e21b81b5036e1f9c1a34497892e145a3fec153044a081a3fdc07505a11fe6101843309291fde0ab80e904111fd61fc849286731134243433587ca11342414325866a015419c431f864a10c418f47f387e6113411184848fe30a8c14f801a8fdf11241f5848486fb0d6c1be47ed827604d41b8478986ba10b43c4813702760dc23f5c1b70fd30a9c3f3c2a500351f9627685248fc70d841b1801a8fc3112c1a4848289f3145c28c84f88f871e1427b44bf87be1f0a24cc3e509090b0e3e9851e82f30d6c25f84c3092e126425584eb09e605e41be82c3077113b628784ec8fbf052c0ba47dd84de0df23edc4ff09e51f660d681fc8403052c0d682008faf0bdc18b47d585f20cfa3e9c5210a291f4627f84ae8f9f00dc0918403026d126e27a849a8f9b095c13b41d7805204d4085811a839b073421681d68f970be41a0409d813e027421c47c9835e080a3e3c027087a02d23e2c285050e0aaa3e1c15107991f060a683df053a0f323b1c23f04921d8a09bc135006e042c0934129806e04dc09447bf88aa1eea3dec2e500b11eee203822d091d1ee60f881f300b10a5614a80588f6f0ebc1d8842503fa1ed6282850f09811ece07287b1844e1e923d7c0e101c6006a3c7c2f90f1e0d1c15282768f5b148425e47ab835a1134100879309091ea621b83468417082c3d3c3cb02aa055c3c047a582a2085410347a3835e07523d0c35d06dd1e7e14e83448f3b07bc0e8479b876207f212fc25f00351e6617c879785420cfa3cac489075a11fa3c9c5230f23146425f4513835607f2265c29107511286250851309951e3e150878d85f20d1a3c5c22f09251e260da81268f0f095c142843b04cd1e16290851e8f070d1421b82088f030d1417e82ff0035) (q (ReplayFast.packedGroup 6 0x199414e80f10faa0cfc2158431086a0f0405285590ab619e4105865503021a343db876f06161d1a3dbc21f0c8507fe3db81fe8303060440b883f110619c434386890d1620d6227832b1069082e21b820a8783199414e87d5078112760a584fe87830f7c19b8293051e0aaa078c0f1068505ae14b849c82c305841e0816a893b036424e48ef81de2212474c29104cd22a61ce83d5082d208605080bc867b0174042806e85e70a4c1a5833c8137026c17947c7813a02ba275c50309d60df234cc0b10f8e027225dc291115103de07b8820893b009404680588303101424a417b82f606041e641e9893a12ec0f442f381aa02ba177c2f305de0f5c1594295812a0a520e5c1cb11d11a5e30885ff044217e2258c4b10d0912a6042805d00ed02de25480b68d1f0d741af868e8d23026c059468f8d321a441c883930d1d1a461ae835f0d2e0e3c34848ed86ba0d8413348eb8a7614fc02c419d833a051c20b469986ba0d7c349869d071a1a62474c0d3016912c6343838d0d11064e258819291cf075c0c247e381c603843f1443987ca11042424381887e10e209cc25704cd032609c81268133026406480bc86ff0dfc1c0847491cb06d40aa820282af0f7c0b440e981d2055a471c5370a6a17e4113851781ca145c10548e1853a0d0a105c0e50415145e21b851691bf106c124847a91bb1ee402c83a308f5236e2268484911b106c087888c883b0b0c24141a5834a106e20e83bb083523661eb82e70829141e1ad850691af1174248483587ce0d6c1c888348a3b1474271840e91ab08a44414517868e0a9c28b431d85f20c72139c27308be0c72469c391081d23461c98462837b06f41b448cf81ca0812466c52509b6118a270c4e108c5232e231883106f1232624283b503f9071e25984db1052071c182c30508cd231e23284db09f523161fc87e6913b227424248c382060d4a460c16302d2067c03747eb85be1faa416c5270a4a139426d836908ca043c41648bf8866073a45bc8b70a4d22f607387a3039e034c05748bb82320f740b147b58f6a149245cc39306cd1386270850a916f138c20848b3841e11fa43ac7c3090510e61ee8874814b027445940a3814a028c21c488580ba0214037807900ee0ad614d840911090ab615a83bf055922d605681e90976129a459c0d1015d22c61ee837085a710fc1bb42cf859e0b4a457c04f067922b604782f2846b101c11a849291570eec1e282b0910b0f7c44245f3814217ca212c80f084922a61b68266826b04d409148a7813602ba452c05f00dd108e12b850f072e099a0adc3dd079a056c1b8407980ba021403c441f883e108c3c9c4850f2607f208dc13d0235228e3f888968f4f00ac3d348a185f20c82268c4d10a151ed626d84648a271ed42894509893e142202dc05b00e105de0a581768a1f0a14287489f829e0f3244ec4db0a49226e0158025055d226606a80b4912f10041e643838802117c1398382912b06a4414489386b220a2448c20f0a25223e10a885e911b0e2c1b4488b888620a2444c14d02cd221e0a68188910b05341e647cd887e1f3243ec32f10f9165e21d859689af134426b488388aa1242440c45710ed1f2611287c890ff08940ca825090fb116443b487b88aa21da43cc32b063121de21e81ef08f121d608c837090e71f9414c481188a2048414c881103c1081e1ad84511051076e0ed882882af055c10347c982a61f22438c49f0a291e7621e879c90df0f2c0b3486d819e02fa435c427085a123c1e3820290d306bc0e84867819602ea41dc2f71075219608c886387ba0dda430c22910b9217e0a8820290bb05443e448598226058a42bc29d067d215616f83528b2f115c2cb47c984261f22428c45b07fe12323e7c2250f9d213e0f7847690970e2c13583828b2f0e5c1c3c383070e0eec20185971096048a426c38b0652118a161c2c308fd212e085837084eb095c13a41ff88fe20340ff439b86620e6c23a48478a420d1a41dc32b062d20d6283846310631374284482f87b609843d0482d83ca073a410c06100ed207e24b850a900b041c3dc47ed871e11923f0c147075112c6258849c8fa7034c05847cf82a6080a03ec06100f91f3608c81ce8f77018403c47ab85be0a6c166478f88aa123227ec44f0a4e149440784d909fa0c5c1c5832908f51e26116840709251e1e22e87ba8ebf10143f34737833e066c02c4521814202ea28cc4550a190b3e1e282ce8a1f095c13c450d880a123223ec32b08c505e61fa817880c700cc031400b801611f2283c44f1009140601c878e89ff087c3d542c786b60b1a27ec35b106913d61ec885689e70f6442844e9806e1e22100c21d04010d9e1ac8366815b007c056437986b60de205bc02f016d09c6018827086f70d6c1bd44d18a321342270c51909c1127e290849e89bb148427444a389ea128a264c4f50991135626e84d489e313fc27944e389fe13f226dc50f0a1912ce28784b289a7143c26944cd8a1e138a263c4c70999131626d84c48963136c25844258a0e109224fc50108490ee627883b88077127c01d449d893a00ea1b4c35906d10dae1ac836a84b70d8412d45f3806a20ba1b7c2e106dd17ae1eb884a8b8700e440f45a1829a2082118c4070461167609a87ce8b2f0d743f6458780721f3228fc3f10fc1048e01b8122824b00dc0924127806e) (ReplayFast.packedGroup 6 0x12541e2833e823706bc45e40d78cca076410a811b07b60a740a986e70d1a111c0ec81a70166035c0a887b30e161aac24287150c621d1c29281e709b60c1444a40d787b607640a887b30342059c06b8250834f06dc073820482a719940ec811b042a0d7414e815307b60f3420187fd0f9e0394274819510fe060c04387ba823719940ec8215053a1b9c346811b03b212fc371888f034e0dbc355c2230d551b8e0ec80e50f52081208dc1d9042a19940ec87fd01ca23940a98195023621fc06bc24d00da035c08444bf8cca0a7422381d911c6185c293880f0dc60d7c1fb84be8dcf21740ec46e391c61a1448086868c2f088c4a643b3832a185a0e3c1e7043e06b4220876b0766071a1b7c6890d0a06761818438827f04fc457819c85df149424541d992be0bbc0ec41dd888e0cac48d81dd06310bbe32182ef070606b43fa821d10320dbc37186e90dce1b861ad895c86df08d430342ef8c86087c34641d983b2235c3fa870310320bba0ecc6ed12be1c1411186c50dc20e0c37e86f712c61c040ec83eb09f6149428f86fb00ea24c41b782d70e060f4446949638e0a257c37b86ed04461b844b0c35f08061f024afc38308c20c943b7832b0cf125761c8881692af03743c642ef903a0bba45dc3d512ad185e0a688ba89c30c1c1c984e10c2d256e090837a83b3136c49681d9123525661c8837892871104401481785ee250a400c19910011e8619582f709a6136c3d083108f2708841f9814b0f251e863d0847c8ff7205c075430387260d6422085270a4a139426d83031051062603a84090ff60f2c0c44957872a105a4aac07501fd24261e38166909b241c484833e870723d4332427387062134139437d87d60df2425c44506560bdc26c84db062e212c23e4871835621c445944f1879e13c24a9c7d5078a1f9a4a8c3c50f19253e014802703a91c2e1f083e507d60f341af870a929b0fcc242494b91160e024a4c7850871251e1f283d1058525161c986170612118a464c3fd0f811dae260852511910ece1db83b28ed303fc07d806100f51d0e3b58769061a1d0a47fc3fd11fd0bee190831f05f609da44dc4db11150bbe37e86fb106a1c02170c04d0056009402382ef11350abe170829b055d250e222850908f92506015802906ed21e617b8878927f0b9c1eb893d853a0ac2445c38b08f90d9e231830906cd0ace1ad888a85230ac414882b29277039447047e983621fa2496c2f712592286197845911411e861c5825d0f41131e16f84c692730af41bc430388c60c0c30b4389806e00e41c4492387c6248a0e3c447038d24de33588f50cfd071e0d481c686f70f8c1c8844306f524d61c8844308c924ce1f38410925b0d6c496493185421fea268c29d09a10dc6221837885a70b4c12e837089a30b7c20482cc86e30dc40e9838b0156134223ec44508f913462688310925f238448387ae918304641318013118124560a68915122616740b1492d889e20a2086c1b1021924ae1ff845b070924862028920821b053c086492185362482494c029004a058200bc013002e03aa43cc44510f10a46172826684c721941c0829104c52256223889481a7034c453492782a206bc10b8208924b0484418492387221042490c2df05a1097e21f825e923f10c41a341699182017c0b444c785361fea16ec28f04cd0a1622b838484bf0f6c3d0825f06e100ee01d84c705b9095e21d83970b2e0dc41ba828504ae0f6c131491d8d421a0c48dc4450656119a058c0d50161015e02b833a92330b5c156491789ba13da3ddc185030610243dd47bd8f7a0cfa034c06900be0ac248ac167067a060a489c167067a221a488c035006603fa268c4d108c520c622183e307220dec418846484bf045c12f47fb88121fea487c1a1121b0f6420c44b9829606b409081e102ea1f4425c48bf884e22fa42cc14f10b11fa621b81b30fd20d1a485c34106860bfc484c2a70035241e17e82a5067d0436089810c920b0f5c14e88570f7b10d41e642e985d21ef2481c3fb05a10eae3da8438828f051c1d548b787ca0f3c21c8393116d24061c7829883fb14541da81fc91ff05341ec83cc82370f7c0ab811b02cd23f61dd8427091d231e4638410802300440a788c085870b0c242482b85d620aa47dc8b3101a224247cc38d0531236e081822b04a113ae1ad84ea91470d7c45147f987a21fe245ac0c51169056e1ae815a883f110420e43b38766107a45cc3e511b5024e01a8092833b0f640ce44238522108a1cdc457073521fe10a887e8fdb110c3f642f381b20bca30bc3cf1171141e1f68506858f1124163408591c6185a02ec08500b9034606888a682730a1409c48f7851e23b2432c43f10c909d614282748b3b042c2ce4587850a161a3dbc1b30f6d1fe616188da83fb1eb40fe43b182a2085411487f8875b0eb41d8879291eb0a743ea48238286208a0e5c0d3039523ce149833a8397072c3e3405d80ba01e4204807691e310ec1b844a189420b72457c3bb078e058a14ac1450529205e034806707991ede0d8801a826b042c09a40cb81ce006a049c0cb012505ee0d881b30fe1018e0bd808900c51566215843108f10f06143827683170144457418383160f1c0c1434587be0aaa105c2ff067d060608a810c82030d841ae805504cd03c604387ba813f034405788a7013e0d12052c1030202))) (q (ReplayFast.packedGroup 6 0x214c10683d30a4e139429284db06ce0e2c2748403084e076c13988f50faa1f2c1df83cb078a0e1409a816884e70bc449b41db887a1104243852509b6136421f84e906b2109c0ed419d83ba067413986590f920212139c43f087a110424383d30a4e139429284db06ce0e2c26c84e9033a100c1ac842704e6076e18982f710f2246c0ed83e086070fdc46c427384e623d430c87c90c9d09ce13982f187ee236433142738dca1f2437f41dd887a11040ce842b03ba149424183f107e61e5c18141dd887a067421f842704e613a424a81dd05e1125611185fc83bb10640ee448991ea18f220cc8f50c01077626d84d907c2106417b81dc87c31afc1fb884b0c8109ce26d843d08820674213848307c20fc41f982f1109610f4181827308331b0c3e486a886071b043e486a685e319643e486ac833b067421e813f087e109c1e98853083e146c1f083eb07e21adc35e884b0f321ae20fcc2a105e10676106843d03ee100c240843f033a086c0fc83030c1a1a5c1ec81a107fa098c24a419d887a1104243852709ca10fc1e9820d080610ac244841905ce0672244c43d027e110421f848709d21afa181c303128510862258680883308640d0888d08310ed62448487076a10820fac3d9034208640fa441987b222bc20c443d88be10f2374c42b0f2d10f621e866c8dc724e420746e1884e13fa0c3c44d030d09ce21582728427084c10246678452084c435448f880e123a21fc43f0856215c3334685844e084c467423384661242274c5270a4a139426d84e88cd311043da89428bd7215c31e450b873a106a274c44112891386166828904f112fe202878a8767112c40143af845e220a1bec22f0f16124405fc3c5103502ee2208482814702fc05d84590145035e1eb80d685e30b8c48142d384320eca0a9c5eb02a50a9e224837c80d307ac03442458ed2022407f41ff903612320fac255083207ac15341c7817a003c050807b01f905c611787f4822f109c3ff40d785ce1062034c1410399015e22381ad09c2045c03480d700ae079c315405786560bdc230805681af01a4270866280d3035c08b84e1088e11840d681c705ee0cac03481e700af246c28585030e261c7406d805703e901a60e38171022e06b40fb885100d218cc3708634838f05c427081f710a201a43c4885705ea071a0b8c17105ee045c270813f088e06b425f86390a16125c28183af116505c6270813f0d05045e09f81170cde138422381ad0cc6241c17b88510f1219a430c86ab071e05c208bc4e1088e06b40fb8403053a241c08b88e110a2215c06e82f508620bfc3ff848d09220eec203821b038e0cac11780eb00be0a44178820d03fd071e22381ad0cfa18742748936822f04fc270868306560bdc201844708c206b40fb8857085610dc034869f038e1a541ed82f1022e0914169406990ae0bfc470868505ce0f5c052806901d50bc61ed8857086e238408c82f0822f15b42b78117125e1842178c43f05a6034c0ea405580aa0bc2286c45b0a1919ae213848c848b091437e455385ce0fe448744e192a6138229dc8270401138609f88f50cdd0e561ca837285e3013c17841c789c2071a284c45d09ff08bc24844e987221aaa0ebc1ad1091071e1ac850911a1069e1f2840e833b069c19f413f833a07dc09f413783ae071c09b4495829a244a153c1ed1055069e1ec81a107960f1415381a702cd0ede03a822b032a102444342af829a0ff40cb818484c70b9c37b41a7921e0bb4037419d841a111c0c3c1ad043e0eb423f82af058504fe2238403034e04fc0c3862f0bf6040c1a9862b05be18b41f883b70a3d061e10f848104c6040c082819d03420f640c387db046e1dc4302828b8692180a0cec21f035a18340ce843905161492131c26308c2068437e825484c706b410f8461120e1254131428b89b613fa131c66b033a05c61318666827f087c0d384810aa6040c082810709d206840b8853f0a76061c145813f0dd105c60838105020623d424086fb03d608fc3b1892907b224541458033006e05c429b455391ea069c27481a10c56118412a81ed03d624a43718553105513a647a81a709d218aa37dc6fb0dd10ede1db85248dfb1bb406d8350882f0efc1e28416892b215c3768351085610dc24a46fb820a061a37bc3d710011bb61a888f306a50a2e17c882b00b2106c487832d05160f14423831e8dc70f6420d890f06aa0f1c1fb832d11820e9a0c3c14d12520f641fe8801106e058c0c386e28dd309541268103046d1b9e0ca88da8dc7050441546ab86b6109414c468585ce0d4a30bc19911b50ede0d683b689ff18144a58608876f215c47082f501ba20a41db84fe89d306b410f88f5062624dc0ce8667120e098a24ec3f3093912fe230863903ce247222fc42b10ad0c8622f8320892b07b406a81d08807035c321436f92a21f9a161c3ad05850abe28a83b50f5a1f6206bc0d7055e0b861178606855f0abc346411b924e046421f811a855f199415780d7044e181a157c2e1055e0a7432a81ad088e187c342814b07e6185c3c984ff0a4a083c06e84db0c621e341c0888b0cf10b8622382af05c20c1617a885685c30b8430b861e85c30d642928829035a1952157c0d70456181a0ecc2a1123e14320e3c3f71175069e10781c682a70f5c0158025055e0b8206bc64301ae07644478433086e) (q (ReplayFast.packedGroup 6 0x2440c81250006011c14c807b022e009c014872b0e521c940b781c303821cb439982430e6100262c48229045e15dc00283d1068e00241618116868f162411782310ae100262c4822f0ae9001601e8009000a16ea004c03d06ee0d1c2f385890716154429a88830d390016118803d0b1e16241bb838b0aa217bc0908451068e179c1e980070006001414c80090832045c10d82290b92052c0bc889086ef00f41a385d1000e000c0028299001210642c4804b009a214413b83a50bde0ddc34e845b11ea178a22dc443022e009c014850704de203c3a6875b0a220704185846886ef00f42c4845509fe16021a3c03d0ba21624025804d06ee121c40c8229068d0e9e014802b009601342eb83dd07520dca14cc1570ada0e9c14c818d004a00a42b043a7897e001400180eb03b10e561e882c3843a23ea14cc117007a08c440e82990b1e08a42dd85c9041e0b0c28685ee853314641e8881d022e08c414c8395045e15c21cac3d1043623ec1f48231000e012c11481230b56079c2238925118e19641c5892a8533086c118859111f608a42e5415388a212e208bc11702ae16a427f8572822f00f42d282310b0a055c2d480070096013422d8455024a168c2d383a909de165201ec03d09e608541d3815309e608340ab80290056045c2db85bd0b7e16ac1ea839506e623140d585b9071616cc1ad8816822f0a642ee815707aa250408b84f8853308c42c885cb0bd2075c4138298874f0e9c2c4c1570ad90e3e0ab82310b260e2c1c7892b0b190e9e1b2804b009a0f640d0883d10a20e9a2a8c231000e012c091892a8587052c16143478b920d1c02b85ba8a8714d42ed4273824209ca29ac393071e17ba201c1ab0f250526107814882af08c429a854308060f9401280290446055c3fc818d0b11055e2a8840307a20f94012802b0fe6149c2718919082505462a880250052054410a81568b1308340b04561842a0582279c025005213d2201c40309e600f42b0439587aa0e522b0c02b0b5e0f8422f44f38b76100e2018560853300a401583d506e60e541c582990be1100e1188403007a164409f8589004a00a42794395805200ac1ca4403807a100c2e081538b320a740a944038fe6148c3c882231122100c01ec3d90079100e0128029080613cc2e544038056100c1f085508b8304d401380250052170409f82190f4613d42e445c1804a00a434e821909e914160d48892877b009c42142318b8214142b083bd041a08c418185150f0a0d9c2a145c1804a00a40a683bd042a17021bbc43b06ed17de09a884e86ef00a401583db06ed17ae1f284108baf00a401585d68bbb16dc02b85c68b8306540b283df0b81176e1c885e48553070c0e082a8846308c43df856c8baf10ec43145d5804e00a4422423184621e2427c45cd84de1f5a118c2310ad913e62df85f700ae1732193c277064d121e014802b07b625041b9843b07510ef60ca892886c7226409a87c686c3114435541bd87260f941e984411006149c20f866909ca06f2146c8f50c9d077621581dc84cb0a0424d41018e2e23dc08041278112049a080c71709f21c5c1ae8361077a04041e4848682030d8c08082650e360c2c38742658e2e09941b1828c8203040445388068203040438b436386c61c5a217c131116910a6320813f0ca50a362178429051a11d434744f18e4213c438c428d87860ef420a426586ba0d84146826489f30a34476436386ba0d84474417f806a00e4191412782fe03da064c42f0852032409384768277104427c8302824f0d7c1b1813b024d14ee107865e81930d7c1b180c8870b09241ab42a9870a1192132c2a904c907160d5820f038913c62068710890f0ac4134448385262092153c8090fca0a9a22fc4030d1510fe1d083a300b110f616f82ce87ff1cec1628776857f1df43bc82bf0e790fb615083ec8537101414d82d481770fc405d438987fe116c1c442cd85120a4c1664427920e1ebc485401187ba045400844198bba176c00d440787be1faa109c1af04250fbe07a85f2868f1b7c11786f310a21c3411a86eb0242235c24884930e1210c41e28405068e1c1c06e853b04e50b0e1f782c287db101416a4273889e09ca1d6c35909e10d9e10f88b886070f4423f42c3843a075c090884102e9085e0a6821684e70fb43ee4217880e204a08dc217023507f61d682c303fa11fa030c0fb00c203fa0e5c6c300ae1ae20b6c135039e072c0ea4135826a10ac1814135887e10f41b3832b02da04d4215885704e504d6370813486cf0d9c09a8427091a0f143ea4367883210f422f836684e709cc367416d888a09bc1f6816c8833199c09a43e187ae0b9c14e82aa826b10ac09a88570cdd03c6222883a81df03bc0784385903e11fa139c135070a10f413986f900ae1bc21c2c3ff0cd50d9e37a80570ddd09ce1b38385044e09ca1c2c1350da109ce09a827306cf08a440c42738bae175428b86d0826b09cc09a430390ae1ba433042f1850e0d52139c43d04e604fc21585ea84e710ac216868503bb215c3274135883210ac0ee813508560d2442b87970d95077642b86cc83b70834429419d87160c0a0b6c38f119504d622f8135087a18f409f842d0d0a193a0b4c10306a104d621e843f026a0f4c220838f1012149c29284e509b60d9a09ac60b033a05b421f843d088207742438523092e) (ReplayFast.packedGroup 6 0x816018826480030b1400041ff857e0b0415e873883d304fc34f40ef81de07460d781b10a9a07a2077c43301de086c24840ef843207fc10f821d0c4a15bc0e8821b040a0edc00480ef042d08160ff821f040a086c0ff821f043a18940f781950495081602b86a083ff151c0d881e9836610dc14a41e1889619020e8c1d103c2184410f85fc83c307440ef821b0866123a0efc5f9043a17f20e8c1af0bfd07260a6835d07ba0f320e0c8730fe506de1e583c703fd000e0198002830f0874326418383de22fc0e6802510ed06061118084827311340f04107841e061a080c107020a0404154833106960692080c107020a074415482eb11bd03ce4ab820081bf06dc06f82048173133426d836908ca043c0f280ca8163053c0c0404b841e012a01ec139007902ae06381e8813b02ac0f280ac80b3115423c405580be03aa010c055069d007e28387e50a3d00762b28183003a008400f4023865e0d42010c3af0ad5007e01085830aba008c080851908aa15fc21d847508ee0ca4198832f03de09ec04e857d089e0d6c011801f05ee0c44267849f00b216c40d4859a80b3007c137874e804315fc2c1839f0876157401181010a32016413d84550a3210ec05c80210afa09bc2bd40218046040401280210046007c39f836d0e91027604e80b08173220c22a8479047e0d42051c1a91021016622a8519065e0bec25780a2803b00742aa85650aba060c02c854f07b6008c08087eb11ea143c16f885511c224f4477843c80b316d4296844906b6008c00f805906520cbc2ef82f7062215fc26782c7093e06b42e2405982d215fa00ec565030615740118101003e0adc00e852d0b6a01641a485df0afe0cbc22c887d056a228407982c70b0e02e434c85c5043e1d1202cc1c10b6a0fac22481df0a4a112402c81c883bf14b4245821f0afe0b1c2e241c987d61124010801f096613b41bc838b08f607940f781c90b3d0706135826f0bbe0cbc15a40598046007c194832f0bbe0bdc3eb84d7062100762ae8565003a09bc1a4851f00b210ec1f584490a4e203c1bc838b0a56149426c82f70fae13f419485ad105e076a02cc55d0aca007413784490a3e14941a482a70093136417b892d03be0c6a00ec557065e0124197845910fa10ec23c8475073e07cc0f880590382008c080801d003e0d540478723013a1f4a163c22704650ad622c831c83071594011801f07a60ba427384d50306153c15a8329060a0c4215ac3d305d2137c26e82b505ca0d5c0818530856b0d9415a82c703b6156442b42c78aba14a429788f90a550ad61738357020e04140e8800d04ce0f820e4c1a90391076e0f981f1038208c41ab418387a60ba4266851b0aba0ad40ed87bf0ba6060c2e786170af1060e1e982e9099a13ec26f838d034e17ac16b818d03050ad63df83d305d2137c2ae8263058e0e342fa82630f0a23d42f082b509a2147c2ec42b584c6008c0808323056a1762191c2b7008d0b1e13187bf07a60ba426684fb09be0c8c10682c70a5e17d40ca87850fde086c0c18251049a0b940e042c7841a1efc1f1840f08220b5c0c6856b030713743c287ef058e086c08e8251049a060c1a6810703e200cc0aa432387a6214c41982e885e30f7c14e889f04e10ba6010802306d5000e00184828553000c21f42998006109a0d2c003034907d600181f4852b000c426425f8006097a138c003125d08ce00185168463000c174421780061fa20ebc0031055024e001809282f7000c0bd41d580061eda0e9c0030529074600188dc839f000c3f141c38006228a0e0c003100905ce001873682af000c2614155800612f20a9c0030f05054600187f081eb000c3c0401b8006006a02cc00300b103ce197845911420c7407a80f305e214020a3c32f0699019e0018293102900ae033802a809b0304026412588aa08ca091c22d042d045e09a8868819704d40e740b7826a0752056c13503a101c609a882c80bb11041d5404d812e02b2000c0c1012e0c5400080b68097125c3c881ab0f3622ca024c039006a0be422c8322808f215c14e85c307be1f1201ec2df0f560b3c02e88aa8057000c0aa80ca805304d40e9402780061ee2000c4a3099201c40008270804b03541b14009832a221c0c1859d115d001e00180591046051423b400587aa0e7447840038052000c09a8005041a253c21b802510ae16ba002c029004e0794004815710a6146c28a84db0f5a00143f6802b000e21442df40078052002442985150f5a001428d84db004e07940258231000e048c0eb8447071e1192015c2310b1a075c2dc4005800a08c42c881d70b7900a60a8854a804f000c01483bc804b001402b856680130544001802b001221942e340098006055c1188049008e009c0128007005200ac025804d007a21942f682190012048c2db81cd09ea063410e81e503de051c2f3892b07d2054c2f2403d800608c401588650b1500260018219125100162ea80038b12045c1188027005200140048819007a04940e180030b1a0f440e0859108861d54154875c824b00a4015837511fa0dca001c03d000e012c1188589001220640928173000500f62c48009103200f4025804d074e0e920b9c77302e61d820e1c58900122064002803d0a8607042f8838d0bd1070600488830b11000e0048003008e08c414c807b0e6a001c02582310b12)))) (q (q (ReplayFast.packedGroup 6 0x37e220842081b70fcc24287f303c103561f283f10ce50126229804881a30f2421a833e819f04c405540cd86be0a8444b40c98f8a09da062c441113a119a05ec12f040902de22785cc81671a4405982ff0f3d026e090822307d60d6c0d4844b0136140c27584b5062a078a052c3e707221b8a04dc3f3044606a410382ee811306341c5893280eb0d6403a408180ae1a7201cc2e300720fec482814f04e101ee1fe83d9029a0abc443833d026e059203ac1ab0a2500161eb83e110ae0a7417382fd05620d3416e800502ba142a036c06d049501ce08c825680cf04d4440839b00160ccc0b9402d86921072008c9171245000e00183af08bd003620082848007003410c855b00060042006c0670f620034318865505021994016829d0c3e117c47f822b01920aba033c0e50c62195414086650ab60034016861f039e2322016c68d005a19e2006c68907a21a3433c828108961a2400683e5076e02dc20e405b8102128402d406187fa0664454401b85ee1092001c0030649003e22981ad1051001e1fe81971219000e1d78003044e08ac06880dd0251000e00181a1001e11cc0018007014a033c127801b12aa085403d401b814a03fa003c00f014a000c14b846b08de001c10e80fc801f000c0528911001e006c03380db01b21e5a00dc00f00060294488806101b611b423881ef019a090c003807500e6003406f88e5111e0544070801a80c302944888233001e000c052891100c2033c06a80fb12aa01ec006809b039a0e0405381b102be05640e180c480c3003c052806101fa01d403d824e80c3003c0528911042e01844aa8337114e01ec006809b005e10dc09d40678346019c084407b84320032007c003014a044407d80fd019e02f4044800f032a01ea088c0a50006085c07fc1950489000e052812b01b607c406680030221033607e80cd01fd044609580db0cca0cdc14781108257029412941298d1a187c321849d0ca9044614e834482130fec01c8109059a0692084c3bf078a1052071c135015a10cc23b40e1886e096a06cc42b086211da03bc0770d61034e0e4814d11cd01e60df842e802301e400840b7816e1a32008c01101a30d0c14e8664816f19e41a486708023181c07080e30532241c00881b1021a044c05b80d3019500463038299029e241c3488011053a0f7c19f87bd086e117c06881150162095c0b1817d0251034614086910e86117c14e833f086210ac48388e908e90046140801104d21d0a038c39300e1031634686430962187c0e0868681371e7422f407980f2181a006c00d0d11023e0ef808e813310a4340408f810a1254308408d88961134320408783961b5a03fc87708661e7203cc0e502a500a60f5802880bf017c35040778d46015c352406f80de1a72014c1b1005101be32d81e90c91017e32f80570c9900e60198039059d001e019800680a719dc33a8651027e18fa028c60f0c2217fc09f85fc809f15ac2a0813f0a9100ee24c87c30bd500361e8800c805b112c201401d90ea104a006c68d0c3e19540a486308003000406a800d0a32101419d82a10599003600080d5001a0c94376801d00020344120880a803b00340008851003a026c028809904f90076006800101aa102c428805311e613c4068802508620d02006c78f078611540128000801707bc12a400182f60034000808710a2023c0168293003a099416482cb001601bc4908324803b00b41498087001a0004047804f10a21e24254803b080a007201dc00d10a2013c028402d8002013c1a98606803b0a6c005806e801b1e3c1e280871106013c114834300be082c0754001856e102c000885100a60bcc027878900ee036403c4001805a1e3c1e283bb0816021c28c807f110608ec1558001115e12ec0a0800d02d5000601680d9010e023402781090816146403f878f078a220c22a823f07760aac4288461003a09943c484a9000100b6043878f078a02344528342800300b419881d508ee04440628001087600ec133812b0569062e0ff83ff057d01e6043804f00f2214413281d500020c3c19d828f0eea10343b2407f85260d2c456400182221cec3bb87590efa1d9c03f8000807707fc01d808101061cba047c18b011e0d4a043c08702f7071c4364087857a013c14a8325010e21441a982df00a1021e06c82f3055a0cea027c295046a021c117881d009e1da2043c29502060c9203bc40505e605ec043807700260a8c27042bd838e180215bc241017f124405f8492838f0a5411a8325009e08bc40e81030ed2033c0e34295852a07bc14a8135056e1154428840b039a11dc0a0829702320e9215bc219052b220c3df822f04520a52156c28f055906d60da801a856b00340aa429f8c1e17f402b85fe818b03040628756852b17ec2ff85fd072a17e20b3c3df02cd07563a08755081a1d42003c089000d014630586050c0620d4307402f83aa02b2016c02f0059013e028804f0675014e14b83a900a60cea144c1df0bfd0a06318820f0ca909f611780fa84f70efc437426b87762422132c28904f5092e1ef82b0843b208407f4217819e2082018c3d10a3a0c0a016c031005905ee1678289080a0b44167829f04f104ee0bd825a822304443bf82810eed0446141827d0ef500a6088802882170f4409d40b7806e02da016c02d0e4d03360668820816f075400d810b016d) (q (ReplayFast.packedGroup 6 0xc343b6405182060a7a022c0570c9d01060828103048e02441248041114e014408b829e808309041098249048e040c0828091053e01440578045027a00cc23d80410699014603f80e300d200ca006c2750a1e0194211837f0019011e0158002808b06cc065403f828a00fa001c383000500f6284800102d100de081800906a100ae0818006803f0f8c4634019803e19fc00c8683004b0fe43c58006803f04dc1e880190d060004329801f002a21ec31782c30c81007e3df86828033006433f86630132001433c4019803218bc32981070c8100662408219003e1a0406f864108521f240d7811b002a006433d80db079e01c200fc641003e19ec039838105a619f41c581c10029007e00f885d044e001a00fc359011a19041e882190ca60d9c0d685270a4a1394414830706d6043c0984013889208844a6852709c6203c1e88149072204fc070837b1246024c02e811f032209fc0554009801200463d98006801323d4004832f0cd9002614680570911001e00f85150f0a004430885fd006e17f40088611003e14543c280090bfe087c45c860d07b2014400381970c0e004c30287db0515002600f85150f0a004430882150bfa1fcc00a82250f92065400481090101001e0088611003e14543c28007002a1fcc2fe40078022184400f85150f0a17f419a83390c1a086c003401f8c0e007c30680250c120f5403186030c020b9c13188e1008e01f40c54025803e18341b28601120e0b9c1f082dd0699007e008861107a211fc30088f510ae238430282f5086e10c4012860b005618241c6801f0c0600f4203402b91ea1814483829d041a004430883db012a17fc01587cf0f7a00542fe8045013617ea012c0110c2223d4302844b11c2215c0548431086e0bd42158907041a009430483db012a17fc0158203019a086c2fe80471172165c1c385251136183a04ac20d041e17ec08c812a804b0a741068365004a01541ef8290804b0044308802b0406086c2fe88b90a4a13a4282860f0bf607bc0128880808b0f1c00886110bfe07443fb82090bfa039c0e0838b0089004604a860510a2182c22780110c1a0f8c17b8789002a17f409080eb06c213ac1c8826f0c1e146430140eb8bfa06a40d685fb10c217fa04ac787002a02543af860308ba004430683d111aa214424685ff0bfa0a2430583c502961144090817901e5025622e849104520a7a008c607012a0044300409587f20ec414f402380460252072c02301f9019e0118066805f008c01740dd8046040206bc023025d034e01181da8057008c01540ad80460aa2053c0230531028601181f4810b008c13840458046097a021c0230461010601181d2807f008c3d340358046055a019c02302a9009e0118026804b0094056401d87ca0072011c533006a008c072854c804700fc01a80dd004615bc0198547020e127429f85370432002201fc03501ba008c01f856e806b00cc01a80f90206156a01fc2270456153400a849d0a8d00de3f980148047008c01b87f50ac500de01b803f024614da01fc03f0ad20e242af83910086102c02283a9006e151c0908760807f156c050854d010a1154020803f008601143df88770a8e00541ca88ea814304942994095814e06d407540938882233421c408784320e0443287cd03d6132a031c2a103f20fec03187da8007000c303408182c209ac13d80d280ef04cc1024075814203b44334013865e116403a8839085605fc23d801308360bac176802680270cbc03a847b0286116441c842b02fe07cc0eb801280eb0cbc03a83a107460e640a383510126096203ac2e30699004622a83f9107e004406b4013870a11ea008c953043608b4117823d0046004400980770336067c0d080810d5e1b5422982f700ea055436c407588aa11e443d843b0d6601d436d4081848200041a882e080ef06840098011045e08b4114821b022201dc3af8001010101de03b818d01ee02541fa814b024205d425684ab09da1e441398201010e03741b7411184820d4422f40f780ae1b4a04ac85100ae1b7203ac20f00e9004e4288023047a08e411782290482025407b845d06de1aec17c824106a20cb41f78013064d03de35d83510002049a04ac40503b20a8408882d105aa025414380f6824f068435f4011845e08a400886b4810b0cbc00040118022008c11782290482067c0cd86c502aa0d42008c1a1045e08b411486c90d8e063435283d1010a00444ad408590a21962011c22f0a65006e1ad844f0036141a00ac61f0bf20054011861c802b0c4c08180150c4a05c4310802980020d4200ac5370206021430a813f0c46112c1a9835106660bdc14c8015015e186416f82e70462186c310802906920f44309871f10e1008e04285090c4a040c30a813f0046188a06fc0df0d0611143504111849e049c12a408b811618940c3865e8117006431d82210c29001e00381110116168207ac0f50c9d04de340864100ae194a07bc1d9103a1d7c4288789045203dc009827907d9005e4a484f68027005c00940d181a21fea098c0d1030504be06882f0804b0344012406381a2018a095c0d102d904a606887c08223034447f410981a2221207fc3d1034d03f60f581ed03ad029622180a48147079c05140f58c7a04fc3364019843e0602009c01300320a9407a40e18886038207dc65d043e192a070c3e312b1) (ReplayFast.packedGroup 6 0x1400f8013000e18f2009c90700260a741ef81ef04320654444825500d6027c0174007800a0004083800d0432007c00180130dce001a009c1ef0432010409882370226029a002c001000a0054010864b035a000c00b81030026088422583f3090a148c025800d0432149425b825503ca04e408e810d014d008600180170206004c0008005002a088422583f3090a148c00f804b001a086429284db027e09540f280c508ca0ca4026834f01ca01ba00bc0130002001400a822108960fcc2428523003e012c0068219000608dc00b40138002001400a822108960fcc2428523003e012c006852709c606340d0806f07a217ac1c5838109c60fcc1e884130bd60a0c11087d102ee052c00983ad116e0aec325805b0939005e01582508027191409f8692800b00140ca801f0002001c1db8053004e0d241ef8069001a086442c8084800b000c0008007076e087c10d844b003e001406a806f01f618fc1e8801300590016081819504c60ff4050807a8003005c002865f10b6005c002865f0006002402381dd0cb600043278059069e0b9406940058012006400b800508ae1964010865104de18ec1a480230cb60ecc15380490a49008e00b801d000500163278003002e0084328800900320d2422583f1008e0774002865b07a20ecc29384e3083a083414e802308ee022412a402383e207cc021806d0069008600180211186001a010c00305be193a00bc0170c9d007e1be8006802f001c32e8029002e197c01284bf0041005e32e80290046196c00f800d03a200e432b80170ca20834033886507021f3413087e08047008c001403986ca001c00180170ca20b7c2038103120e0b741a740178cba11040148003002e00e2014c0070cba000c0148651098e00ec25f865f0882022c4a3403b8072000a014c003005200e6011865a8053001c00183030a2a00f43c2865f0a3e23d400c40098012000a012c65b0aa6000a011c0230aa6197a011c0390ca223d400c893f053a001432e81dd0052147c292852309b2136c24b802310a6195c195847d016e0e2c32c83f702b5008e47a8019000a1974225820d06560bdc1f0825d0072194428f852509a6136c1888023004a119a01cc3d707f6015a014c3490ca200e4003402383a20f8412e832b12360bdc04e83108043000c009c0130ca218ec22380170046197a00bc01f001a07441e88045026a083401080190a3e149403884db0cae0f6c48d809d0f41004e230802300a6013c022801f001a118402f813f0026151402689610116005a011c03d008a0834470802910ae0bfc02a81b70045005e22083d1002e017401d809305b60b64067407381160edc003404588c20112018c0a7000d007e107864f041e007c32c80310ca2019e20083df00af035c02b403187be083c018853b03ba23d400c851f069214940de84db0cae246c0df87a08063019c001401f80ea02fc03a820f07a206e429d807300ee20c400f816f031a00540a6803080ef079c0194075841e0e4410d807500e614ea03ac21b045a18ec051801480e70e4421c805d0126149418081bb056500c61c88831126a19a408e8511030a203c2718409014a1942009c1f707a20f94220813f08c2102c2a085450c8e0e4403980130076042c106803301de021c05c86448027136c49a81e508820e4423180c707ca13b41b8827f06f604b41e880130326020c00b803104360834020407387a20f9409f85450a82004c00a839106b613ec28d8525124603fc23f84391286063416b821b03f6001c1dc8189057218fa034c04b0a46083c1da880d0f29019e01e800680cb005432f808b1121003e32681ad05ee12cc032800f125a0d6434d8695072e095c21d810f08ee07940e285f70019019622b869b0c9a06b449640578542015a031c6770d3609bc341405786860cfc17f80d0803f110c00f401787ca005c2074051871a006a00fc391003d00de08a80b1085a22c2014c0210051002601b87cb00a20022010c02100130024483879905f20c8418f83c10699011631e80450cd9008601b840b11ea1e643e580750be60084290405180ea17cc1a8404d87160e4c1c08644804f03d43374025837e0032011c02302cd00760d080dd06a20d4c1768333015a105c198833f004e0362006c00d00a2001a006c00d0c5e23d4315400d800618b4006862b004a18e41a480050c6e02ec195852509b2136c05b847d033a18ca006c0250c7218b41f885390c6a0f4431588f50c5e112c1a4851f0a4a134c26c84db001a18dc20f80b305ee11f4195887901e2246c06180570622013404b84a5094e01dc26282db003a01e409f821080af0c3c3a9400d804a18e431a862d0c5623d4317851f0a4a136429384e30fa20d24225829d07a20fc429c853d01660bdc02b8629120e0f7c0318961002a0884006826d00ca0c643a980c1009a129403385eb0fbe104c16d80bc80cf063c0c8849a80cb0d241858752801b0bdc18b832906160c243a7800d0e95018e01286390c5a147c29284d9069218cc064826f016e0c2c3a740579276001a012c00712a6009431a800102d2000a028c003020621543154041849a008c127403f8432019a019c63b041e189a011c003020a01040ca81030492090401188830336023c05a8091006611ec01f8056804709041238103120e014442f87a501d2008a02bc7470ede))) (q (ReplayFast.packedGroup 2 0x7c002869f000a007c000800f001613041f18007007e1a6a005c01f00e600143268001001e12b42608007043200fc005869b031a065400a81210fbd001e002801f001a019420481290cdd0016002844b003e00040038017001a00cc0d5879303fa0054039863f07e20d2420e83d107a619240308644802f) (q (ReplayFast.packedGroup 1 0xac00e8007000a007c3268453000206b434f866f0cee0f9c189800f05ee1304009800d00ca258434d806300a2006c27586950716047401b8030800f) (ReplayFast.packedGroup 0 0x480110032001400f805f0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13751 : (runProg 6 (evenMask 217) (s13751,get4 s13751 0) p13751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s13751 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z1473 u61 61),(R u117 Z2844 117),(R (R (R (R Z4739 u14 14) u15 15) u38 38) u78 78)⟩,⟨(R u4 Z341 4),(R u4 Z1828 4),Z3211,(R (R Z4873 u14 14) u78 78)⟩,⟨(R u96 Z790 96),(R u46 (R u42 Z2137 42) 46),Z3833,(R Z5567 u48 48)⟩,⟨Z1165,Z2659,(R Z4106 u15 15),Z1165⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),Z1568,(R u57 Z2922 57),(R (R Z4780 u14 14) u78 78)⟩,⟨(R u65 Z424 65),(R u117 (R u109 Z1911 109) 117),Z3382,(R (R Z4902 u14 14) u78 78)⟩,⟨Z935,(R Z2238 u111 111),Z3881,(R (R Z6710 u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2709,Z4290,(R u96 (R u86 Z1223 86) 96)⟩⟩,⟨⟨(R u68 Z161 68),(R u96 Z1640 96),(R u57 Z3000 57),(R (R (R Z4804 u14 14) u78 78) u91 91)⟩,⟨(R u4 Z548 4),Z1986,Z3593,(R Z4968 u15 15)⟩,⟨(R u68 Z1012 68),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R (R (R Z3989 u14 14) u78 78) u91 91),(R (R Z7117 u64 64) u128 128)⟩,⟨Z1302,(R u117 Z2741 117),(R Z4374 u38 38),Z1302⟩⟩,⟨⟨(R u65 Z212 65),Z1750,Z3052,(R (R (R Z4838 u14 14) u38 38) u78 78)⟩,⟨(R u109 Z638 109),Z2059,Z3776,(R Z5228 u48 48)⟩,⟨(R u86 Z1123 86),(R u121 (R u117 Z2550 117) 121),(R (R Z4034 u14 14) u78 78),(R (R Z7632 u64 64) u128 128)⟩,⟨Z1363,Z2806,Z4605,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1498 u125 125),(R u117 Z2848 117),(R (R (R Z4745 u14 14) u15 15) u78 78)⟩,⟨(R u68 Z366 68),(R u68 Z1853 68),(R (R Z3235 u61 61) u64 64),(R (R (R Z4885 u14 14) u48 48) u78 78)⟩,⟨(R Z806 u78 78),(R u46 (R u42 Z2147 42) 46),Z3858,Z5811⟩,⟨Z1179,Z2665,Z4198,Z1179⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u96 Z1583 96),(R u121 Z2932 121),(R (R Z4785 u14 14) u78 78)⟩,⟨(R u65 Z431 65),Z1963,Z3427,(R Z4928 u15 15)⟩,⟨(R Z968 u91 91),Z2242,Z3906,Z6957⟩,⟨(R u57 Z1239 57),Z2717,Z4310,(R u57 Z1239 57)⟩⟩,⟨⟨(R u68 Z165 68),(R u96 Z1649 96),(R u57 Z3010 57),(R (R (R Z4809 u14 14) u78 78) u91 91)⟩,⟨(R u68 Z574 68),Z2009,Z3647,(R Z4976 u15 15)⟩,⟨Z1023,Z2418,(R (R Z3993 u14 14) u78 78),Z7145⟩,⟨(R Z1312 u58 58),(R u117 Z2747 117),Z4406,(R Z1312 u58 58)⟩⟩,⟨⟨(R u65 Z219 65),(R Z1763 u106 106),(R Z3076 u58 58),(R (R (R Z4844 u14 14) u38 38) u78 78)⟩,⟨(R u109 Z645 109),Z2071,Z3784,(R Z5294 u48 48)⟩,⟨(R u86 Z1127 86),(R Z2582 u58 58),(R (R Z4040 u14 14) u78 78),(R (R Z7747 u64 64) u128 128)⟩,⟨(R Z1415 u32 32),(R u53 Z2810 53),Z4682,(R Z1415 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1521 u14 14) u22 22) u32 32),(R Z2881 u64 64),(R (R (R Z4750 u14 14) u15 15) u78 78)⟩,⟨(R u68 Z377 68),(R u68 Z1860 68),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z4890 u14 14) u78 78)⟩,⟨Z892,(R (R u42 Z2160 42) u58 58),Z3862,(R (R Z6490 u64 64) u128 128)⟩,⟨Z1192,Z2671,Z4242,Z1192⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1594,(R u121 Z2937 121),(R (R (R Z4792 u14 14) u48 48) u78 78)⟩,⟨(R Z490 u106 106),(R Z1974 u110 110),Z3550,(R Z4934 u15 15)⟩,⟨(R u4 Z987 4),Z2285,(R (R (R Z3973 u14 14) u15 15) u78 78),Z6990⟩,⟨(R u121 Z1270 121),(R u53 Z2725 53),(R Z4325 u91 91),(R u121 Z1270 121)⟩⟩,⟨⟨(R u68 Z170 68),(R (R u96 Z1656 96) u128 128),(R u57 Z3014 57),(R (R Z4815 u14 14) u78 78)⟩,⟨(R u68 Z583 68),(R Z2027 u111 111),Z3708,(R (R Z5001 u15 15) u38 38)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z4002 u14 14) u38 38) u78 78),(R (R Z7162 u64 64) u128 128)⟩,⟨Z1337,(R u62 (R u53 Z2755 53) 62),(R Z4498 u38 38),Z1337⟩⟩,⟨⟨(R Z303 u15 15),Z1787,Z3094,(R (R (R Z4852 u14 14) u48 48) u78 78)⟩,⟨Z734,Z2079,Z3805,(R (R Z5453 u38 38) u91 91)⟩,⟨Z1135,Z2608,(R Z4054 u15 15),(R (R (R Z7795 u64 64) u111 111) u128 128)⟩,⟨(R u96 Z1438 96),(R u53 Z2820 53),Z4698,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 (R u86 Z1537 86) 96),(R Z2909 u128 128),(R (R (R Z4772 u14 14) u38 38) u78 78)⟩,⟨(R u65 Z415 65),Z1871,Z3335,(R (R Z4895 u14 14) u78 78)⟩,⟨(R u86 Z908 86),Z2212,Z3875,(R (R Z6670 u64 64) u128 128)⟩,⟨(R u96 Z1217 96),Z2697,(R Z4266 u38 38),(R u96 Z1217 96)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u96 Z1634 96),(R (R u121 Z2945 121) u125 125),(R (R Z4798 u14 14) u78 78)⟩,⟨Z526,Z1979,Z3577,(R (R Z4957 u15 15) u91 91)⟩,⟨(R u68 Z1004 68),(R Z2291 u106 106),(R (R Z3985 u14 14) u78 78),(R (R Z7021 u64 64) u128 128)⟩,⟨Z1288,(R (R u53 Z2736 53) u61 61),(R Z4350 u91 91),Z1288⟩⟩,⟨⟨(R u68 Z174 68),(R u65 Z1700 65),(R u121 Z3028 121),(R (R Z4821 u14 14) u78 78)⟩,⟨(R u68 Z590 68),Z2036,Z3719,(R (R Z5038 u15 15) u48 48)⟩,⟨(R u86 Z1103 86),(R u57 (R u53 Z2512 53) 57),(R (R (R Z4022 u14 14) u48 48) u78 78),(R (R Z7282 u64 64) u128 128)⟩,⟨Z1342,(R u117 (R u86 Z2783 86) 117),Z4537,Z1342⟩⟩,⟨⟨Z329,Z1815,(R Z3101 u128 128),(R (R (R Z4869 u14 14) u48 48) u78 78)⟩,⟨(R Z753 u111 111),(R u121 (R u109 Z2121 109) 121),Z3827,(R Z5531 u38 38)⟩,⟨Z1155,Z2634,(R (R Z4073 u15 15) u38 38),(R (R (R Z7831 u64 64) u111 111) u128 128)⟩,⟨Z1448,(R u117 Z2834 117),(R (R (R Z4734 u14 14) u15 15) u78 78),Z1448⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1495 u125 125),(R u117 Z2845 117),(R (R (R Z4740 u14 14) u15 15) u78 78)⟩,⟨(R u4 Z353 4),(R u4 Z1837 4),(R (R Z3232 u61 61) u64 64),(R (R Z4875 u14 14) u78 78)⟩,⟨(R u96 Z794 96),(R u42 Z2138 42),Z3835,(R Z5568 u48 48)⟩,⟨Z1176,Z2660,(R Z4117 u15 15),Z1176⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),Z1571,(R u57 Z2927 57),(R (R Z4781 u14 14) u78 78)⟩,⟨(R u65 Z427 65),(R u117 Z1913 117),Z3386,(R (R Z4922 u15 15) u91 91)⟩,⟨(R Z964 u91 91),Z2239,Z3882,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u96 Z1226 96),Z2710,Z4294,(R u96 Z1226 96)⟩⟩,⟨⟨(R u68 Z162 68),(R u96 Z1643 96),(R u57 Z3001 57),(R (R (R (R Z4806 u14 14) u48 48) u78 78) u91 91)⟩,⟨(R u4 Z554 4),Z1990,Z3594,(R Z4970 u15 15)⟩,⟨(R u68 Z1013 68),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R (R (R Z3990 u14 14) u78 78) u91 91),(R (R Z7136 u64 64) u128 128)⟩,⟨Z1305,(R u117 Z2742 117),(R Z4394 u48 48),Z1305⟩⟩,⟨⟨(R u65 Z213 65),(R Z1760 u106 106),(R (R Z3073 u58 58) u64 64),(R (R (R Z4840 u14 14) u38 38) u78 78)⟩,⟨(R u109 Z640 109),Z2064,Z3778,(R Z5278 u48 48)⟩,⟨(R u86 Z1124 86),(R u121 (R u117 Z2551 117) 121),(R (R Z4036 u14 14) u78 78),(R (R Z7659 u64 64) u128 128)⟩,⟨Z1367,(R u53 Z2807 53),Z4606,Z1367⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1499 u125 125),Z2859,(R (R (R Z4746 u14 14) u15 15) u78 78)⟩,⟨(R u68 Z367 68),(R u68 Z1854 68),(R Z3237 u61 61),(R (R (R Z4886 u14 14) u48 48) u78 78)⟩,⟨(R u65 Z840 65),(R u46 (R u42 Z2149 42) 46),Z3859,(R Z5843 u48 48)⟩,⟨Z1180,Z2666,Z4230,Z1180⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u96 Z1587 96),(R u121 Z2933 121),(R (R (R Z4787 u14 14) u38 38) u78 78)⟩,⟨Z440,(R Z1971 u110 110),Z3538,(R (R Z4930 u15 15) u48 48)⟩,⟨Z970,(R u42 Z2245 42),(R Z3914 u91 91),Z6969⟩,⟨(R u57 Z1242 57),Z2718,(R Z4314 u91 91),(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 Z166 68),(R u96 Z1653 96),(R u57 Z3011 57),(R (R (R Z4810 u14 14) u78 78) u91 91)⟩,⟨(R u68 Z577 68),Z2010,Z3689,(R (R Z4991 u15 15) u38 38)⟩,⟨(R u53 Z1038 53),Z2498,(R (R Z3994 u14 14) u78 78),(R (R Z7151 u64 64) u128 128)⟩,⟨Z1330,(R u117 Z2751 117),Z4410,Z1330⟩⟩,⟨⟨(R u86 Z264 86),Z1765,Z3086,(R (R (R Z4845 u14 14) u38 38) u78 78)⟩,⟨(R Z646 u78 78),Z2073,Z3786,Z5307⟩,⟨(R u86 Z1128 86),(R Z2585 u58 58),(R (R Z4045 u14 14) u78 78),(R (R Z7762 u64 64) u128 128)⟩,⟨(R u96 Z1431 96),(R u53 Z2817 53),Z4690,(R u96 Z1431 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1527 96),(R Z2883 u64 64),(R (R Z4768 u14 14) u78 78)⟩,⟨(R u68 Z378 68),(R u68 Z1862 68),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z4891 u14 14) u78 78)⟩,⟨(R u86 Z895 86),Z2189,Z3866,(R (R Z6529 u64 64) u128 128)⟩,⟨(R (R Z1203 u22 22) u32 32),Z2677,Z4250,(R (R Z1203 u22 22) u32 32)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1595,(R u121 Z2938 121),(R (R Z4794 u14 14) u78 78)⟩,⟨(R (R Z491 u78 78) u106 106),(R Z1975 u110 110),Z3566,(R Z4948 u15 15)⟩,⟨(R u4 Z990 4),Z2287,(R (R (R Z3976 u14 14) u15 15) u78 78),Z6999⟩,⟨(R u121 Z1271 121),(R u53 Z2726 53),(R Z4334 u91 91),(R u121 Z1271 121)⟩⟩,⟨⟨(R u68 Z171 68),(R (R u96 Z1657 96) u128 128),(R u57 Z3015 57),(R (R Z4817 u14 14) u78 78)⟩,⟨(R u68 Z586 68),(R Z2028 u111 111),Z3710,(R Z5009 u15 15)⟩,⟨(R u117 Z1064 117),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z4004 u14 14) u38 38) u78 78),(R (R (R Z7171 u64 64) u111 111) u128 128)⟩,⟨Z1338,(R u62 (R u53 Z2758 53) 62),(R Z4509 u38 38),Z1338⟩⟩,⟨⟨Z322,Z1808,Z3098,(R (R Z4855 u14 14) u78 78)⟩,⟨Z737,Z2081,Z3806,(R Z5503 u91 91)⟩,⟨Z1146,Z2609,(R Z4058 u15 15),(R (R Z7796 u64 64) u128 128)⟩,⟨(R u96 Z1439 96),(R u53 Z2821 53),Z4706,(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1553,(R Z2910 u128 128),(R (R Z4773 u14 14) u78 78)⟩,⟨(R u65 Z418 65),(R u117 Z1900 117),Z3355,(R (R Z4897 u14 14) u78 78)⟩,⟨Z914,Z2215,Z3876,Z6682⟩,⟨(R u96 (R u86 Z1219 86) 96),Z2700,Z4269,(R u96 (R u86 Z1219 86) 96)⟩⟩,⟨⟨(R u4 Z158 4),(R u96 Z1635 96),(R u121 Z2974 121),(R (R (R Z4799 u14 14) u78 78) u91 91)⟩,⟨(R Z540 u91 91),Z1981,Z3586,(R (R (R Z4959 u15 15) u48 48) u91 91)⟩,⟨(R u68 Z1006 68),(R Z2292 u106 106),(R (R Z3986 u14 14) u78 78),(R (R Z7026 u64 64) u128 128)⟩,⟨Z1289,(R u117 Z2737 117),(R Z4354 u91 91),Z1289⟩⟩,⟨⟨(R u1 Z186 1),Z1706,(R u121 Z3036 121),(R (R Z4822 u14 14) u78 78)⟩,⟨(R u68 Z592 68),Z2040,Z3756,(R Z5043 u15 15)⟩,⟨(R u86 Z1108 86),(R u57 (R u53 Z2518 53) 57),(R (R (R Z4024 u14 14) u48 48) u78 78),Z7550⟩,⟨Z1344,(R u117 Z2785 117),Z4538,Z1344⟩⟩,⟨⟨Z330,Z1816,(R Z3103 u128 128),(R (R Z4870 u14 14) u78 78)⟩,⟨(R Z754 u111 111),(R u121 Z2123 121),Z3828,(R Z5535 u48 48)⟩,⟨Z1158,Z2635,(R Z4077 u15 15),(R (R Z7832 u64 64) u128 128)⟩,⟨Z1449,(R u117 Z2835 117),(R (R (R Z4735 u14 14) u15 15) u78 78),Z1449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1496 u125 125),(R u117 Z2846 117),(R (R (R Z4742 u14 14) u15 15) u78 78)⟩,⟨(R u68 Z361 68),(R u68 Z1848 68),(R (R Z3233 u61 61) u64 64),(R (R (R Z4883 u14 14) u48 48) u78 78)⟩,⟨(R u96 Z803 96),(R u42 Z2140 42),Z3837,(R Z5571 u48 48)⟩,⟨Z1177,Z2661,Z4190,Z1177⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u96 Z1581 96),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z4783 u14 14) u78 78)⟩,⟨(R u65 Z428 65),(R u117 (R u109 Z1914 109) 117),Z3417,(R Z4923 u15 15)⟩,⟨Z966,(R Z2240 u111 111),Z3883,Z6899⟩,⟨(R u96 Z1228 96),Z2715,Z4298,(R u96 Z1228 96)⟩⟩,⟨⟨(R u68 Z163 68),(R u96 Z1644 96),(R u57 Z3002 57),(R (R (R Z4807 u14 14) u78 78) u91 91)⟩,⟨(R u4 Z560 4),Z1995,Z3603,(R (R Z4972 u15 15) u48 48)⟩,⟨(R u68 Z1015 68),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R Z3991 u14 14) u78 78) u91 91),Z7137⟩,⟨(R Z1310 u58 58),(R u117 Z2744 117),Z4397,(R Z1310 u58 58)⟩⟩,⟨⟨(R u65 Z214 65),Z1761,(R (R Z3074 u58 58) u64 64),(R (R (R (R Z4842 u14 14) u38 38) u48 48) u78 78)⟩,⟨(R u109 Z641 109),Z2067,Z3780,Z5281⟩,⟨(R u86 Z1125 86),Z2560,(R (R Z4037 u14 14) u78 78),(R (R Z7666 u64 64) u128 128)⟩,⟨Z1394,(R u53 Z2808 53),Z4674,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,Z2878,(R (R (R Z4747 u14 14) u15 15) u78 78)⟩,⟨(R u68 Z371 68),(R u68 Z1857 68),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z4888 u14 14) u48 48) u78 78)⟩,⟨Z859,(R u42 Z2151 42),Z3860,Z5863⟩,⟨Z1182,Z2667,Z4234,Z1182⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u96 Z1588 96),(R u121 Z2934 121),(R (R Z4788 u14 14) u78 78)⟩,⟨(R Z461 u14 14),(R Z1972 u110 110),Z3539,(R Z4932 u15 15)⟩,⟨(R u4 Z978 4),Z2273,Z3950,Z6980⟩,⟨(R u57 Z1248 57),(R u53 Z2721 53),(R (R Z4321 u38 38) u91 91),(R u57 Z1248 57)⟩⟩,⟨⟨(R u68 Z167 68),(R (R u96 Z1654 96) u128 128),(R u57 Z3012 57),(R (R (R Z4812 u14 14) u78 78) u91 91)⟩,⟨(R u68 Z580 68),(R Z2024 u111 111),Z3696,(R (R Z4993 u15 15) u38 38)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R Z3996 u14 14) u78 78),Z7156⟩,⟨Z1335,(R (R u117 Z2752 117) u125 125),Z4418,Z1335⟩⟩,⟨⟨(R u86 Z270 86),Z1770,Z3088,(R (R (R Z4846 u14 14) u38 38) u78 78)⟩,⟨Z732,Z2076,Z3787,(R (R Z5424 u48 48) u91 91)⟩,⟨Z1129,Z2602,(R (R Z4046 u14 14) u78 78),(R (R Z7775 u64 64) u128 128)⟩,⟨(R u96 Z1432 96),(R u53 Z2818 53),Z4692,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u86 Z1528 86) 96),(R Z2906 u128 128),(R (R (R Z4769 u14 14) u78 78) u91 91)⟩,⟨(R u68 Z379 68),(R u68 Z1863 68),(R (R Z3263 u111 111) u125 125),(R (R Z4893 u14 14) u78 78)⟩,⟨(R u86 Z897 86),Z2207,Z3873,(R (R Z6597 u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2693,(R Z4254 u91 91),(R u96 (R u86 Z1210 86) 96)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1599,(R u121 Z2942 121),(R (R Z4795 u14 14) u78 78)⟩,⟨(R (R Z492 u78 78) u106 106),(R Z1976 u110 110),Z3574,(R (R Z4952 u15 15) u91 91)⟩,⟨(R u68 Z999 68),(R Z2289 u106 106),(R (R Z3982 u14 14) u78 78),Z7007⟩,⟨(R u121 Z1279 121),(R u53 Z2729 53),(R Z4345 u91 91),(R u121 Z1279 121)⟩⟩,⟨⟨(R u68 Z172 68),(R (R u96 Z1658 96) u128 128),(R u121 Z3026 121),(R (R (R Z4819 u14 14) u48 48) u78 78)⟩,⟨(R u68 Z587 68),(R Z2029 u111 111),Z3713,(R Z5025 u15 15)⟩,⟨(R u117 Z1067 117),(R (R Z2505 u111 111) u128 128),(R (R Z4005 u14 14) u78 78),(R (R Z7172 u64 64) u128 128)⟩,⟨Z1339,(R u117 Z2780 117),(R Z4510 u38 38),Z1339⟩⟩,⟨⟨Z327,Z1813,(R Z3099 u128 128),(R (R Z4856 u14 14) u78 78)⟩,⟨Z743,Z2083,Z3823,(R Z5523 u38 38)⟩,⟨Z1151,Z2610,(R (R Z4062 u15 15) u91 91),(R (R Z7817 u64 64) u128 128)⟩,⟨(R Z1444 u91 91),(R u53 Z2822 53),Z4717,(R Z1444 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z1564,(R Z2911 u128 128),(R (R Z4775 u14 14) u78 78)⟩,⟨(R u65 Z421 65),(R u117 (R u109 Z1905 109) 117),Z3357,(R (R Z4898 u14 14) u78 78)⟩,⟨Z917,(R Z2236 u111 111),Z3877,(R (R Z6685 u64 64) u128 128)⟩,⟨(R u86 Z1221 86),Z2703,Z4270,(R u86 Z1221 86)⟩⟩,⟨⟨(R u68 Z159 68),(R u96 Z1637 96),(R u121 Z2976 121),(R (R (R (R Z4801 u14 14) u38 38) u78 78) u91 91)⟩,⟨(R Z543 u91 91),Z1982,Z3589,(R (R Z4961 u15 15) u91 91)⟩,⟨(R u68 Z1008 68),Z2293,(R (R Z3987 u14 14) u78 78),(R (R (R Z7035 u64 64) u111 111) u128 128)⟩,⟨Z1299,(R u117 Z2738 117),(R Z4358 u91 91),Z1299⟩⟩,⟨⟨(R u65 Z202 65),Z1712,(R u121 Z3037 121),(R (R Z4823 u14 14) u78 78)⟩,⟨Z599,(R (R Z2052 u38 38) u48 48),Z3763,(R Z5048 u15 15)⟩,⟨(R u86 Z1114 86),(R u121 (R u117 Z2538 117) 121),(R (R Z4029 u14 14) u78 78),(R (R Z7566 u64 64) u128 128)⟩,⟨Z1347,(R u117 (R u86 Z2786 86) 117),Z4540,Z1347⟩⟩,⟨⟨Z333,(R u4 Z1825 4),(R Z3104 u128 128),(R (R Z4871 u14 14) u78 78)⟩,⟨(R Z755 u111 111),(R u121 (R u109 Z2126 109) 121),Z3829,(R Z5552 u48 48)⟩,⟨Z1162,Z2639,(R Z4085 u15 15),(R (R (R Z7841 u64 64) u111 111) u128 128)⟩,⟨(R Z1469 u61 61),(R u117 Z2836 117),(R (R (R (R Z4736 u14 14) u15 15) u78 78) u91 91),(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1497 u125 125),(R u117 Z2847 117),(R (R (R (R Z4744 u14 14) u15 15) u48 48) u78 78)⟩,⟨(R u68 Z365 68),(R u68 Z1851 68),(R (R Z3234 u61 61) u64 64),(R (R (R Z4884 u14 14) u48 48) u78 78)⟩,⟨(R u96 Z804 96),(R u46 (R u42 Z2141 42) 46),Z3839,Z5747⟩,⟨Z1178,Z2663,(R Z4194 u91 91),Z1178⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u96 Z1582 96),(R u121 Z2930 121),(R (R (R Z4784 u14 14) u78 78) u91 91)⟩,⟨(R u65 Z430 65),(R u117 (R u109 Z1917 109) 117),Z3418,(R Z4926 u15 15)⟩,⟨(R Z967 u91 91),(R Z2241 u111 111),Z3884,Z6910⟩,⟨Z1235,Z2716,Z4302,Z1235⟩⟩,⟨⟨(R u68 Z164 68),(R u96 Z1646 96),(R u57 Z3003 57),(R (R (R Z4808 u14 14) u78 78) u91 91)⟩,⟨(R u4 Z566 4),Z2007,Z3613,(R Z4975 u15 15)⟩,⟨(R u68 Z1016 68),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R Z3992 u14 14) u78 78) u91 91),(R (R Z7144 u64 64) u128 128)⟩,⟨(R Z1311 u58 58),(R u117 Z2745 117),Z4398,(R Z1311 u58 58)⟩⟩,⟨⟨(R u65 Z218 65),(R Z1762 u106 106),(R (R Z3075 u58 58) u64 64),(R (R (R Z4843 u14 14) u38 38) u78 78)⟩,⟨(R u109 Z644 109),Z2070,Z3782,(R Z5293 u48 48)⟩,⟨(R u86 Z1126 86),(R Z2581 u58 58),(R (R Z4038 u14 14) u78 78),(R (R Z7677 u64 64) u128 128)⟩,⟨Z1398,(R u53 Z2809 53),Z4678,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z1507 62),(R Z2880 u64 64),(R (R (R Z4748 u14 14) u15 15) u78 78)⟩,⟨(R u68 Z373 68),(R u68 Z1859 68),(R (R Z3259 u125 125) u128 128),(R (R Z4889 u14 14) u78 78)⟩,⟨Z864,(R u46 (R u42 Z2154 42) 46),Z3861,Z6162⟩,⟨Z1189,Z2668,Z4238,Z1189⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u96 Z1589 96),(R u121 Z2936 121),(R (R Z4790 u14 14) u78 78)⟩,⟨(R (R Z488 u78 78) u106 106),Z1973,Z3540,(R Z4933 u15 15)⟩,⟨(R u4 Z980 4),Z2274,Z3958,(R (R Z6981 u64 64) u128 128)⟩,⟨(R u121 Z1268 121),(R u53 Z2722 53),(R (R Z4322 u38 38) u91 91),(R u121 Z1268 121)⟩⟩,⟨⟨(R u68 Z168 68),(R (R u96 Z1655 96) u128 128),(R u57 Z3013 57),(R (R (R Z4814 u14 14) u38 38) u78 78)⟩,⟨(R u68 Z581 68),(R Z2025 u111 111),Z3707,(R (R Z4997 u15 15) u38 38)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z2502 u110 110) u111 111),(R (R (R Z4001 u14 14) u38 38) u78 78),(R (R Z7157 u64 64) u128 128)⟩,⟨Z1336,(R u53 Z2754 53),(R Z4497 u38 38),Z1336⟩⟩,⟨⟨(R Z276 u78 78),Z1782,Z3092,(R (R (R Z4848 u14 14) u38 38) u78 78)⟩,⟨Z733,Z2078,Z3789,(R (R Z5445 u38 38) u91 91)⟩,⟨Z1134,Z2607,(R (R Z4048 u14 14) u78 78),(R (R Z7790 u64 64) u128 128)⟩,⟨(R u96 Z1433 96),(R u53 Z2819 53),Z4694,(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u86 Z1531 86),(R Z2907 u128 128),(R (R Z4770 u14 14) u78 78)⟩,⟨(R u1 Z389 1),(R u68 Z1864 68),Z3331,(R (R Z4894 u14 14) u78 78)⟩,⟨Z899,Z2210,Z3874,(R (R Z6626 u64 64) u128 128)⟩,⟨(R u86 Z1212 86),Z2694,Z4258,(R u86 Z1212 86)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R Z1605 u91 91),(R u121 Z2944 121),(R (R Z4796 u14 14) u78 78)⟩,⟨(R Z515 u15 15),Z1977,Z3575,(R (R Z4955 u15 15) u91 91)⟩,⟨(R u68 Z1002 68),(R Z2290 u106 106),(R (R Z3984 u14 14) u78 78),(R (R Z7008 u64 64) u128 128)⟩,⟨(R u121 Z1280 121),(R u53 Z2732 53),(R Z4346 u91 91),(R u121 Z1280 121)⟩⟩,⟨⟨(R u68 Z173 68),(R u65 Z1689 65),(R u121 Z3027 121),(R (R Z4820 u14 14) u78 78)⟩,⟨(R u68 Z589 68),Z2030,Z3718,(R Z5026 u15 15)⟩,⟨(R u117 Z1069 117),(R (R Z2506 u110 110) u128 128),(R (R Z4013 u14 14) u78 78),(R (R Z7247 u64 64) u128 128)⟩,⟨Z1340,(R u117 Z2782 117),(R Z4512 u38 38),Z1340⟩⟩,⟨⟨Z328,Z1814,(R Z3100 u128 128),(R (R Z4858 u14 14) u78 78)⟩,⟨Z745,(R u57 (R u42 Z2086 42) 57),Z3826,(R (R Z5525 u38 38) u48 48)⟩,⟨Z1153,Z2611,(R Z4066 u15 15),(R (R Z7822 u64 64) u128 128)⟩,⟨Z1447,(R u117 Z2833 117),Z4726,Z1447⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1566,(R u57 Z2920 57),(R (R (R Z4777 u14 14) u48 48) u78 78)⟩,⟨(R u65 Z422 65),(R u117 Z1909 117),Z3359,(R (R Z4900 u14 14) u78 78)⟩,⟨Z924,(R Z2237 u111 111),Z3880,(R (R (R Z6705 u64 64) u111 111) u128 128)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2706,Z4289,(R u96 (R u86 Z1222 86) 96)⟩⟩,⟨⟨(R u68 Z160 68),(R u96 Z1638 96),(R u121 Z2981 121),(R (R (R Z4802 u14 14) u78 78) u91 91)⟩,⟨(R Z544 u91 91),Z1984,Z3591,(R (R Z4962 u15 15) u91 91)⟩,⟨(R u68 Z1010 68),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R Z3988 u14 14) u78 78),Z7088⟩,⟨Z1300,(R u117 Z2740 117),(R Z4366 u91 91),Z1300⟩⟩,⟨⟨(R u65 Z206 65),Z1744,(R u121 Z3039 121),(R (R Z4825 u14 14) u78 78)⟩,⟨Z637,Z2058,Z3775,(R Z5051 u15 15)⟩,⟨(R u86 Z1115 86),(R u121 (R u117 Z2544 117) 121),(R (R Z4032 u14 14) u78 78),(R (R Z7604 u64 64) u128 128)⟩,⟨Z1355,(R u117 (R u86 Z2789 86) 117),Z4597,Z1355⟩⟩,⟨⟨(R u4 Z340 4),(R u4 Z1827 4),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z4872 u14 14) u78 78)⟩,⟨(R Z756 u111 111),(R u121 (R u109 Z2128 109) 121),Z3830,Z5555⟩,⟨Z1163,Z2649,(R Z4097 u15 15),(R (R Z7842 u64 64) u128 128)⟩,⟨(R Z1470 u61 61),(R u117 Z2843 117),(R (R (R Z4737 u14 14) u15 15) u78 78),(R Z1470 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13751 ok13751)
