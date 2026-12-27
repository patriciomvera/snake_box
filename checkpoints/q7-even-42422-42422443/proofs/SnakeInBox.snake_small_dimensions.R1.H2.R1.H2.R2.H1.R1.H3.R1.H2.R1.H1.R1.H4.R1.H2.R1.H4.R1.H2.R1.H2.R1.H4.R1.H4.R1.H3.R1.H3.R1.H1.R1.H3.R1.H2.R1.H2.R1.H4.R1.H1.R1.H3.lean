import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s33092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391773) (lf 7969849220534656024624) (lf 155653)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 9372026966613175435342) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976446263456) (lf 6789194529629104635916) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1646745) (lf 3490135) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 810742496564248620) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 1080983765658763354) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 892971) (lf 7231979438893234110478) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 783720902222528556) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 95665833803822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385237) (lf 1022431474689376278) (lf 5973385237) (lf 5973385237)) (node (lf 13577312605488510795824) (lf 8191048005539336503318) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4228046863) (lf 1144016568860000314) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 102262903865402) (lf 8523341871) (lf 8523341871)) (node (lf 794715) (lf 1130525565414785092) (lf 794715) (lf 794715)) (node (lf 2089207) (lf 855775199403425830) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597579) (lf 3326247) (lf 936856487249707076) (lf 1597579)) (node (lf 11745468587) (lf 119855693922394) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 119855089664084) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644037) (lf 7674701295563557027852) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5167521805) (lf 3424613) (lf 5167521805) (lf 5167521805)) (node (lf 3288719401) (lf 963864884029325356) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 126452159676518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859787) (lf 7010456383720266088468) (lf 1859787) (lf 1859787))) (node (node (lf 10256777027746147745798) (lf 1080958477495304236) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454231) (lf 1035923580129165358) (lf 16577454231) (lf 16577454231)) (node (lf 122610110881943) (lf 137999850668070) (lf 122610110881943) (lf 122610110881943)) (node (lf 974965) (lf 7010591492808599076886) (lf 974965) (lf 974965))) (node (node (lf 2617548835) (lf 112159246712908) (lf 2617548835) (lf 2617548835)) (node (lf 21475295280) (lf 8486466156383682871372) (lf 21475295280) (lf 21475295280)) (node (lf 1024077) (lf 6493893502061884063756) (lf 1024077) (lf 1024077)) (node (lf 1711436586065756268) (lf 999900283084193848) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 188423) (lf 3473723) (lf 8560262135479863541828) (lf 188423)) (node (lf 97318390292621) (lf 1080989262411497479) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1144040757645852756) (lf 13893197963) (lf 13893197963)) (node (lf 131407277777095) (lf 846759202847375374) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113811198713999) (lf 3441009) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961228892078224) (lf 1008900882853265452) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461298454544) (lf 1022439170599796748) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315497005) (lf 6789140490831622602772) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877015) (lf 95663149137927) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 98964368687156) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 1022408385884373028) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 747685509408800794) (lf 2023651) (lf 2023651))) (node (node (lf 125906229436579) (lf 1080977169192976462) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1080976068808933452) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523604047) (lf 7969660049559096819724) (lf 8523604047) (lf 8523604047)) (node (lf 17047617760) (lf 972886381901316166) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 598041) (lf 3211591) (lf 598041) (lf 598041)) (node (lf 8707709974640019669132) (lf 131950321827952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 9371954913417183887446) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487591464) (lf 936836692953399310) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11879456911) (lf 3375485) (lf 11879456911) (lf 11879456911)) (node (lf 64324987297813) (lf 918829987132964910) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906933904) (lf 1022407285298987028) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523735087) (lf 855787293226024980) (lf 8523735087) (lf 8523735087))) (node (node (lf 119857170497674) (lf 981883680853491719) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224227824150620029082) (lf 1026922976333430842) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311374549144) (lf 1022431476434206768) (lf 119311374549144) (lf 119311374549144)) (node (lf 8389566549) (lf 7010591495007622332442) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745419427) (lf 126452897726548) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 963883578008715342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 8191048000041778364428) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 999902482510102566) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 8191327243009885143088) (lf 548871)) (node (lf 11879653541) (lf 117656804884566) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 981902372551442516) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 7674638245168773726220) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 7600977387255553949740) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945543) (lf 1144034160576266330) (lf 122609573945543) (lf 122609573945543)) (node (lf 811051) (lf 8191210130727875624974) (lf 811051) (lf 811051))) (node (node (lf 7748434236364146507923) (lf 918828890909671468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 8855419035764380090414) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 1130525562327777302) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 855771900197453846) (lf 16175194289) (lf 16175194289))) (node (node (lf 1288063580033433614) (lf 112159112200268) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8523341883) (lf 8855365009061525962828) (lf 8523341883) (lf 8523341883)) (node (lf 8389353549) (lf 1044959921408114758) (lf 8389353549) (lf 8389353549)) (node (lf 66527500640313) (lf 103365905481776) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 972891881338503248) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1144034161046044762) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 1080987063388209236) (lf 1663051) (lf 1663051)) (node (lf 134705543946405) (lf 8191291194421656813580) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 112711552868493) (lf 3408231) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 1035922479140995116) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1022395190134030348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1663147) (lf 738678309751390228) (lf 1663147) (lf 1663147))) (node (node (lf 14429642899) (lf 94566926483500) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270038) (lf 837768495059386420) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122609976631447) (lf 16845865120) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 972880883672088598) (lf 974947) (lf 974947))) (node (node (lf 12013887651) (lf 112159246745676) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 981896877006602316) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701911) (lf 7305550241306580729868) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902398014) (lf 114361827065936) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1237127) (lf 3375425) (lf 8560262136579375169606) (lf 1237127)) (node (lf 103915728511141) (lf 125353252061284) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 8322482260) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 720660612304289806) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842263877932630150) (lf 3391859) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 8855473077860397006892) (lf 3959840787) (lf 3959840787)) (node (lf 114912858316945) (lf 87970460491790) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906676941) (lf 8191102047635353419796) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416458905) (lf 1035923580733145134) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957909034) (lf 1035926878664048692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769429) (lf 1130522264732368932) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056403) (lf 855771900465889306) (lf 2056403) (lf 2056403))) (node (node (lf 6641602578041397330052) (lf 113258758373454) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 1144026463994871884) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025162959) (lf 7010438364923710062604) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293443) (lf 1044949473497514064) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187975) (lf 3408207) (lf 1187975) (lf 1187975)) (node (lf 26941189349391) (lf 9060712568) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 1035945570361720918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404873) (lf 6493992582353198022670) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995733) (lf 7896134300734210031662) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 1022425976996937748) (lf 6107603027) (lf 6107603027)) (node (lf 16175194319) (lf 999902481302142996) (lf 16175194319) (lf 16175194319))) (node (node (lf 981886983751221386) (lf 98965107212340) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399665325) (lf 102262903570490) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245066955) (lf 1022439173015715888) (lf 122610245066955) (lf 122610245066955)) (node (lf 7852433461) (lf 7305766421785276301338) (lf 7852433461) (lf 7852433461))) (node (node (lf 8486285992611741450374) (lf 9060679764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393167559) (lf 8412697195586731589710) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510288977) (lf 828750301762093068) (lf 6510288977) (lf 6510288977)) (node (lf 3211535) (lf 846777896827027504) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1044938479991849016) (lf 1138821)) (node (lf 15637815465) (lf 1008926172358901850) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1080981565829988436) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 7010591487311040937996) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624254603) (lf 3473755) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 8486421102795223040044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945487) (lf 123153624793184) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941731) (lf 8191327224318187470862) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 94566926155820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454265) (lf 1008901982364893230) (lf 16577454265) (lf 16577454265)) (node (lf 52232641372183) (lf 1022413882771505178) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175177937) (lf 972865490509299734) (lf 16175177937) (lf 16175177937))) (node (node (lf 10551960982613441822734) (lf 981896877879017548) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 140200551866543) (lf 981896874993287244) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389402709) (lf 1130525566220091472) (lf 8389402709) (lf 8389402709)) (node (lf 13872496542763149099064) (lf 972874287273410608) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 303109) (lf 3391797) (lf 8191246185913173721150) (lf 303109)) (node (lf 12550758539) (lf 123154228772960) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1035953265466703956) (lf 6107553867) (lf 6107553867)) (node (lf 9003056068993060733092) (lf 6493920524759159963662) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918828891447050372) (lf 3309929) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849681) (lf 1144008871808499756) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434573) (lf 124805308317708) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 103364831641620) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410071) (lf 810743593928343557) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 8043708256622689763380) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 124807858618438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 7969849206241004863510) (lf 679987) (lf 679987))) (node (node (lf 55528894341157) (lf 113258758045774) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1008918475039309900) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 5682263784414951669772) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783935) (lf 882809991307231294) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 204807) (lf 3522881) (lf 204807) (lf 204807)) (node (lf 103915460010125) (lf 1080990363332509798) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315529805) (lf 8412697199984778100822) (lf 7315529805) (lf 7315529805)) (node (lf 9076870067985174806694) (lf 738678309348737038) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140973581) (lf 3375481) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 1144008871808827436) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 1130507969604599822) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 7969786154746709934100) (lf 7584211047) (lf 7584211047))) (node (node (lf 221203) (lf 95666572296238) (lf 221203) (lf 221203)) (node (lf 94905178124557991190806554) (lf 918836584202731578) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048106303450790821912) (lf 1022435873809694758) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1728691) (lf 972865490777735194) (lf 1728691) (lf 1728691))) (node (node (lf 10846892702916925472774) (lf 117656804573268) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8412634141899923931268) (lf 1026933971449708622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699612375) (lf 720660612170072076) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3211601) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 139646433460231) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 1144031961553010774) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461640) (lf 7674593210272011567118) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 927837189072076846) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134467) (lf 1130488178931875862) (lf 14430134467) (lf 14430134467)) (node (lf 16040911023) (lf 8560172037099036901396) (lf 16040911023) (lf 16040911023))) (node (node (lf 172045) (lf 963872580610506759) (lf 172045) (lf 172045)) (node (lf 12685099180) (lf 963872583160873018) (lf 12685099180) (lf 12685099180)) (node (lf 1126021967331868874) (lf 124807858847814) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523817079) (lf 8560262112390119358490) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825541159) (lf 9060712532) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 9371927887421373104206) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179297) (lf 891800696545394700) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 855787295105073200) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 8191246182614638837816) (lf 1138823)) (node (lf 3959791659) (lf 1080983766396960858) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 1026940568519524436) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 882808890453426188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9371864818334892130348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439694991) (lf 1080989263216902244) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958115) (lf 8191029990041315360788) (lf 1958115) (lf 1958115))) (node (node (lf 98966248267908) (lf 1026915281966759980) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819259543) (lf 1026916380605972526) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038389123694614) (lf 1022431474957811738) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175145137) (lf 8191093041535610290198) (lf 16175145137) (lf 16175145137))) (node (node (lf 15033704592) (lf 1035940073541779532) (lf 15033704592) (lf 15033704592)) (node (lf 175926021652528) (lf 1080976068271833164) (lf 175926021652528) (lf 175926021652528)) (node (lf 1024097) (lf 1130531064315183192) (lf 1024097) (lf 1024097)) (node (lf 1007675) (lf 855785095008075832) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3309881) (lf 8560289153779092930622) (lf 1351813)) (node (lf 11068532859376786292772) (lf 1144037459715145824) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698520779) (lf 1144039658134208596) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798918) (lf 8191020979543525720078) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5301739535) (lf 3539307) (lf 5301739535) (lf 5301739535)) (node (lf 1080961229026328744) (lf 9371909854331165917228) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901350691461298487368) (lf 1022424876948422668) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7315693645) (lf 972865490375082004) (lf 7315693645) (lf 7315693645))) (node (node (lf 5973155865) (lf 918829990421299246) (lf 5973155865) (lf 5973155865)) (node (lf 8120639529) (lf 981883680853753908) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 124809066578008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 8191246163922941165590) (lf 2007267) (lf 2007267))) (node (node (lf 88255274414894044227608580) (lf 981897977524863054) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530236715075) (lf 1026932873548824652) (lf 55530236715075) (lf 55530236715075)) (node (lf 8523604059) (lf 846758103201513484) (lf 8523604059) (lf 8523604059)) (node (lf 9408965512754617893054) (lf 999903581619077182) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204817) (lf 3227973) (lf 204817) (lf 204817)) (node (lf 6936768500368374268044) (lf 126452159528965) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731273498665) (lf 103364831592462) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 837765193840148526) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353737) (lf 1130525561790906382) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 7231952420594004721684) (lf 8523735143) (lf 8523735143))) (node (node (lf 6107389979) (lf 1144009971319816197) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 8855364999165921312826) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 138001327194160) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131109) (lf 8191102050933888303130) (lf 8121131109) (lf 8121131109))) (node (node (lf 10847144907794593103878) (lf 125353251864660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 8043744299713359953998) (lf 1630279) (lf 1630279)) (node (lf 1144037465621479638) (lf 7231817308207136849932) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 6789194543922755797030) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3342673) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 8043564137036567134252) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 1026940570130219098) (lf 52232104501263) (lf 52232104501263)) (node (lf 1080992019110232232) (lf 8191147080333092323342) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1026916379263664174) (lf 103915996881045) (lf 103915996881045)) (node (lf 981902380672499858) (lf 138001326981142) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 8560262109091584475156) (lf 1974385) (lf 1974385))) (node (node (lf 6375563287) (lf 1080966174076698682) (lf 6375563287) (lf 6375563287)) (node (lf 4228341807) (lf 1008908579434659898) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 1130525565012131902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800663) (lf 103365100175396) (lf 8523800663) (lf 8523800663))) (node (node (lf 7046766629) (lf 981902375571374166) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1026933973060452430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 846766899294666764) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 972880885416919088) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 8191210149419573297200) (lf 548869)) (node (lf 11879653543) (lf 117656670634070) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 113258020143182) (lf 5436416071) (lf 5436416071)) (node (lf 827491) (lf 846773496364531724) (lf 827491) (lf 827491))) (node (node (lf 1646761) (lf 3178841) (lf 1646761) (lf 1646761)) (node (lf 105015105904807) (lf 7527109346167288709164) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 9372026973210245202010) (lf 114912858300615) (lf 114912858300615)) (node (lf 909411) (lf 7305766415188206534670) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 810742499852582956) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1144009971320127534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1130517865746268182) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194345) (lf 792721505414152214) (lf 16175194345) (lf 16175194345))) (node (node (lf 6375530511) (lf 1144016568389681159) (lf 6375530511) (lf 6375530511)) (node (lf 1040447) (lf 1144016568390221882) (lf 1040447) (lf 1040447)) (node (lf 6107603021) (lf 1022431477910601798) (lf 6107603021) (lf 6107603021)) (node (lf 16577781975) (lf 936839992696242214) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3457325) (lf 972885284268736580) (lf 1335443)) (node (lf 11611234467) (lf 119855089664007) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1144034160575987796) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644005) (lf 7969849200743446724620) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5167751181) (lf 3457381) (lf 5167751181) (lf 5167751181)) (node (lf 3288719377) (lf 981879282807242796) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 1144040757646032998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859755) (lf 7674539170375017906196) (lf 1859755) (lf 1859755))) (node (node (lf 10268893331) (lf 1080958476085460999) (lf 10268893331) (lf 10268893331)) (node (lf 16577257623) (lf 1080959576402952238) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415303) (lf 124806382223408) (lf 135804250415303) (lf 135804250415303)) (node (lf 958563) (lf 8191183113528157863958) (lf 958563) (lf 958563))) (node (node (lf 11208532131) (lf 112158508154885) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 963882478765523020) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 6789041407241773760524) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1044936279357980728) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3506491) (lf 7969930297422576746566) (lf 319495)) (node (lf 103915460059301) (lf 1080989263955099748) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 131949449314388) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288199) (lf 7010438366023221690382) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 113811198697611) (lf 3457393) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 8855464070661142249516) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 1044959917515800588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177957) (lf 846766899831537684) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805780629) (lf 981880382318559239) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 8486466143189543338036) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769431) (lf 1022424878559035428) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023635) (lf 792721505682587674) (lf 2023635) (lf 2023635))) (node (node (lf 99517413531813) (lf 113258624122958) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1080976069077368908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025195735) (lf 8191020978444014092300) (lf 123710025195735) (lf 123710025195735)) (node (lf 17047617760) (lf 999907979665588294) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 598057) (lf 3260743) (lf 598057) (lf 598057)) (node (lf 8707709976289488437388) (lf 8322482181) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 8486529212276024311894) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205353373736) (lf 972865489972428814) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14026940559) (lf 3391869) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530132) (lf 8855355985369596788782) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8855446076609772716176) (lf 1022413882368851988) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449731119) (lf 882808890990297108) (lf 7449731119) (lf 7449731119))) (node (node (lf 119859250946194) (lf 1026919677798285317) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150619963546) (lf 1035930175722389562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123159866572952) (lf 936845487771353136) (lf 123159866572952) (lf 123159866572952)) (node (lf 8389566517) (lf 8191183115727181119514) (lf 8389566517) (lf 8389566517))) (node (node (lf 127005338427555) (lf 131950321729620) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 963883578277150798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338137) (lf 738678309214519308) (lf 6510338137) (lf 6510338137)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 8560289146082511536176) (lf 286739)) (node (lf 12416524453) (lf 1144031962022789206) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1008923970718318676) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 7969786150348663422988) (lf 1859779) (lf 1859779))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 918828887621337132) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 1026943868665102432) (lf 131405666967751) (lf 131405666967751)) (node (lf 614443) (lf 7305793436785970806798) (lf 614443) (lf 614443))) (node (node (lf 1220629) (lf 918828887084204039) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 981880384332185646) (lf 12416606359) (lf 12416606359)) (node (lf 52232775721031) (lf 1044959918186889238) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177961) (lf 882793497961725974) (lf 16175177961) (lf 16175177961))) (node (node (lf 1288081174635429910) (lf 112159246417996) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 8523341871) (lf 927853681746493516) (lf 8523341871) (lf 8523341871)) (node (lf 745549) (lf 1022435876628267088) (lf 745549) (lf 745549)) (node (lf 13872496543863466164312) (lf 855780696961564720) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1089541) (lf 3522863) (lf 999917877149286488) (lf 1089541)) (node (lf 12550791339) (lf 1144034160575987719) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 123153356161108) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229124) (lf 8560262104693537964044) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 774698310208405636) (lf 3424615) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703057) (lf 1080958476085788716) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 1022398488668962828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023323630321834) (lf 747685509006147604) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963853893275631750) (lf 94567060701228) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107986675349635222) (lf 918833285667848244) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653068487) (lf 124807321747518) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 999902481436360726) (lf 974931) (lf 974931))) (node (node (lf 8338730055520019054755) (lf 1144026464464650316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 981896877275037772) (lf 14161584323) (lf 14161584323)) (node (lf 6510338135) (lf 7674485122781442850828) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544365527102) (lf 118759873577048) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1368199) (lf 3408193) (lf 8191327260602071187536) (lf 1368199)) (node (lf 97318390243469) (lf 125352647884807) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 139646433427540) (lf 5436448843) (lf 5436448843)) (node (lf 9076870068535266394310) (lf 846761401870663694) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927837190414786694) (lf 3424627) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1482931) (lf 1035922480617537580) (lf 1482931) (lf 1482931)) (node (lf 123709085573321) (lf 124805308334094) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676909) (lf 846773496901402644) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563942553) (lf 1080959577006932014) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909018) (lf 1080962874937835572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865737) (lf 1044959919126413348) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056371) (lf 882793498230161434) (lf 2056371) (lf 2056371))) (node (node (lf 8412490009117514285188) (lf 1144027563976278094) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 963883575726997582) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202833862871) (lf 7231799293808627335180) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 999917875270238296) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3440975) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 139646903238776) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 1080981566635507798) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506789404841) (lf 7674584203072756809742) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8043708253324154880046) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 936830092997951508) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 7674701299961603538964) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111373) (lf 1144013270325116980) (lf 1812111373) (lf 1812111373)) (node (lf 103916332548268) (lf 1144016568389894202) (lf 103916332548268) (lf 103916332548268)) (node (lf 122610245066907) (lf 1044959919931719728) (lf 122610245066907) (lf 122610245066907)) (node (lf 16443547829) (lf 8191210137324945391642) (lf 16443547829) (lf 16443547829))) (node (node (lf 1384489) (lf 8322187269) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 8486484171881704013902) (lf 127007486189767) (lf 127007486189767)) (node (lf 1585320401457315920) (lf 103364831576076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 7231952435987167510576) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 8191210153817619808312) (lf 1204357)) (node (lf 15637881001) (lf 1026940570868416602) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 117655797940308) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 7231952416195958210572) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403045515) (lf 3490139) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 8855355984270085161004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 1144037459111116896) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056429) (lf 720658413683654676) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 963864887183458348) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416508055) (lf 9371954891426951331886) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151174) (lf 138001327013914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177905) (lf 999887088273571862) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805772432) (lf 1026932871938015239) (lf 10805772432) (lf 10805772432)) (node (lf 17114325167) (lf 1008918473160163404) (lf 17114325167) (lf 17114325167)) (node (lf 794709) (lf 1044959922079203408) (lf 794709) (lf 794709)) (node (lf 1024123) (lf 999895885037682736) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3424565) (lf 8191291221909447508030) (lf 565253)) (node (lf 6862972516324592599178) (lf 123154228805728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521035) (lf 1080989262411497556) (lf 6107521035) (lf 6107521035)) (node (lf 9003074083391570215076) (lf 6789068429939049660430) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3359083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833321) (lf 8043744281021662281772) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523155985) (lf 137999447851020) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194637) (lf 855771900063236116) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893719) (lf 810743599364210734) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 927840487606960180) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 138001998151750) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 8191210135125922136086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88253503491431971867082756) (lf 963883578881130574) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 8486529206778466173004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087639) (lf 720657313635139596) (lf 6376087639) (lf 6376087639)) (node (lf 17114718431) (lf 891817190561988670) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 335879) (lf 3547567) (lf 335879) (lf 335879)) (node (lf 130304812884133) (lf 1080990363466727526) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448781) (lf 8486484176279750525014) (lf 5436448781) (lf 5436448781)) (node (lf 1908841) (lf 747685508603494414) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3408249) (lf 3288473615) (lf 3288473615)) (node (lf 1532083) (lf 810743596075876398) (lf 1532083) (lf 1532083)) (node (lf 132506252353741) (lf 936826794463068174) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 8191147083631627206676) (lf 8523751535) (lf 8523751535))) (node (node (lf 483355) (lf 95665833492485) (lf 483355) (lf 483355)) (node (lf 105016045559979) (lf 918836586887086138) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048137830297584074776) (lf 1130522264866586662) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9224480056518695862450) (lf 999887088542007322) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88859811084653856798556166) (lf 119855827861588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1080977167783460942) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140202699612367) (lf 6493947545257412608012) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 846773497975144484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3244369) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 139647037456508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784583) (lf 1008926171352268890) (lf 52232238784583) (lf 52232238784583)) (node (lf 1080992019110461608) (lf 846773496498749454) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 963865983540953134) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 124805308399638) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 8191246162823429537812) (lf 17114718415) (lf 17114718415))) (node (node (lf 156132396138508) (lf 981886982274367546) (lf 156132396138508) (lf 156132396138508)) (node (lf 103916332548268) (lf 981886981670387770) (lf 103916332548268) (lf 103916332548268)) (node (lf 1126021967331868826) (lf 138003608993886) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8121147495) (lf 8560289133987883630618) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046766631) (lf 139646903238740) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 8855446074954330406990) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101321425) (lf 936836692819181580) (lf 15101321425) (lf 15101321425)) (node (lf 3326229) (lf 882808892869345328) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 8191327247407931654200) (lf 1204359)) (node (lf 3959808043) (lf 119855693889626) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 1035947767908483156) (lf 15638012103) (lf 15638012103)) (node (lf 134706081112293) (lf 936852085981970444) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 927836086876094508) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 125352648048740) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056431) (lf 720660612706942996) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 1026915279751708679) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 1026916380874407982) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748167) (lf 1130525562596212762) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 8191102048734865047574) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123156108083344) (lf 1080976069681348684) (lf 123156108083344) (lf 123156108083344)) (node (lf 21475344440) (lf 112158239785036) (lf 21475344440) (lf 21475344440)) (node (lf 8389304397) (lf 5460875833932270125068) (lf 8389304397) (lf 8389304397)) (node (lf 2089211) (lf 882806692772347960) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1613957) (lf 3359035) (lf 7674737355146901635140) (lf 1613957)) (node (lf 11068532859376786292748) (lf 1035953267547095140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13758980235) (lf 1080990361923141716) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 5682272792713718054926) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5301723147) (lf 3285391) (lf 5301723147) (lf 5301723147)) (node (lf 8855234388183685070992) (lf 8855419034664868462636) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553310987325458780586000) (lf 1022425976460066828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693613) (lf 999887088139354132) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893333) (lf 918829990555516974) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 1008905279020630068) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 124809469231198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 8191291199919214952470) (lf 2007251) (lf 2007251))) (node (node (lf 95119098552483) (lf 1008919575154917454) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530505150531) (lf 8855473095452583051340) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364418639) (lf 7010429357724455305228) (lf 69825364418639) (lf 69825364418639)) (node (lf 17114734817) (lf 1044939577892864062) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 335889) (lf 3260741) (lf 335889) (lf 335889)) (node (lf 8707709976289488486564) (lf 126452763689062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 8855446079352376918102) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 855771899660582926) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3539321) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 8264979110216524578862) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 1044959917650018318) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 7674674278363839266836) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868947) (lf 1144009971790233646) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 927843786141843514) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866687688) (lf 1022424879364341808) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121131093) (lf 846773497304055834) (lf 8121131093) (lf 8121131093))) (node (node (lf 11342766243) (lf 125353386082388) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 8412679181188222074958) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144037465621479630) (lf 7305604284502109274124) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293449) (lf 846773498109362214) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384593) (lf 3391829) (lf 1384593) (lf 1384593)) (node (lf 105015240155303) (lf 783720901484331052) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 9371972930014716657754) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992018976014504) (lf 8560081961807954444302) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013707411) (lf 126452763508743) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1035923578652622894) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369429) (lf 1130507970141470742) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129454063665) (lf 720660612841160726) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228079631) (lf 102263507845178) (lf 4228079631) (lf 4228079631)) (node (lf 516155) (lf 1026922977944174650) (lf 516155) (lf 516155)) (node (lf 6510305365) (lf 1022435875822960708) (lf 6510305365) (lf 6510305365)) (node (lf 7986798679) (lf 855774099891798052) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825606697) (lf 1008923973335646294) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1035941172046774350) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709622460577) (lf 7674584201973245181964) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 999902483181191216) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 7674728336952530599984) (lf 90119)) (node (lf 12416524455) (lf 117656066375685) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1144027563506466894) (lf 5973286983) (lf 5973286983)) (node (lf 843875) (lf 7010555458514021908492) (lf 843875) (lf 843875))) (node (node (lf 7379454317793767374980) (lf 3211609) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 837764094328520748) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945547) (lf 119855089909850) (lf 122609573945547) (lf 122609573945547)) (node (lf 909387) (lf 7674701296663068655630) (lf 909387) (lf 909387))) (node (node (lf 12013756563) (lf 837764097616855084) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8265105211006091182126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704818709) (lf 1022435872735952918) (lf 5704818709) (lf 5704818709)) (node (lf 132507192074449) (lf 828750302433181718) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6375858199) (lf 927853682350473292) (lf 6375858199) (lf 6375858199)) (node (lf 4228341807) (lf 927853679062138956) (lf 4228341807) (lf 4228341807)) (node (lf 8389353557) (lf 1022435875957178438) (lf 8389353557) (lf 8389353557)) (node (lf 2023655) (lf 999890387479543846) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3522861) (lf 972886383780364358) (lf 1597587)) (node (lf 12550774955) (lf 119855828140122) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 1026943867054456916) (lf 15638077641) (lf 15638077641)) (node (lf 128108474179749) (lf 8191210129628363997196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 1008900880974118956) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 131949717815408) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056395) (lf 7969687075554907602964) (lf 2056395) (lf 2056395))) (node (node (lf 118207768879251) (lf 1080958477629521964) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096216887446) (lf 95665834098734) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441649815) (lf 124806919094328) (lf 119311441649815) (lf 119311441649815)) (node (lf 958547) (lf 855787293360242710) (lf 958547) (lf 958547))) (node (node (lf 11476967587) (lf 112159112527948) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8265123241897275113548) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 846754804666581004) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529118) (lf 104466222415934) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 581639) (lf 3522875) (lf 8560226107782356140102) (lf 581639)) (node (lf 95119232770189) (lf 125353386246244) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 131949717749844) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288167) (lf 7305586271203111387150) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 783705509597364358) (lf 3482023) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 1026915281362780204) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 1022399588314824718) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177933) (lf 7231862348601457147924) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393365) (lf 1008901982968873006) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 981883683135504436) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 936838889090973732) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023603) (lf 828750302701617178) (lf 2023603) (lf 2023603))) (node (node (lf 125906229469349) (lf 113258019799045) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9372026965513663807564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195727) (lf 720658413146783756) (lf 123710025195727) (lf 123710025195727)) (node (lf 1966304) (lf 972891879459455056) (lf 1966304) (lf 1966304)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 8926494840) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 1026938370838528086) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789404901) (lf 999887087736700942) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 918829989817319470) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728595) (lf 138001326964756) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 936852086518841364) (lf 16175194343) (lf 16175194343))) (node (node (lf 119859250946186) (lf 1035926879268028468) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224218816401005428890) (lf 1080966172667183162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087579) (lf 1022435874480783408) (lf 6376087579) (lf 6376087579)) (node (lf 7852564565) (lf 999902481704796186) (lf 7852564565) (lf 7852564565))) (node (node (lf 15503515811) (lf 8053751813) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 9371909873022863589454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338129) (lf 747685508469276684) (lf 6510338129) (lf 6510338129)) (node (lf 3293453) (lf 8191246172719034187814) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 855787295641944120) (lf 548883)) (node (lf 15637749925) (lf 1144031962157006934) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1026938369496236116) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 8191147079233580695564) (lf 1859747) (lf 1859747))) (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 8043699245025388494892) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 1035951067651424352) (lf 114912858267791) (lf 114912858267791)) (node (lf 109412288176133264657432618) (lf 7674728318260832927758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5704687637) (lf 918828891043889196) (lf 5704687637) (lf 5704687637)) (node (lf 12819308711) (lf 981880384600621102) (lf 12819308711) (lf 12819308711)) (node (lf 52232775720983) (lf 124805308432410) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856721) (lf 891800697216483350) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288081174635429902) (lf 963882479369502796) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 12819325103) (lf 9371873843126332932172) (lf 12819325103) (lf 12819325103)) (node (lf 1024091) (lf 1130522267685158992) (lf 1024091) (lf 1024091)) (node (lf 13872496543863466164280) (lf 882802294725836848) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 106501) (lf 3211569) (lf 8191237178713918963774) (lf 106501)) (node (lf 11745452171) (lf 1144034161180262490) (lf 11745452171) (lf 11745452171)) (node (lf 5167996995) (lf 123153624596564) (lf 5167996995) (lf 5167996995)) (node (lf 9003074085041039229092) (lf 5682263785514463297550) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918813498284261508) (lf 3457383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 94566053740588) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 1022399588180606988) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 792721505279934484) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 1144008872278605868) (lf 1253401) (lf 1253401)) (node (lf 1107989974287171734) (lf 918833288352202804) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976533143) (lf 138001461280830) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 7231979443291280621590) (lf 974899) (lf 974899))) (node (node (lf 1351717) (lf 1144026464598868044) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 9371927886321861476428) (lf 13624729795) (lf 13624729795)) (node (lf 6510338127) (lf 8190993956846249820172) (lf 6510338127) (lf 6510338127)) (node (lf 115457101795695841518534718) (lf 122058408460382) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1630343) (lf 3440961) (lf 8560262142076933308496) (lf 1630343)) (node (lf 103915728511117) (lf 125353386279012) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 139646433460308) (lf 5436448837) (lf 5436448837)) (node (lf 9076870068535266394278) (lf 7010456380421731205134) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837190347636870) (lf 3539315) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550840499) (lf 1080958476891324460) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353743) (lf 137999447867406) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906480301) (lf 7010555462912068419604) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139161) (lf 1080959577141149742) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957843482) (lf 98964368982068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426865689) (lf 1022413883576811558) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 891800697484918810) (lf 1859795) (lf 1859795))) (node (node (lf 8412526037914533249156) (lf 1144027564110495822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 981897974504915022) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862863) (lf 7969669056758351577100) (lf 140202833862863) (lf 140202833862863)) (node (lf 3514795) (lf 1044953871544025176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 3457359) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 139646433460229) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 9372026971011221946454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789388489) (lf 846767998940528654) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 8265069182209072152622) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586627) (lf 1022431474555158548) (lf 6107586627) (lf 6107586627)) (node (lf 17114718439) (lf 7969849205141493235732) (lf 17114718439) (lf 17114718439))) (node (node (lf 221205) (lf 1144013269854748679) (lf 221205) (lf 221205)) (node (lf 103916332548268) (lf 8043744288718243676218) (lf 103916332548268) (lf 103916332548268)) (node (lf 122610245001371) (lf 936849884207251512) (lf 122610245001371) (lf 122610245001371)) (node (lf 16443539636) (lf 8191291202118238208026) (lf 16443539636) (lf 16443539636))) (node (node (lf 2751782949) (lf 8926494804) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 981897976518230094) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179345) (lf 855771899526365196) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 7674674293757002055728) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7674728341350577111096) (lf 1335429)) (node (lf 1400875) (lf 1035947769988956250) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 117656066375764) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 7674674273965792755724) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 918828890037256236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 1144037459111149664) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941707) (lf 846759203250028564) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 981879285692973100) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405095) (lf 8486529190285791756334) (lf 16577405095) (lf 16577405095)) (node (lf 103367511432038939215151126) (lf 1130507970409906202) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057660081) (lf 1044923084547358742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 123156108083344) (lf 1026932874287022156) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044462) (lf 1026932871938080844) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389402701) (lf 1022439175700070488) (lf 8389402701) (lf 8389402701)) (node (lf 1040507) (lf 1044931881311469616) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3522869) (lf 8191327250706466537534) (lf 1155205)) (node (lf 1417261) (lf 123154363023456) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 125352379449428) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 846758103335731214) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3391851) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 963864886311043116) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192783) (lf 1022413881831981068) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194605) (lf 891800697082265620) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410069) (lf 810743599498428462) (lf 3825410069) (lf 3825410069)) (node (lf 8120639541) (lf 9371873829932193398836) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 124808529707088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 7674728322658879438870) (lf 2023669) (lf 2023669))) (node (node (lf 88255274378863047984037892) (lf 963883579015348302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 8855464088253328293964) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 6493920523659648335884) (lf 69825364451407) (lf 69825364451407)) (node (lf 17114718399) (lf 936853186835775550) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598023) (lf 3178821) (lf 598023) (lf 598023)) (node (lf 130303739076749) (lf 126452763656294) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 8855419057754612645974) (lf 5167947789) (lf 5167947789)) (node (lf 62129454243941) (lf 792721504877281294) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3424633) (lf 5435957263) (lf 5435957263)) (node (lf 1466531) (lf 8043591159733843034158) (lf 1466531) (lf 1466531)) (node (lf 123709085556881) (lf 1022431474152505358) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 846777894947979284) (lf 7584211023) (lf 7584211023))) (node (node (lf 745499) (lf 95666438111278) (lf 745499) (lf 745499)) (node (lf 105016045559963) (lf 927843783457488954) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297449857048) (lf 1044959919260631078) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007157) (lf 1044923084815794202) (lf 2007157) (lf 2007157))) (node (node (lf 10847144904496058220550) (lf 123154228576340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878448541828) (lf 113258019848270) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202699579599) (lf 6789095450437302304780) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211529) (lf 7674638258362913259556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3260753) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 7527055302971760164908) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523106831) (lf 1008926171620704346) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855486620552901755048) (lf 7010555459613533536270) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 981880382318870574) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569923) (lf 137999447932950) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 8560181044298291658772) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127759) (lf 981886979388424199) (lf 1812127759) (lf 1812127759)) (node (lf 12685050028) (lf 9371927876426256826426) (lf 12685050028) (lf 12685050028)) (node (lf 1126021967331803290) (lf 127558584074344) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8121147479) (lf 792723705108496420) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288670245) (lf 139647037456468) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1008919574282502222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025113761) (lf 972865489838211084) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 891816092124102704) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 972881985733853246) (lf 1204363)) (node (lf 3959775267) (lf 119855828107354) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 1080983764853276756) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132933) (lf 972880883000999948) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 7896134299634698403884) (lf 3288719405) (lf 3288719405)) (node (lf 131405532684431) (lf 1144039658134405220) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958091) (lf 6789095454835348815892) (lf 1958091) (lf 1958091))) (node (node (lf 5838675991) (lf 1035922481221517356) (lf 5838675991) (lf 5838675991)) (node (lf 12819161239) (lf 8855473078959908634670) (lf 12819161239) (lf 12819161239)) (node (lf 119311441748119) (lf 124805576917028) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 846773497035620374) (lf 16174948529) (lf 16174948529))) (node (node (lf 123156108083344) (lf 1080976068271767559) (lf 123156108083344) (lf 123156108083344)) (node (lf 21475344432) (lf 112158508220492) (lf 21475344432) (lf 21475344432)) (node (lf 696397) (lf 5682236762817187397644) (lf 696397) (lf 696397)) (node (lf 2056411) (lf 936849888300892216) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1105927) (lf 3391803) (lf 8191246189211708604484) (lf 1105927)) (node (lf 11068532857727317475340) (lf 1035953267681312868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 126451891093588) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563297027211302) (lf 720658413281001486) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5301985295) (lf 3375473) (lf 5301985295) (lf 5301985295)) (node (lf 1080961229026328720) (lf 981879285088993324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901283135817486237712) (lf 1022431474018287628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389501005) (lf 1044923084413141012) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780631) (lf 927837189676056622) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 1080962874132299828) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 138003608764510) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 8560289131788860375062) (lf 2007219) (lf 2007219))) (node (node (lf 99517413499043) (lf 1026933973664432206) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 1035940072535146572) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376054863) (lf 7231790286609372577804) (lf 6376054863) (lf 6376054863)) (node (lf 2081008) (lf 972885282389688388) (lf 2081008) (lf 2081008)))) (node (node (node (lf 598033) (lf 3342661) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 126452897906790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 1008923972329013334) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755017) (lf 882793497424855054) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 837765196524503086) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1022399588717477908) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927727) (lf 7969822183543728963604) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868939) (lf 1144009971924451374) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 981886979388637242) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905540248) (lf 1022425978875985968) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131061) (lf 7010555466210603302938) (lf 8121131061) (lf 8121131061))) (node (node (lf 11745435815) (lf 126450682986501) (lf 11745435815) (lf 11745435815)) (node (lf 56630151012419) (lf 8486466157483194499150) (lf 56630151012419) (lf 56630151012419)) (node (lf 1144037465621446862) (lf 7674539165976971395084) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646737) (lf 3424599) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 9371729710346070769708) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 1035947769116541018) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 909421) (lf 7010591488410552565774) (lf 909421) (lf 909421))) (node (node (lf 14161191059) (lf 139646903238663) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1080959575597416494) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 1130511268676403222) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992464) (lf 846761402407534614) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6375563279) (lf 102263507877946) (lf 6375563279) (lf 6375563279)) (node (lf 8523341883) (lf 1035930177198932026) (lf 8523341883) (lf 8523341883)) (node (lf 6510305357) (lf 1130522266879852612) (lf 6510305357) (lf 6510305357)) (node (lf 17114783975) (lf 999889287967916068) (lf 17114783975) (lf 17114783975))) (node (node (lf 7046832169) (lf 1026938371845161046) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 1035941172315209806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101272225) (lf 7674593209172499939340) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 1044938479454978096) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286727) (lf 3408159) (lf 8191246178216592326704) (lf 286727)) (node (lf 15637749927) (lf 117656670666838) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1144027563506499662) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 7231916387398939181068) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3277145) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 837764097012875308) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 1144034160576233562) (lf 114912858300559) (lf 114912858300559)) (node (lf 909355) (lf 7969849201842958352398) (lf 909355) (lf 909355))) (node (node (lf 14161240211) (lf 918828887084204037) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 963865986091106350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 1022439171270885398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194321) (lf 103364831658006) (lf 16175194321) (lf 16175194321))) (node (node (lf 6375858191) (lf 927853682484691020) (lf 6375858191) (lf 6375858191)) (node (lf 69823216705583) (lf 8043708269816829296716) (lf 69823216705583) (lf 69823216705583)) (node (lf 745557) (lf 1022439174492110918) (lf 745557) (lf 745557)) (node (lf 2023639) (lf 828759099197292592) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 3408175) (lf 999907981544636486) (lf 1597603)) (node (lf 11611234443) (lf 1144034160575987717) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1035951066443415636) (lf 15638143177) (lf 15638143177)) (node (lf 134706081079461) (lf 8191237151226128269324) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 112711552835723) (lf 3359079) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 1026915279752036396) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 139646433460344) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056363) (lf 8191048004439824875540) (lf 2056363) (lf 2056363))) (node (node (lf 14429659287) (lf 94566926450732) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270054) (lf 1144009971320455214) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122609976631495) (lf 15235252384) (lf 122609976631495) (lf 122609976631495)) (node (lf 958515) (lf 891816090379272214) (lf 958515) (lf 958515))) (node (node (lf 11476983971) (lf 112158508154887) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8412697194487219961932) (lf 13356277955) (lf 13356277955)) (node (lf 6510338139) (lf 7010402336126691033100) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544902529086) (lf 108864268927046) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1171591) (lf 3350935) (lf 8191327255104513048646) (lf 1171591)) (node (lf 103915460059277) (lf 125352647884805) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 1144046255204073556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608413863) (lf 8191029986742780477454) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927820697673220230) (lf 3539313) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959840803) (lf 9371972904725949218860) (lf 3959840803) (lf 3959840803)) (node (lf 132505178595533) (lf 1130488178395004942) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177901) (lf 6494001592850987663380) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877013) (lf 1026916381478387758) (lf 14563877013) (lf 14563877013)) (node (lf 34638576115739) (lf 1008905280899776564) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882073) (lf 1022435873675477028) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056419) (lf 103364831690778) (lf 2056419) (lf 2056419))) (node (node (lf 125906229502117) (lf 113258624155726) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 112158508515404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202833862875) (lf 846759202713157644) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 999913477223727184) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 8322482183) (lf 26941189349415) (lf 26941189349415)) (node (lf 936861435992506508) (lf 1026938371106963542) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 128108608659625) (lf 1044923084010487822) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 927837186387722286) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1022424877485293588) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 972880883537870868) (lf 17114734831) (lf 17114734831))) (node (node (lf 981886983751221386) (lf 98964972994612) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 102262635135034) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 1130522265537675312) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7852564533) (lf 7231979445490303877146) (lf 7852564533) (lf 7852564533))) (node (node (lf 15503581351) (lf 8926462036) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 8265123242996786741326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690018385) (lf 792721504743063564) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326221) (lf 8191291208715307974694) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 972880885953790008) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1008926172224684122) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1035945568885194836) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 846777894411108364) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 8265060173910305767468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606508239) (lf 9372026976508780085344) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958125) (lf 8191237152325639897102) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 927836090164428844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308695) (lf 1008901982096457774) (lf 12819308695) (lf 12819308695)) (node (lf 48934106488855) (lf 137999447965722) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 936836693490270230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1288081174635397134) (lf 963882479503720524) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 17114325179) (lf 963882476215369804) (lf 17114325179) (lf 17114325179)) (node (lf 6510256205) (lf 1022439175163199568) (lf 6510256205) (lf 6510256205)) (node (lf 13872496543863466033208) (lf 936845490254381104) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 172037) (lf 3309873) (lf 7674737351848366751806) (lf 172037)) (node (lf 12550758563) (lf 1080987064797626464) (lf 12550758563) (lf 12550758563)) (node (lf 5167996939) (lf 1144037459110920276) (lf 5167996939) (lf 5167996939)) (node (lf 8707908163813707907236) (lf 720657313769357326) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7527046280383705464964) (lf 3506535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 94566322176044) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 1022401787203895308) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 828750302298963988) (lf 7584194661) (lf 7584194661))) (node (node (lf 1677910037) (lf 1144008871808172039) (lf 1677910037) (lf 1677910037)) (node (lf 1107989973884518550) (lf 927840484922605620) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804653068439) (lf 124807724400708) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 7674701301061115166742) (lf 811059) (lf 811059))) (node (node (lf 55528894308389) (lf 113258623828046) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 1008918474770874444) (lf 14161600707) (lf 14161600707)) (node (lf 8523620447) (lf 5534689831825006821388) (lf 8523620447) (lf 8523620447)) (node (lf 17114783967) (lf 127555966599272) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 139271) (lf 3473729) (lf 139271) (lf 139271)) (node (lf 130304812916909) (lf 1144039658134208517) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 8265123247394833252438) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 8191048001141289992206) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 94566322470956) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573265) (lf 1022413881966198798) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 7674638249566820237332) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 95666438078510) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 1144013269855338548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 103971162662587912732344344) (lf 936839988602601510) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859763) (lf 936836693758705690) (lf 1859763) (lf 1859763))) (node (node (lf 1368103) (lf 117656670355540) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 1008919572671791182) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 122610245099727) (lf 8191029985643268849676) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 1044957170078908510) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3490127) (lf 1646727) (lf 1646727)) (node (lf 91276186993368266130636814) (lf 139646903238780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062963875027648652) (lf 117656066654294) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132506789388457) (lf 7305658328797149446158) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 8486430111093989425198) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 1044959918052671508) (lf 14698602707) (lf 14698602707)) (node (lf 16040911055) (lf 8191210134026410508308) (lf 16040911055) (lf 16040911055))) (node (node (lf 221197) (lf 102263507550266) (lf 221197) (lf 221197)) (node (lf 12685099188) (lf 8855401027962940342330) (lf 12685099188) (lf 12685099188)) (node (lf 120410684874907) (lf 1022439173552586808) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023543) (lf 8191327230915257237530) (lf 2023543) (lf 2023543))) (node (node (lf 3288670247) (lf 8322187271) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 981897976786665550) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321433) (lf 882793497290637324) (lf 15101321433) (lf 15101321433)) (node (lf 3195157) (lf 8560118009296671146032) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 7969876246530466807864) (lf 1597573)) (node (lf 3154485291) (lf 1080983766262743130) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 1008926169741606996) (lf 14027399367) (lf 14027399367)) (node (lf 107598678058756990325784612) (lf 8191183108030599725068) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 918828890305691692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 1035953266943115364) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941675) (lf 7010438369321756573716) (lf 1941675) (lf 1941675))) (node (node (lf 98966046916740) (lf 1008900883457245228) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577405079) (lf 8855464071760653877294) (lf 16577405079) (lf 16577405079)) (node (lf 103367511405016791359471638) (lf 1022424877887946778) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175145169) (lf 7010501420816051503126) (lf 16175145169) (lf 16175145169))) (node (node (lf 15033704600) (lf 1035940073407561804) (lf 15033704600) (lf 15033704600)) (node (lf 4228325425) (lf 1035940071327039564) (lf 4228325425) (lf 4228325425)) (node (lf 794701) (lf 1044959922616074328) (lf 794701) (lf 794701)) (node (lf 1007707) (lf 103366442352696) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3277113) (lf 8560262132181328658494) (lf 1220741)) (node (lf 26941055082509) (lf 1144037459580928096) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 125352647884884) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 7010429358823966933006) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3154255887) (lf 3457387) (lf 3154255887) (lf 3154255887)) (node (lf 797232803100295312) (lf 963864886579478572) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192781) (lf 1022421578413490188) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501029) (lf 936836693356052500) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893717) (lf 837765197128482862) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 963869282075836468) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076770979996205891734) (lf 138002669240400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 8191237156723686408214) (lf 2056437) (lf 2056437))) (node (node (lf 88255274414891845003001860) (lf 981897977390645326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336097181763) (lf 1026932873280389196) (lf 42336097181763) (lf 42336097181763)) (node (lf 6376087631) (lf 6789068428839538032652) (lf 6376087631) (lf 6376087631)) (node (lf 17114587327) (lf 972881983854805054) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 598021) (lf 3195205) (lf 598021) (lf 598021)) (node (lf 130304812884109) (lf 126452897874022) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 981902374833176662) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755045) (lf 828750301896310798) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 810743598760230958) (lf 1466515) (lf 1466515)) (node (lf 132505178579089) (lf 1022435872199081998) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 7010591491709087449108) (lf 7584210991) (lf 7584210991))) (node (node (lf 6107389979) (lf 95666572329006) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 8043708259921224646714) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 124807187660848) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389599349) (lf 8191093043734633545754) (lf 8389599349) (lf 8389599349))) (node (node (lf 10847144907794660253702) (lf 123154362794068) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026932878649892996) (lf 1144027563506171982) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1008928926708973774) (lf 846761401736445964) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227913) (lf 8191210142822503530532) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3293521) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 783720898799976492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784527) (lf 9371954915616207143002) (lf 52232238784527) (lf 52232238784527)) (node (lf 1049465172316979368) (lf 7674638246268285353998) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1008901980485746734) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 1022413882503069718) (lf 14698569875) (lf 14698569875)) (node (lf 16040714415) (lf 8191291198819703324692) (lf 16040714415) (lf 16040714415))) (node (node (lf 4228079639) (lf 1026922978548154426) (lf 4228079639) (lf 4228079639)) (node (lf 1564735) (lf 8855446063959214129210) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 936853182742134846) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523800679) (lf 828752502127525924) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825541157) (lf 981902375437156438) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1008919574550937678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101321377) (lf 999887087602483212) (lf 15101321377) (lf 15101321377)) (node (lf 3211543) (lf 936852088397889584) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 999903583498125374) (lf 1335435)) (node (lf 3959775243) (lf 119855089664005) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 119854821228628) (lf 14564270277) (lf 14564270277)) (node (lf 130307766132901) (lf 999902480765272076) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 927836089560449068) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491791) (lf 1080990362728530022) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958059) (lf 846761402273316884) (lf 1958059) (lf 1958059))) (node (node (lf 5838659603) (lf 1035922479140667399) (lf 5838659603) (lf 5838659603)) (node (lf 16577454247) (lf 1035923579860729902) (lf 16577454247) (lf 16577454247)) (node (lf 122610110881991) (lf 124805711134758) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 8191147084731138834454) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1335331) (lf 112159112495180) (lf 1335331) (lf 1335331)) (node (lf 175926021652528) (lf 1144026463994544204) (lf 175926021652528) (lf 175926021652528)) (node (lf 1024085) (lf 720654015100207116) (lf 1024085) (lf 1024085)) (node (lf 2056379) (lf 972878685319921720) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3440955) (lf 8191291225207982391364) (lf 122887)) (node (lf 103915728511147) (lf 1080989263820882020) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 126452159529044) (lf 14698537163) (lf 14698537163)) (node (lf 135805726957799) (lf 6124994650483552600078) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961229026295952) (lf 9371927868729675431980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901350691461298487312) (lf 1022435872064864268) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8389500973) (lf 6493992585651732906004) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393367) (lf 95666437783598) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 98964100251700) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 127558583844968) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 738678310154043418) (lf 2056439) (lf 2056439))) (node (node (lf 125905692565667) (lf 1035941172919189582) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1035940072803582028) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523604055) (lf 7674512144379207122956) (lf 8523604055) (lf 8523604055)) (node (lf 2080992) (lf 936857584882286662) (lf 2080992) (lf 2080992)))) (node (node (node (lf 335897) (lf 3162439) (lf 335897) (lf 335897)) (node (lf 8707709976289488486540) (lf 1144040758250029158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1008923972597448790) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 891800696679612430) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715087) (lf 3219847) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 9371783754641110941742) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 124805308383252) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523735119) (lf 8191183112428646236180) (lf 8523735119) (lf 8523735119))) (node (node (lf 102264984453258) (lf 98964972666932) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 1008908577555513402) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123159866687640) (lf 936845486160740400) (lf 123159866687640) (lf 123159866687640)) (node (lf 8389566565) (lf 8191147086930162090010) (lf 8389566565) (lf 8389566565))) (node (node (lf 127005338443943) (lf 126452763508820) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 8855401038958056620110) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530088654) (lf 7969687071156861091852) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178765) (lf 8560118003799113007142) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384601) (lf 3473751) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 7527082324569524437036) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 1035947769384976474) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893003) (lf 999902480899489806) (lf 893003) (lf 893003))) (node (node (lf 10403111059) (lf 783720902088310828) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 95665565368366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385285) (lf 1022425977131155478) (lf 5973385285) (lf 5973385285)) (node (lf 13577312605488510992432) (lf 7010456384819777716246) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375858203) (lf 102263642095674) (lf 6375858203) (lf 6375858203)) (node (lf 516143) (lf 1080966173472718906) (lf 516143) (lf 516143)) (node (lf 8389402715) (lf 1022439174357893188) (lf 8389402715) (lf 8389402715)) (node (lf 17114783959) (lf 1044925284241702948) (lf 17114783959) (lf 17114783959))) (node (node (lf 7046897705) (lf 1035945570965700694) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1080977168588996686) (lf 1646665) (lf 1646665)) (node (lf 15101206689) (lf 8191102043237306908684) (lf 15101206689) (lf 15101206689)) (node (lf 3375389) (lf 7231979457584931782704) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p33092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470660b859b174946fe2c48585172515f68df857d1762160c616457d8af615f45ce51bf98ea2eac2c78c20a37b136c04251bb8092012c19748cb91ae232c399483191ca20c28dcc7770db2129c25285a307b21eb489c8638a2371dec289911b0c7146de43887e191be1f828dac14b01d602128d9c04900960caa8d8c0ed010946be2aa87d980ca1f6444351ad80ca130c8d5c7d7119e21ca8d4c79f06e120464678810a34f038c04251a5839e0caa8d1d05b073146860a6808482cb1e743cf816382ca00740b1519f855e46763758294a3230d348c88566a33713bc1d783f4a3330cbc19380ff027e04aa8cbc1f5036546563ce86f3087e1ee43a18570a32745ec2bb86ab09ee13d411382230051464642288531129087610c821d036521f646b887c90df226c437518f90a62112456c8c5115923b614e8272907723b441d87a78f2a1e9c3968348a31b0e2483b518b8f32054c1a65189a14223828c3c6ff05360a428c2c0830581460e1bd905ea30344dc355513d8f3e0e4437a86ab0ada1114221913d06cd4476302911ca2ff1ddc36c87a4a2fb0384063513d85b244f28bdc6a10e9a15da8bcc3df0c7144968928b4ca2ef19cc8bac20f068545ce296832ea2e3131c252516f886a11928b6c4210109415e3cf88b506ca415c16c82db229541563ec8064916b1e7c354822f04624152434c8b511ca21a241cc897107145ae3238676a2d31b4c3d248b7916e1a328b3c6c7087e45528b2c7930ef21ea28a3c79f0ea20b6416d91470af1238e3cf85730ea20d9a3e5c7cb11c5458e36384d308d5458611586aaa2bf1e7c11583910dea0d7c3a287b8911723bc445509f8f3e0574222909f22bd1eae3ca87aaa2bf1e7c118815d06c9457603e80810329456e1f98198a2b31b7c3d5515791c6239442550738dd2436a835c79f20e5157e3cf906a8ab7156c040855e857b1e1c29d42b9857a01ec15c45398f3e0e3c82745338a721d0c29951558dd21aaa21ec441087a00a28a9c82b22a31e543bb86d90f4d18f6302863ca29f182437783f30f06194259fc435225522ce3b08b3e9127182430681e88fa31f44459868c8f9b1f34449514d91ca22328a5c445228d452604d815b228f110c0145145887610dc0145143804a05828a0c753227f026c1d88107005144f616d8028a2770a9c37f5139a23e23ca89bc60b0c1a00a289ac79f05a60d9a899c7790b761e92898c4ad094d44be47188e5117d44b63ca908f0f4d22f682c88bca2571b3486d51298da6449e3ca87a6a24b167c59f512384560a52890c6070d96436a415d10d11d91f3e3e7882aa2131e54884511f91ae22aa832d0650d1944761ef863ca23722b4462887ea213085c1c0829d04e31eb48848270a233229c3e888e1222f1ac488ac7930f41444e27385128f4b1e543d25111829a0d0a887c21b054a09c2886c8ef11c120a64628828a2171e5410d838704ee1eb4884c829118a23d2883c0cd0196007403c812a8fb322ec3ec510585ae1d4c0818328a2070e9c1fb4307807208040d181cc85fb0bf439e8306a20303ac0ce40ab806a093405550ff89de15ca87ec0fd01f61d4a87dc2cd06bd43e63c3812aa1ef1bac05980ab0d8a024411686aaa1eb0b2c1944111806e0b2c16b811083331e140cc50f39f923f342088fc49f93104c2078fc89f7f10142078fbea1e300dc0a280848c93182432486aaa1df1dac18050ed8346072a875c30105fa1dac1068676a1d301341d6843507e9439e0258221044607a2872cfb3080e3eea871c6c90d8a19d2870c495075a0fd2141c28306ba069c11950dfa0a243741fd83f909120e9c23250dd882a105c2325051892a414286dc79f044a1aaa86cc6ef086a1aaa86bc1fd03f23dd286ac04b040a0212869c0f9022143462b686aaa19f03e40a28110a19b1e7485680ad2197088436690c988721aaa863c52b0a4e1d4a862c1490325430e20b848909c1430638b84e2a17f013420d8084a17b093416050bb8f6e3e4a85cc107006a044a85bc251215942d607c82f3022142ce85680ad21631b3412d50af86aa057a856c0350155203e46f880ea15705240cd485f91ba217a41ec83d11ca201a854c385017a0632853c0f7022d42163ce85c5210942963ca8389212641ec3d650a38dee12aa850c8ef1075427e3a88578a0a7414c2bc509d853a0e7284dc795070e1b8410d87ab20f60d3284cc2cd060918ae303862aa12f1e1c3a950958f3a10e42bb50698f3a41a2849c7950712054c848c2190699423e47c908d873a21463e78850a1170b4c3a95089879600a2843c79d09de173c842c43f0ae1420e3ce84ef0b9e10fc2bc50818ec61afc3d0507f8f3e0b4c1af507d8f2a41f283bc79520ee1f44470906f107a1f2c478907d8f521eac390867d0f4141be1a5872720dd41ee478907991ca20f283bc795107623b41a5872d0f5141d61628348a0e70b4c115835ea0e30cd41cd506f869a1a043d0506d884219e2835c2d306c141a621f84ef0af1419e3ca86e1042e1e9c34688f120cb239445a50638eae1af43d050618a861dd43ae83350f1d417e3cb81590699417614e86e107020e643d3905b9092416647788eca0af15dc3a88364a0ab15dc829c4f509ee00a20ccc6090de2079c3284197832e01e40cc5051875a0ff2827c7810f7119ce03c807f058119c633880830ce5) (ReplayFast.packedGroup 6 0x3d342878f50a49b024c066524ba1fa0452924c65723731ae48dc5247838e0bfa922c1210fea1f22921c7890a2548fe04980c6a47b03fc0af5231898a10d4250522581c6032a90ec0ed032948561088674a3b31d6c2a4878aa3a7170c8e7c4ef0ae146e61e08612a333150c3c5519784360d428c9c0e10195128e34e84a2a3230e9c1fc51798a821e2a89ec7952371446e0229242a217011491f51098f3e4892883c793239d43de16e91d8a1bf1e748c950cd845644f285ec799232109c63ca8270a16b011c91e50b385ae4852857c605223542468dd9198a0eb00d487b50538f3a414a837c0352199417601a90b291df1e4c83748e58f2a417246fc77b22f12376370910891af1b8488548d5809a437a467c605246123363ca921c918b1e6483a48c38c0a474a13dc04b04f50876018821c91771e6484848b98062465a45bc049220d22c60a290b4914f0234857489f81ce42f21a6c7990699184e30186128c73181431c41b5806206d20dbc031036d06ce01881b2878b00cc1e243c380660f0a1e3c033078d029601680a482430104090410f805e043a05fc03f017d074e02181d283ab010c0ea41d1808607420ecc04303b10f2601983c8837300c40dc41d78086075a1f1c04507c50f9602283e487c301141f043e7808a0f9a3d4c7950f5118ee302863a90032394400487b91ca21ea44dc8e5113d21d647788a6900b23bc402485b9176216a409c8bb1025218e45d887490b322ec4314853919e216240ec8cf103920d64298834904b214c412480b90a6202a401c8531005220644d88809013226c40448a1918a22da44bc8c51185222646b88d49067235c419485d91ae2282423c84710b921e6423888890cf211c43c4857908e219a417c8971161207e44b882e9033225c40f4815912e20523eec8df10ad1f1e46e87c68fb7237440c4733919a1cca346c8b90d1901963ee80648fab1f6c03247d38faa01923e4c7d300c9003e3e4800e908b211442988f90f5922362dc838902b20d2c3988795069a1a2c39686870f5a23c4472888d0acd45663ca915886931e641a443518f320d421a5c79906950d3e3cc834ea0c71e4c83147ad8f2a1eb22b3c7970acd185630186148c2f180c30b46198c061862916c047245945f6023917c9f4718247d15217898e485a8fcc6c523f1466e026919aa33f08848cf51958ba6465287cc04921f102ae07380aaa207013488151338dbe44ca87fc79d21fd43ee3cf90faa0a3013482850e1809a4382876c20121d90a0e04c8282a19f00dc86750d3806e434a0f4c04b03d10fe602683f887fb01341fe43f7809a0fda1fac04d07e90fee02683fa8f731e6c3dc504f8f36413a0e5c039039515d63ce85748ae71e742b943678f3e0d9a2bcc79d0af115c63ce85708aef1e742bb40b1806a02c2056c035015906ae30681aa8767182c1d94117806e045a089c0370225032602380c8819b011c06646518c121942853c037214d04ae024812a8197011c06540c5808e0312063c047018d02be01a80ae816700d40594115806e045208cc037023118b6303862c8c63181c318464f8c12193a326c6090c99192e304864a839300e40e441cd807207321e8c03b07a10f3e01d83ce87ab00ec1ea43d380760f4a1ebc03b07ad0d7e3cf835e86c31e7c1b043638f3e0d8a1b2c79f06c942063c990808c5f181c31746338c0e18ca917c047245d479636391e4a2f71e748bd48938096224a434c8690d191f1e3e3800ea487036c91f524181b63e7291fc40323a148f606280952477025c3555239a4720a941538a7aa4732c8c14e8acca46f2c941528ca4875f0fe430583af0ea548d63518231045e1d4c919c4f109e600a2223c025003a111a918c6d90c7548be0718487245b025c063522b84560e3414a5229808e012c14952278b8216fc5f15225887215e41ae86aaa4471aec0d88238a44316bc2dc8c74a43f0134299521d8dba1ddc3d6521b885612bc23f521982960672904d209173a161c5d552178dd210d42535215a376008c07f81e9065d3df67be8ebb05be3e82909ceb71c5e11d475a52119bda3bde0b88eb29de73bdc71c84751de5483e744903308ea40c2906cfb31cb611d47da4f0b9c92367c0b58e2e9cbb397478581751e95482e00c801b02c148262ce858b1841481e82c889ca40b1d7c901c21b24030e1c37087a18f261e828ffc75f0d6e44528fec22504b947ee24186489047231441151f9806a00ec269846ea3ef337c65891f582d634328f9c5f1033547c637484cd0951443682d839aa0eb086c83a483b847e1aaa3d0c7a1221a20ea436c8c510d947be1c0837d126d47b61c19152a3d716c43d251e99bd605ac7a351e791d621441cc51538f26454c3d051e5806a00e4157822104b9478e4148840a3c3395c16f8e2ea3bf07b46aa51dd8dd608ac1c68298a3b701c403a82b6a3b300dc01c810d06ea3b0a7d1c6e50c993dde01c803b1eee3e8c3088f9a91574284424486b9156235c43551d785a60c9a451c8c5114547563cd879f04fe0e528e9c6d90c711f5e46787d700c9474626091aba35601928e7c75f0d6e180c18181ad0c2a1e848e6c8a111ae239a8e5c13f010909ee13d81e8a39334f46878ccd0a5a33d60ba8cf4a38f220c3fac8dd0fe9232647288c90e65471623a850f1369470e44287ef91be1fba8dfc57f237d)) (q (ReplayFast.packedGroup 6 0x71c40b825107462d0c607810d19c921de26386e90d8a0c3c21a84bf09420134253887725fa1aac04a925f062211ac23280dd2322475498d487b90f6234a980c8890f19497e37484c7086a12fc25386c510ee1aac14380950942235438f841b07de199498780dd0189475611190aca39b13ac2738c208b4b1dd42a185a50a253b1633e91269b3347343094d918e5a0d2246ac6e9098e10d425f84a70d8a21dc33144bf90ee1b1426386e9097e1c7c33184c70dd210d425286c5097e2354429c311061a3e8a25fc4350d8a131c3748853094a235426384350dd2214c252841b07de199425f4d8d81a63e3a6c0c14505de0d0a6bec0d51ca935ee017803300623b1225fc4c70d8a10d498044b98972017425f48538dd2126c429830d19fb1e143284853808e084c18787b710ee131c362843525fa1ba44294877886a1b1426386090c0e33f426386c50dd221dc38f4d518dc2086c3d0487790ee182421a8d512605359e3db87be9aa706840ea4d518e821d1c3048435093603849884877886a354425243e9898e1b1421a86e90c6a0fa425288770c0e33f438f8d5181c209fc062808b08d5352669f8d1f0c6e34c2681cd851aa218dc6cb4cfd842619dc210846490ef131c21a86e907d2129425087b7008e18d436292fd0cc61c7c109830f10a7214c3cf86a70e921d2c3ce8395061a03040618465084243c433b8625079606ac01481630211214e3558095050e4c72331c0e104fe475485a43c58faa20bc33143a38a124644109841b0cee0c3c1fc860f0c0e0e8c355879b0f7e178443b840f097221cc42983c51b02143467e48779b22143468148178d8a131c21a919108d24c8497e84490dd2205c14d871f0426106c18690bf0cee0fe4096860f0c0e0e8c3558d8d1afa354c06d803308120f1402181ef24bd205e11a86c5098e10d48c8846908921ba423886f9102e1aac3cd8d8d1afa359c3df84090e320c3412585e11b32354c6a484b903e618440d081b5102a21da40bc6c5098e10d48c884692642112437484710df2182c30686071b1635ec6b283f908121c64107830d260a02049898d97068635446a387bf05ba07cc0d081b30bc2205c43384b8a64310d436284c70dd20374981531980f601e41a143e98c6a10d436284c70dd20fa438f8213083619dc30388d5094e4c643cd86ab012a0a1c21a931ca63f1afc3b09114a63b031406e846aa633131c37486c507d21c7c31a8213083619dc1878311086a23542538607263a1aac1439318a63b18d43a485352322119298cd31907294c6e9198534a633025435383090622013497e80c500f203741a184690ed648d48c848c38eee454489c88c2a62f1d4429a43e98c6a131c36284350dd20fa40709303894e23563db88d50f7d0fa638c8635086a1b1426386e926261efc46a84a72606475418883e8a60709fc31a843526054c5610d8272a62710d43cd87b70f62129c988c27f07d24c0e8c8846925ff022c0625191882a46421f4c20f009a10d497e83ed07d2021409f85350e761d443a6930325fe4c3e1e98468a61b20a4139530b911223ca46ac5c911a94c261578394a60f06840d953058496072a97fd0c70d56129c12092fea6070134303862d218e1aac3a981a5094e0254919530187a6119297fc27f01c20ada97ec03b006a11a241ec385043642a441e834ca5f71e7c1699096a3d347a475852f9828e046296ec2d325b94bde1c19158a5eb0b6c1b252f381be032a978c6ef03ca1942977c6ef0d554bb60468160a5d7024c0b052e982ea396a973c2d306514b961c68b22a5c70b4c1c78360a5671ae495952e1858a0d2a96fc079057d4b761c692db84560d9a8e3d1c70aa14b663b887a8a5af041c96ac4f900420582969c1e7065d46de8db80a4a5a303fc09550b3a16607a400f8160a59f058c7a452cd8436460a961c8950f9a463c47b92c2a59701e408942718dc209c2964c1ad0c294b1e377878307e6192a3b3c1b10ece1852962c38b0f514b0e1c487ab0f521a1c3968350a5830e2c37087aaa57f0b540f452bd8442097a95dc22105294ae63b58752a56f088435552b58dea0e443dc52b387821862958c1c706094abe1ab8752a55b10f435547cf817a10ac13b868d8f9e1a32923c76b248d4aae3c18752a553131421a92798dde49e2953c6c90ed618aa952c08b00514a8e2a08514a543071c316529f817a1b8c139529d810601fc2b1529b8d52097a94cc4350bad4a5e03d807f032946060ae815b06ba46028a0c7b50f62450486d52958296158c03e819aa5271a2c2b35291859a0c02947c35502c5094e12986aaa4bb139c92e528d8fde1f4a945c1c70d9618ca944c6c907a54a1e112835ea50b0b343a95283812a0332940c22521f549fe04790aca4fb06f412d527b887215c293cc3f3094149de1d583cea4eb1afc88a52738cfa1e92938c8a30c2549be32983d90c9549b6329926b8a7a1e2a415c82b222949a61d383f4a4cf44548c4834aa4cb1bb43be92638ca2192c103867aa0d30204277906907d2155c298853321f303fc87c52618786497e4238064a4bb1504289525ba16a129292cc8df0f1621d643a88d0a4af024c06252558f96234a929c7590cae1e32454c2130cf1223e3c78889111d21be21884eb115222bc8a6886f1102159c24081750a314946115835e908b0e24422888ca49f) (ReplayFast.packedGroup 6 0x6a422b80891e923bdc26ac0f902250c2e18b830b0ea5115e22b83ef1f6e06a41ff83d307ae0e9c7d984031f6a12e626a856288af01ec11b805d00c60ffc3078641089202943f187e71022219c0da81a11f02115c2f084d51f6a100c69084b91f661be432386788c830ffc1e780250993027c0d481132421115e1f78fb703520ffc2b143ef881e10147da8fb30cce3c241f780e31cb6115c3f4848903063ee222bc40f1f6a0fbc0748ded01c6396c0778f8b00f6102c7d884051f660e9c2098fbb07fe34ac696844908ae117426483f70c6a190432386ab1f02206c58981a11ef62c1631283d2903708d411b8f7b0c4a06940e543ef88163ec42028fb3074e01342078fb508263eec0d483ff1a5634b41d18207041a08447c08f7b1f16068492f844908be115c22e8ded046e206c72d848d07ee19041f786aa90370174031826b010e206c0e847e988263eec2058fb1080a3ecc1d383ff07a218947bd860f081e3ed403183f7264a18d432380e901de3e046f68f8b034209ac9874667880a3ecc026840b1f62103c7da84131f7606a402e83ff0cce440c238848d1cb62c14224845f099237b41d18087040e08341088f811ef63e2c135823726061fa40524b05880a3ecc2058fb107fe497a333c3ff081e3ed42028fb308163ec41d3804d08263eec0d480630c6a19043238f81160a1c5c33390c109aa038c07480ef07a2396c6f68f8b0c1e18941358f7b03424c3e11b81d3264206d2860c3ff080a3ecc2058fb1009a103c7da84131f7606a46958d2d0746137c10682110892117c22b845d1ef63e2c6f686ab034208dc8608b1380ba018c135808703a6206e05287e11035199e26284cf07a2199c1d14b05880a3ecc2098fbb0c8619041ff840f1f6a102c7d883a7261e1ee47dc85e3009a06a45898b05074619ac3e14b05881e3ed42028fb3091a396c1f984131f76191c7c0864101de3e2c14b826b160a15145874b13880a3ecc2098fbb0c8619041ff840f1f6a102c7d883a7261e1ee43238f811f7201340d4932301c603bc72d82971f1609ac57685c116254c8e1d1866b09c14c3e244852d07e906a61ff81a91f6e10142058fb31f620e9c1e981a91f6e102c7d8840f1f6a0ffc03c84131f7610147d983a726464cb4244848d1f72396c97e81a91f6e10147d984131f764c3c2058fb1081e3ed41ff8079074e4c8c995845f265d4c3e0d48fb708163ec42028fb3074e103c7da84131f7601fc1ff919122064c3c1e7532f82764842996c3f70cca1382995c4e30cca0f42994c08d01594c9e04c8160a64b0fdc33284dea64706a47db840b1f6210147d983a7081e3ed42098fbb00c60ffc6958d2d079e0f4c262860f0c4a18841fa83f71ef618d43c186471f0206849918eb321fa075440d880f036e0b7408b532383523edc2058fb1081e3ed422f931d82e237b2860ce5b07df025406341a980c60ffc0a681471f323acc0d490c1263a3ed4201840908223ecc7d88fbb23220fbc32386351f020f4c30786251ef60b7c0d081b703aa4c863ed880ca63b17e40d4855aa6231fd409047e98fc21fa2860c1a907fe43047da931100f24c742fc84e0a63b134c2ad531180f217e426e50c187fe100c2048fb324d23ec20d4c07907fe15640d490c109ba3ed420184091f663ec492fc3a7079d06a60a393111f6206a47da845f2421146e0c18e5a8353497c21a93111f6201ac039807f07fe34ac696840308223ecc7dd851b0a46147c1d383f322da438c33c87530dd2485c355809503524c4e16b8028a4bf4c447d8850902823c240a38eb301e605347cc806100c60ffc92f8fb5080610447d98fbb074e440c1e986470c1e18947c08f7b03420b7c09081b7102a1fea92fd3111f6215640a6814100f20ffc22b845d09c21c5c8728523074e440c1e9925f0dca193419481a700d601cc03f873d0c5a0b5c1658029044e0722988c55900f201fc1ff840d080210247dd8fb31f6a4c3c38b84e0a61f0fcc2638678a1830ffc988930f21823ed2987c3ff080610249878fb2a6230ffc7dd90e5081a4c3e1f683cf1f614c0e04380bea5fb060c784525f87fe34ac69684e109ba1b1435587050dca0fdc8724d2187fe11c46958d2d0806103c2088fb31f6e3eec88183a707ea190428f8fb908ee396c69080cd012e025435591d58c3a0f4a690cd2d1a56100c7d9840f1f6e0ffc1d383f50a3610447dd91030c8645b43a986410c8e013401d8d211e92024c0828029045245f4148516d8c420f4a690c4031f66103c7db83ff074e0fd428f8fb90a4a05e47844ce58116037406347a7a0b242843d34b439096212483c90590f4d23563a7874106551ca6394872f10ef449c40bd07b069112fe10481cc87d306840db81d50c1e18d433b43a3807645b2006d05500ca1fe442b8121001a0f820ecc6e90df2131c362843507d212fc25084a711aa1c7c20d88770f3e1e6c3df83a307de19940ec881707a611a440ec08b2159205e060839483b3084c18686a7086a4bf40ec8341102e42fc06e825e83b31e7c3cd85e10d4e11241a1836f0292096c0e6819f072a11c41328d37097221cc40e81d91a41205e109834105da42fc06e825c8747131c37486c511aa1c7c43b8213061e12fc39f87490a6a1a9c39b84350942106c02684a707d2112423886f90cee46441fc84690c66008406e90ad21e2))) (q (q (ReplayFast.packedGroup 6 0x51408c53b991e241e41a553b78c0e182c20f83d2a76b082c12e53b3841607329d8cd251a3a0b7c66f53af9b0e36542878d06a75b080c0f4511b88ea446a9d5c0f9011a44da9d4c8ab07394e9e3698771224d4a863b592a0a2d7106c8b551c7a38e04823ecc7d90a9d4e9620283a50a060f942a88859110d4e8e0a08525274310642b0516b840e45aa9cfc3a707a54e7642d8886a73710fc2535399834607229cbc0e72159169627585a4a72b0b4c3c28328a7270b64117835ea72318cc106862aa71f1b241e58632a6471d64991538d81ce03bc234538b9cca3c4c0c08fb895db17042d78aeca71310e42ba51478ea2451a9c3c6a9045e08c4829538581d648629c1c6e70a714bde2e092f6a70317043d2537f886a131c93c537d87064b629bdc82b0f49237e30288dea6f3060472c5377827a04aa9bac7510ad622d41b35373912e44ea9b8c7cb07dd4dbe93a912f22754db63c0908aa6d717443dc5369a67e1bf292cc6d50c0a196c92c53678de6413a9b2c8e9112e1bf28a3c579088a451a9b1c4ef0a614d860de932aa6bf0fcc3c18530a3d71de48f5535d8ad6415a9adc65f0f15436630490d8a6b30ed4309508b8f3e422a9abd05922fd4d568c788f9224d4d4e2e190fea6a310fc250534f8caa1b4489d534d84120ada9a5c5c324f54d263c38328a68f0ab43f0882ca68b1e2c43a8638a6870b4487e8304a683449c343834889f720cc44488cb05c613ec3c7533f9112230289dc6b522754cf621083d6a6770f7c89985bb11ea21b423d533991560e6299bc79b0f02015299ac21906914cce3c28752917b1b4c3b8865f117a449a8b7c4c522dd4cc60a988eea65f4c3c47a532d8b8614c2896c38322594cae166909905fe05140895325838e1b2c12d489b913622fa980d30111e54c8e32f8612a643226c4695271a4e22362964c8a325914c7682c9126a61f225c37f530382360ca2950c6cb254122f645e86fc824b008c00e812526354bbe1fc83f521d24bba97ec10302021d4a96fc08b01ba42b40568ce5018a4ade21a86f7091547563788290a1cb007c06f81e10189438e06f8192a1833bdc3e44fb38a063ec6079810e88df11bc34a846690430b64117836487cf050c08941d38c6e074c1f3885710413bde3ed81d104ca0312690c02d01b21f22291c6430a460fe2589c6970d5211aa382c42509c61c3438286aa956b06bc1e3481f8ed618ca40dc8570ff912a628183a50785128e25184a88fd301140208f388fcf1bb43dc47e58faa207c15647df80fe4b7a333c41b07f51326347869d08d512e625c85490a862a8225ccaad0a7e2ad2245c6cd256d120e2f0819688c3428422cc8490735115e07b811287df1ac41dfc76322290ee63c286f103ce19321dbc6ff112e213a196c45908c21aaa192c1f7006201040989054836b0cb43a28324835304dc079850f0241003e1ff800f1f1606a40778fb5080610247d98fb1074e0f3c1ff83ef1f6e003c7c581a901de3ed42048fb108223eec2018fb3074e475407380e11cb611ac0da90e88353003c7c581a907fe0edc7d8840d080210247dd8fb31f6a084438d90bf006a0ee41df84e109161234241846d0d2e438c366864705320aea1dfc3b71f6210247da83ef0bf23eda1dcc3b71f6210347dd800f1f1610247da871b07de3edc1ff85f909c50ede0078f8b035200ec22b8fb5080610447d98fbb042242fa02bc48d0191003e1ff83ef1f6e003c7d984031f6a06a41df400f801e37b41f78fb70972147c2928fb91e120ee41f78fb7097214941ff81a9001e37b41db8057006a42fc1038213065912e61f78fb703520ffc2b043b981ba146a1dbc3ff1f764394208840d1f6a3ec422f925e801f027c007921085f704143a941b58a3e149497e8fb880ab0b2c3a9400f801e3dec1f78fb703520ffc6958d2d00aa3ec420684011f763ecc02b8113033f083401190fd05f6022631181cc80af148c2b04055801e3dec1f78fb703520ffc6958d2d1f4a0be408a802507a60f3c31286291f76439487e84110a463ed42ae84c524d1003e0d487e51d660ee411b80630972067c3f28eb30fce081c7c081a10fbe0b740d98815036a199c7d8805d00ae015404480a5076e003c07884c88fbf06a408c43b9822603e47a441b58cce3ec425c8237033e1f9475987e7040e3e040d081a900ae015403187e30fbe204445c81b505ba0ee408a80f101f21f1c0448f488ccf12e411b819f0fca3acc3f382071f0206840d4805d00c60ffc0898119004a03e416e83cf1e9206cc22480891022199a3f3c03703520ffc042801b02251f9604f931c8ccf1f8c05246418a363c2225ccfbb08223ed422bc3ef1f6e06a41ff83bf8bf2158a0cfc3ef1f6e06a41ff819f1f764394208840d1f6a3ec41d384b9079d067e3208eb308ae3ec42048fb501c6396c04384011f6601ec11b83ef1f6e06a402e83ff0cce0efc05287e50fbe207c0cf80f31e1214942b0466788ae3ec42048fb501c6396c043823700ba015c02a80630cce06d4264880d102203c43e387e3076e0292333c4571f6210247da84011f6601ec1f78fb703520ffc0d08f810c8e158c26d86788c83115c7d884091f6a038c3208e5a833f10047d9805d00ae015403183ff0c1e0ee43e3819f03423e0432381e90cea099437c82ac8c8306a408980f701f23c240ba8f4888af) (ReplayFast.packedGroup 6 0xe94031805f0fe63ecc281860f0fe2216c1e347f38a1e018c02f8fb30a061fb43f887f310be216c43c8ab50a9d186e00e90ac892b4e742a742f7a7fe39ca091c01d0036004c01180251aae35640918fd303da07e47ed8ffd062a0bdc3238627246645ac95c8495029a508224acd591aae048c7e981ed1fb60c5416b801d0046004c00d802503f23ff417b86470c4e48cc3a9916b0c42186c080841b07ee14d42e785c909121254232857c85ef3fd40918fd303da3f6c18a81f91ffa0b5c0808f1d00c6017c0f580f1003a006c0098023004a355c6ac82f7029a109ca1c8509246604843a987f922da21647f983a507ca18d433b92b928410bde7fa82f71ff12ad603181eb074a0f841f283c30c6a12bc33b84251fed0bde07881011e3a017c28781210fee1f743f781231fa607b47ed830d1fe20c540fc8ffd05ae0bdc9a18ff3074a4444031805f1f66140c55a534382023c740128d571ab210841e98621286a1d4a17bc1231fa607b47ed831503f23ff40808f1d00be00946ab8d5905ba4d0c3b582f71d963ecc7f9943b88420f4a091c1011e3a017c078802502461e1418a87871fb607cc7fe94391ff2189c7fa850f02421fdc3f787dd28760b741798ecb1f6650fe5828ff2a877018c0f58023039a183c3128ff3074a0f1c2819111a7763b2a313c41b07f1048e16b81011e3a017c0f580f10046355c6ac812328760b9c3a981cd0c1e18a47f986270a12048488887fd10f21fdc3ee85090202018c02f8ff90a6a13fc1e4854f089217842be85d10f7d189e6ac8d5705ae048ca1d8753004607ac17381cd0c523fcc3078ffd03e63f6c1868ff102023c74031805f01e200748888ff9287e3fd431381210a1a06047fd8f891ce6037c8fdc49b018d189e01181eb039a18a47f9860f0c4e072403180251ab21fdc3ee84ff0792113422a8ff71c06105c12283f923f60fd2a1fc3a50a1e04843fb87dd078e140c9fd8ecaa8773ff40f98fdb061a3fc40808f1d286b041c0bb8f5a824750d40915439829a50e2a1acd571ab2067c765802505ba0b9c1a084f3020e2c147ad8ff3286a3fe4a1cc4270ac150d60808f1d00be03c40128fb30fda1fd409081a90a1a3fd40ba8ffb0836500c739412382460c5e0a48f88824707ac1a1410183d6355c6ac81011fd20c4c18b8fdb03e607b47fe94351fa504060808d571ab207c40fb81ff1fb63f4c7fe8323024546c600d8013083a46c2a03c449095303940564123a80e4bf2080c1eb01ee12a417e802302020c043b581cb046a0094a1d8ffd160a3fcc7f482dd1d96048c7c481f11fb645ac7fa81eb2872006c00980850cf646dc06f80ed0df2380c7398ff708ea12f2254d43b1ffa12a40f58d571ab20c4c3c28fdb286a07b47e944a989523ff4a1dc1f303fe3f6c1898fe889530b7407b8ecb00c6017c0f580f1003a355c6ac943b25fa1dac2548676a87b031c739543b81ee040439a8317060150e6031805f01e20074254c07d0836109421384211fea3fdc7fc8ff30a06043c3f8885b095250de224844f015a380aa1ac10300464bf41738088a5730b2c95c5433874e10541e754318efe1754904542f88060f82a16c0df033550ae97e812aa8530c641908752a84f4b7c739542581160374056542381ee04aa184c31106121d4aa10c2130685507e046905ca83b004c00d8084a837004400c8084a83343f408942e785ea0b9c3a9541780f201f42b15261808a0e949305415874e46441fa94138dde1932867c2ef219d023e04780910d551486290940e960b1084582539984024e621f1c3a50c6e0f8aa08c087089e0292a07c14125a1503606e90aca36f00d40728084897b102406a844f010e46dc25e4487890e124c355540b88020e941f083c30fba2182904c6f30f7147061bc88c4a37f1d5c88a457da37e15f48e085910b2a2e428dfd1bf0af9125e904859f0b1a16845c84281892e1274355427984f20a04355540987fe01f442a84a9089202b2a03c623060d075640c81d4a80b14a4081812aa807126c1fa540183d2007c06253ff893648fa9fec85920aa000c1f053fb85ee4eea9fcc25b04c2039c05653f78a1e342a9efc093226d477e37d8d349a97115c6794bc18cb630c25ddc60917764f7c1e08bc1177b19545de4bbb8cbe195c5dd83c1187535066a091df1a954bfe06e92fea7eb00e401a8260a7e31a8c3a786070c1a1ce412f825b27564fc225fc6070c1a12fa9f9c1470ac54fc618081cc88af04ec22b53ef828606729f6c0e5033935060fc81f31a81350e01980311a854fae0a284d4981f303c60953e9803201a405653c399ca4aea6b5c08b0191355667282929a9b35346b581ef1aa935360fe81f31a9933a620c93c299bb33a42878cdca7cf02040418342a7cb05b468648bd8d5e22f29f1c13d03254f860a18118a7bf181c3048c4327bb30d432a8c3ca7b72e6c5cb865717294f6697c8d38a7af03e408b53d5883a4f129d9c6070c1a4eca9e9c335260245429e8c6111a5d4f3e42d87f8a79b181c30487170ce1303e3038609181e195c60653cb8e821d34304860b0a6e14d424483f68f871edc3e153bfa77e34e29e4c6070c1a08340e653c79a5e140c69c53c58c0e182c1e9482f905e1f529e1c6090c16147c1fc53c1840e0c9a8d9c7410e9e46ca9dfc5e91a694eae01b93aaa77b01c4039819ca777)) (q (ReplayFast.packedGroup 6 0x143c1d283c910aa1f2427f83368793015c07b8f1d01e24c4219bc01d0786112405680a11c05015e0d4805685ef17d40ca4061866e105c7fb80d901aa380c739849b19c9015e78e804100ae3ff417b8ff908260184765802f00be03c41e48ff50a1e3e2428f80cf2489154622f80ac8a3f064c040855087933c7400e851f00fa105c20a8ff71fe650dc1e382f71ff23b2c281804100ae3ff42098061005e017c01190550fa61fc43ee8fb307920b743078611039a3f4a1e3cd571ab203641e3451f9f12147c2848f1d0aa3015c7fe82f71ff2104c0308ecb01e2006c28081711c0646dc0a48fe90f12471a28fcf1d0082015c7fe82f71ff2104c0308ecb005e017c00e802507ea11c428f855d0fae21cc2a88ffb09123fdc7c481710bd2380ca0384ba8aa30bdc7fc806101e215422aec51f05ee3fe403080f1004a0cdc7fd85518a1a048228fc0250082015c7fe82f71ff2104c0308ecb005e017c00d80130ff21ff482a8879019e021419b8ffb0a1a3e240a48fe90f1214042a8433787ea1224a018ff701aa39ca17bcf8905ee3fec2f8819685ef0bdc7fa81a91e3a010402b8ffd033e3fdc208814b00c23b2c017805f1aae35642888473066e107c7f983a507c2217c1f1c7c91a420f1e06a94271c050cde00d8013010a037c0c18e7285ef06a478e814b0036004c20c808501be39cc17b81831ff50bde20c814b0a3e17c42ae41a985ee3b2a030cecb025e3c7407f8f5b00c205ac701419f8846067a030cecb025e3c7409a8fe9026e3fe47c48061025a015c7fe801d003603948db8419083e108c7fa8ff31fee0e9418b9407035221843ee8505078506a61f183131fb5048e386867a80c7190c1fb40579d96015c7c482630036018c2808ff880c7109c9a140579f123b2c03181231e3a015c0d4826382e2380a12cc2590d2e098a0d4c12f1fa6017c078801d003646dc07290ad0296052482e82351ff23fa416f810f0fda1fc43fa8813260e3f6c873864703523fd2091c01b01fe3d6c0b58f891c0604f48db406380fa0ffc20d8425084e10847fa8ff71ff23fcc09b806302463c72031c4271ff210847f9841b1fea0e942128ff707fe01f400e850f00c6217ca17831788e211d4a1e4123805e017c00e8d571ab203fc7ad816b1c064b7c0568e730892048a02bcecb00ae3c7417bc0ff02da3d6a091c0d524c1040673991fb1ff5015e0808ff50836048c7f98057081610247fc8ff71f12067e0a580ed2839015e0808ff502463fcc20d8ecb025e0104017805f0036008c02b819f00f2033c3eb87e3066e3e248db80ed01be380c7fb8e73282208d40e481cb05a243ba0cfc013156a42fa02bc1011fea048c7f9841b1d96008c7fc82f70c1e067c0e483170c3e183c281841b025e0104017805f01e200740128d571ab20f1c1e488550fba1fd43e98057048a02b497785090241015e701825f01b203441108ff700ae39ca1e3c01d089202b422a8e02862f140c0978041005e017c00d80cf00ca211c1e48f8900f246dc0768e03089e3fda0cfc2f70c463b2c0808ff502463fcc0978041005e017c00982dd05a23ecc18087f1033e415217bc1011fea048c7f9841b1d9604bc020811b005e017c0788023039a0b741688fb30fda1fc43fa87db20aa033c18b90eb060218d4323873b1fb6042409081d70a1a02dc17b8ffa862f004c0cfc0cf062e42fa080c1010802048c7f941019d9604bc020802f00be04047fc842702463fcc1d287f300ca211c0cf860f0a0a0f1a0cfc023033e07323f9c01b0026033c55a8084866f109c020805f01e20534a0e9439019e1424922419f85a23b2c0808ff902463fcc1d28427025e03c46ab8d59033e43ac31a81eb0a1214442ad85ef1ff507ae090881b07c9067e1688427003a006c009802328720bd433b92332555048e0128b048203008c012943f03521fdc3f7812f0c8a3ecc30782dd0399018e097804100be007421284211fee3fcc69094091c05017e01181eb00c6040478e81231fd207dc0ff8fd31ffa0cdc20d842708423fd47fc8ff300be3b2c3f982dd039a183c322405f82023c740918fe903fe3ff419b841b1fea109c7fc850f08423fcc1d2807d03ee3f4c0f88fdb00c6017c078801d1aae35640cf831f02423fc43fc818110b239cc1f08471018d0cde0918fe903fe3ff40fb8fd303e23f6c0808f1d1aae356419b80f9033e3d6c18f81771fe10cde0918fe903fe3ff40fb8fd303e23f6c0f58023004a355c6ac8ecb160a3fcc99981cd0112183c19b81e905ae4e749e787530f0e44429e7c1231fd207c47ed81011e3a355c6ac8743020e44147ad8289274b05d4739539d82463fa401182d703fe3ff40808f1d00c6007400d8013004a355c6ac8ff90c8a3fd431392330f0e431c29a46458a060e940d493cf078d0cde01281231fd207dc7e981ff1ffa2c147f98ecb03e23f6c0808f1d00be18d43238ff50c8a3fe43f9850f066e4e92322d3332222048c7f481ff1ffa07dc7e9802303d6073430f8089039207c47ed801d0036004c6ab8d592466191412f8f892687052c8db5333804a048c7f481f71fa607fc7fe8b051fe63b2c0f88fdb02023c74031805f01e20b7416890eb0c6a191c7fa83a50fe63fe4888850907ca21843f78505021d44462b08ab582963e2242dc02303d20b5c9994645a1ce191416b87528fe7) (q (ReplayFast.packedGroup 6 0x4c1e2cc83fea60b17dc0cb47c988861f22929c77324a541a62e29068a5e3107c2b052bd89224892312c20d0c4902261068088813b10ec04e413b8276508a955c1ed260d4a5e357932291bf1b6c46f528b8f0a4bc2944c2092609363606a8d8c9afb036c6be48cf8eee233a13dc20304f522c601b88b0913f083c44f41b981ba06e2942c08b281949a60a184d4a3f710549cf4d6b81ba35aa3f3c77d0fcd471e3b5928aa36310549345103882a440a876c03921d9468615291e707dd43be1c7907e9e3b0b4478e434f869e30a43588c2c8917122c22d825ca1bf46848ac49d786f24ce48e047a7855e4af22eed0a106910d3e8e386ad13ae27542ee8c2f0f361b9c8778b5f185a1adc35e8c251726181c3d3834f029e055c60b84390d56089c1119052869f471c2ee8c2f0dce43bc5af90df16760b1461686b7184a181c35e8b930f361a041a790a110920bec60b843909162bdc1bc907118551e9e61686b7184a181c35e8b9302a61e9c2d1879b0872174c2458bcf107a2bda86fcc2d238e177461786e70f361ab44eb89d50d6e1af46128b930c0e1dac0e3938f05f6305c21c90df0d56026411180290f020182877d1c70bba30bc3738c2d0d6e1af46128b93224210e43d3c2fb182d177633e86810bba2d7c8fd90ef0e5a46c460b8439185a0df4340867d21de1cb489388f120f20d340a791c70d5a275c4ea87a715ee1bac86f50ef86fa43bc43b523ba866192a2eec5dd23f72e4c35e8c2c8bbb30ac3cf91c7044a30b435b8c250c0e3b2c5e787a30cfa1dc49c088f710120bec60b843922421bac57b85dd0702053c05e85c10319471e55286bf185946c61be815726aa0d328d0c8f522e720a494f48778cfa1a0443b516d817a1b8c1c585c10f5a23d4414886d04ee1a2c24051118332079c8b947a78f4e43be3b88c2a8f4f0e04370821b0f4e23848ff8c2511a2449c47a88f1115a41e48e0834d06922cec0a7872705861dac88a92750d621af45528c2917264a840e386530cca309c615863b0f1a073c198830305f6115c60b832b21d710e43a18576a15f083c8d04145828a42ba24ac5e90929067e1e7819f07a5439e07480b2a15f4feca0c40f58a1e03d409041b981163394006c6f70189000600693fd000206e282ec07d057d412e02081330fad411e116828b24753ff60718491247d189631281cc8bcf179c23b84ba9fef1b1c38f4ff581ce154a7f9c0e124ad3fa634f86a909553f6e14386aa9fa71a3c34f825a9f67026c04c86aa8aa303a42a84f1d859e00a2765c6e9086a356636286aa9aaf414c690c15b0051125620484ff089a0f0e24a83c297e31e7c9424ab581c242d2430c2a724ea44bc3804859854a1bfa42ac41707ed211e4238be50b6e3162423c5bd0b662fc214bc14303250a3e14b869f051d09ce36b82728a2f144c0bc85168bbb15d42bb84ef0bb90f261e484648fdb04f43f6812b09ee15c240dc7870a6d1fde0df81aa8feb4a24235446788ce11ac364939e8fa71f4c0c647f381be48fa3f6c13d0fbb501496885768fb713bc2e885708fa7202447b40fd8286044c26a80fd0aed1f26010802509ea057c2bb46238e7a0ca22aec0e50aa7023485645239c4a05c477742fb8b020bea28fcc170b3e31d2244c77b0a82496204ec0a7044e02721ffc5a10b3e2e4a1f1ce91209611d482343c98d9a42b423743c78dca192a19bc1b11fa50c5e1ef8657215d0bee2c6858718590bce863926883a7128c8c8943321d21bbc25341a98a023b2a02fc6c30c59000e0018f1d01ee06a202bc0c7018a11c413281d28007000c03f808300ae142402f813305e5017e02b80030106142403f805f05e715847fc426387ea504c1fc4061820e0bea02fc0570a120104001808300be0094287850d1fea3fec1fa806108e212247fb840f05e63d6c07c8ecb005e1f5c43980f91d96000c1318f8885e7015c2868ffb0a1e3fd4012800301061424a0193a482030344701405780ae3e242ff92970005015e7fb805702663fe4001808300fe04bc76581311fd215847c480f91eb603f408d807b003a1e1c08090ab0be214ea0cfc6c90c59015e0cf8ecb01f23d6c02b800300f600740ba943c80af0f1c012819f1d9603ec07e805705e5091612286aa85e711c407c8f5b0082000c03d805f01e200740808ff527fa06e20cfc02f0082000c02f802505e6204c1e3819f20aa3fcc2088ffd040e08341098fdb1fa63fa40d082df036e183ca1d42f38ff203c4090426384c601ec99492970892178425d41b98ff204820cfc03308124152001c0031f11015e1ff841108063ff47fa8d571ab210242078ff303723fe2001c0570286000c0cf941c837345b42918752833f03e47ad80f71e3a037c9d2400380fa015c0a1819d000617f47fc400380fa015c07b8f1d01f23d6c00e80031fea04060bc81750201000e02b80f71e3a04cc0cf8ff701e2143c0dc8003262203dc78e813307fe0cda0dcc057033e3fdc18b8ff308423ff407b8f1d0a1e04cc1ff807d0082017c078801d0792220c4068d211c0642b411a93e10bd20b742a987891fd20bcc7e981eb0cae06e218bc0f71e3a143c1ff807d003a0e941f1885f062e0f821f1c03301ee3c7409983378082017c6ab8d5907c5067e02b814301ee3c74020805f0036004c0cf80ed23623fe40428ff302660ffc20b80331fea) (ReplayFast.packedGroup 6 0x1e7c0ae815b226e00a427a82e68fdb2d3c9eb810d0b3a161c5e48c89269610e46388eb10bfa17dc3f68ee71dd2143474a5491909a0e6aa47c79f22f64e2421c85f70be617142bb846b08ca301c672873b09ee0bcc08b9212a91b1f7ca3c548b811e02b2a44c2252685521e9a58160a7f34fe4046826091371abc32f929711361bfa1d4c3a90d5552161aa9464a8df16745e44bc58b3a2f12a36c3b508c951a636b86fea1131b2431590890c5907060e080289ff3000c7c485fd07ce06a60d48ff8a0d70e3483551438042450aa32cf8b24d2517225dc06510ce12eaa31c07d28c302040c9545d9d9a3e2c28085fd20013f36756816d1e8539ee2808f5091531dd42a0878e90630b8c1cd8831109507160e288a887e301341f88028918308140f441c5838a0ddc3de88c106d21db473d86f505a61e0496e85390bee17bc2e685cb0b8e51148488671039e3f342c38c809f9b3f3465086d128b93f363ad8fcd10ea0cd42c38b449f9b325c634865f0a823f3273dc37728c2518c3c08e7b0fce413c90494650d3251bc84584ef06fe51a4805c48915e139ee2e3946e91831e0416983771cf64b7495a85cd0b96171ca2288c10b0e31fa73dc78105a60ddc91c82b928c2518ca3687e7209e482433894650d3e196c1b3900b249a061c73d546da8da5182a41c0e90aa552062fb8570a8ff115c181525b8d3e1a8c354925aa8fb0504095547ba8f60b040778600a8f719cca3cc0eb032547560f391d4a30b19cc8c28560a5a71e149694f919f3e0e5c7c85409a81215c2a3bc09b011a11aa8c2c07d230951d622b90f490f721ec3c55473876213e2471c8e30d5215d2a38c29122fa0a62a35c2d926760d9a9c8c0c7051d44869c886790c5507160e288a986ee4f3c454505186ee0dfc8358b2691530ddc3de88a9169341fc34f904e91531ef41bb85f70bde172c8359239057251aca3041c5838a0da411287bd0c0e0ddc3cf82d30f020d9c45486f5256a44842fb85f30b9a172c2e3809b288a42440b09051039e03fc07c806106521d541989319245a2d24a3886d110ea5172a38cb4b28e22ffa43ac7730da2196c31d88750f192d265a48bfd28e3043490948a986ee1ef43c0946128c622a43f3904f2412519434e946f06fe2bc424487db28d151be1bf92d58b0e2c32454c75b044a0ddc1698367029e1e042d187b30b96171c89094690852026c2a08775239a058407f832906621e3c469914d0ace0dfc58641c58f7a0ddc3cf82d30f0246ec0e285c70fce1ee41ba868f0d3e1a743b592b906ce22a427a815d007207046ab41c58f7a4b54a3082b924720714a36c5f70bde172ca35d4690a823e42a34c37f160d519e35a823a838b1ef43c082d325aa0ddc3f387b90d1e1a7c1b381c506e951961bf8b20a8c70dfc59148c1a122073c46041c585a61dac45481c505da42cc193546186fe2c9296ac7bd06ee4b52a2fc6070ed60b345f892d706cd4b5637a82d30f0214e496e85a30b9a172c2e3814f288a42440e792d51182328463f8bfd169231a43ad84e908620cd42a08775111e159a460c8c1190232945ff8c6b0ee6516e36d945a91831b44a2e875b0cb61dcc31d911f115a230446c913b0f16150455b545d990a300c637877b28b70f7c437863ca5ab181c3cf876b2572018496a53c18c5a41b431948a98c5a18cc210906d11524f02a2cc58717dd12263ad8488a11307048445457915a18f2a2ac2d325ba13bc0ae84f52122078401454538ee21de46095451870616fc8b2544f8d8a1ba421a921709424a148fd8468a89b10d43629217250a11aaa25c3830b721eaaa24c08d01614b2632f87590d5e4cbc9d3829b11ea4b2412d527d844649f2a23c2cb037a50caa22c1e7273a0cbc1938025288704fc095544183ce1e141dc83270ca60cc43c6543f845643eaa1ec2a5265d1a36371829d042e1a32a1bc65f10b150d621c86c5230150ce11481e1035550be8ff88e1214241643af86b724ce0d343968687224d452e35b875f0c290b463a882d1229615e2762c7710eae212c42487cb20b23b1488a48598dae2162a13c4450051508e0f281aaa82b13d42218570a82710e48955411837a06aaa06c60913c244daa04c74d0d55501e11286c727f6097c0d686150ca63fdc26984db2651500e357865f1146225c94b844d0df90d4683c8350a7fb1ba42e284a68d1b10c4346929ea7f71b1c112825aa7e34cec41053018cbe4c049d3532f8da61abc9d3865f265d461e37883b903ce194c8c345dd91c21a1c2ee53cf844a41fa9d2c2210d8e1aaa9cfc5b902b21eac3d486870d0a1cac85e539d83320ee49c7c41b07e94d5636e865510b141ce363843f20e51f4e37085c1017a1f4c3d6534b89de4d2a9a1c2d306c94cee00f802302c1488e37082a5211e1eaa6fcc0a31bf1209610b829f2102488c41288eaa67320ac89351bd89b246f299ac5b9183923161df918911892f06162933487d3197c5e041ed83da0fa23e7c6e30f9d00060208000a3031e7c8c0513d8c0a44f21e1c40b07850bce20a82f2a4c3100493053338d224fc292cc77b24b121be2db886ea46b1e7c91a43af809a0eba991c07909a9179e20785e690c31ac443048598d62216242dc89310b519162028644824b01cc09247298dbe4cea341c6830e5121162dc884481eb04cc07a52b98c0e4ae2988c4152829))))) (q (q (q (ReplayFast.packedGroup 6 0x716075883d038a4b5495894aa838b43243dd81c5170248dc86c41c58f76519c86481c502a6529a86cc21b076f054c86c41c58dae0a942c38b7325622d4c0e286b32542194c1db8f5ca61b129c21488a0909f3fec1ce817d261a213a958c5c7271142263db908890a7207c958862c907b03ac86487bb029e214c41e8b81164a48dc805cf5d0436212c83c834c90a71eec91c8371035120f607581630b8e053c3dd879b10a62dfc591859d17864d2ca2e8c6b0de62ffc2de883c90a703ac42994ab02c6171c3cd934b28ba2c1c37686f320162c82a55c59d15c9214e429814f2192529aa54c021004a057aa53c21b054a43661a690a110923d72429c1630b8e1eec3cd8add21b21b5c42987b10f6a5174a52c1c5291f471c95092b907564ac2a2ec1630d9a10e493d9409020e089c0af52a38eea4a8a0e2c1c516a54b8e8e392a1256310841e741c5838a2dea86ccb7f054a2b72864c37b06fe2b7244dc76b256107161e0889a81d703ac96e81c50f76161c64480eb0dd608ac5398a6f0f3e05740ad913728de1fb636290c883870da483540eb838a03ac0e187bb169e04341ba8b2715a20a7465383351ff2519408c917528f23aba0e1c1c50f762c9c0758b4f05a6043436381c30fda161c2ce8c89291e2f22828c7831f451fb65a7810d194e0cd49eb835506fe4b8c76b42e7a63243120e1c1c50f76089416987ed06c903ae0e287bb164e03aca3d8ad105ce51940e18bc90e3a1c6438487130f762b4410b829d194e1e7ca3c837f1eba213c414929f180e414411893971625414621a86ab21b2181c69f8ca30cae32720e1c217053a070c411884f1ebb0dfc1ce42e7838a1eec568829d1ff207143dd8ad1042e0a743cf837f073a213c4118829253e301c37481c317921b1421a82e70d560d4c7ae945d1f16055407e8c8885cf13343038d230bee513a0e1c0a30d8208ea075c1c50f7603ac59381c30e261c241738ad11fea51948288355164e3fcca3c94a6a0a307143dd8b2701d6070c1738ad1042e3fd42ce90511791519603f8079056d414638e871305361eec5939051073a213c414929f180e4cce21a846a85cf07143dd8b2701d6070c3848713059a29cc537836925020b9ca1a871d0e321c24389933b248e51dc0b080ff01f20bf4180824b0e6a11bc19591fb0c9609ea173d28106d208945398a6f17924fe40de8583191245248c041c3838a1eec0e1836906aa51920e1c1c50f76329c0e18ad1053a3fe20e1c2cd14e61e7c112924727f632740e1933328de3b2c60386e30b0e3224a09934b0dca31c465184e70a8216f418b40eb859a07143dd8b2705ce4a04a52836706c208c417794a9041e0adc9cb80eb06fe3d24759816b1bd952a6166836105de07143dd928115a20a74a2ec37f28b952960e287bb05ce4a045688b27294a1c4c3848ff5041e0adc07580e1294f1e7c1bf8d2b1f4a37b472d8359014602f43558bc9086a301aa52c1c50f764a04a32cad1053a214e1bf946485cf0cc416681c50f762c9c653837705ce2b4414e82170732213c4268829111252941888341253e301ca5382ef05e20bb4a5487130e3218b44298c9d24a6328aa54c7bb1f9a17f40ec946ea94f1e7c1b28ff90d4608c49cb9479028a47a2a52c1c50f760b9c5688b27053a0d549f583411ff23fd4a3c94a39d6205c46f554a1a53e457c8a68826873f1b0445042e7838a1eec1bb8331194e0c44173829b0e320e7c9508853109a3274651888924a50b9e3dd947b06d229cc53793fb037a0b9c231c587191107160e287bd071e118aa4fcf110306398aa4dc5011f95405e72c8f0703063eb276ec453098520c62808505202d1da63b4810d1061118e76e829b29361bd423192bb25024b7404982d30f02413c2e685c702c248fc07f949da6320ca2a4dc46325023b741128b4b05a60d9c9eb810d25c63b5c19a9236a5c74c648628eb296972d2c1528ad69dbb118c97183910dea4a0476e93cf25ba413c12685f727ae484276ed2e30722519496e4ed99db213fc76e54999f423c140c18e56a5c70e3c97154979d263aec0c18e2ea90b37dc6cf81831b8951ee11282cd06d20d92971c463250208941698781279e0d9c9eb94650fbe09348ba832704060afc0759210a5030da4940515f89d216dc2188566a11317dc7c5446388c64224971829b24720e44115915f0dea50fc2fb829527ae4a1490852e3871e4b8aa2fc4c5094d06a67c485fd24d206a2971c46320d6422415c9464a113118c9714fffa70e451c1b24ecd8ed6422264fcca51933326432b8c9e8ce7197c650446388c60d641aa86730b8e05748ca8fff1d9a48e437a92b5052a1dfc91f807d00f2037c07191858ac218027ffc2b90dea4ad4a38877f04064614a3d4ecda90a118a339cfff0dea14e423183591ffe1bd41aa867305360a5404992850bee058407c92108ce73ffc37a84630a720d541ba85f71d9a19cc7fa84d524213ffe2318355057248e4a324ecd86b20d542f787af0b96450c800945f09fe14047ff8ecd07a6020426a5495871e0d9ca49c69f0a71118e23194678b0e32042e393890b3a2f0a231c375059a4b6c91c82b928ce171c1c788e288b7116c23186aaa8cf125c1ba82cd292a17dc2ff839d109e208c1c78367292608545898abd013e519aa4ac38f1f15524e80185651eb94b6e1c892da85cf) (ReplayFast.packedGroup 6 0x525608d81cf065d0d8e1b38363059a0dd2a47c4110fad51be086896aa8bb1bdc2534861895a2182a1cc8e128674284a08c1530f914eb6358911511d62144a56533d90a245e292cc653077148de0a788baa343012c0268650a3071aa412e5179854a0e728b1c29d1eb943f604181e896131dfc2e592b495772aec14e8b08a1b30dfc1cd409d8b3e0272864c8511eb942f61bf929ea11b068c0f450898da2196c3b9863aa0db48fc14a505d854a3d72806c38f25010ac615888eaa0171b2c3174ff9854a0e627adc65b0ee61e32709c6c90c5d2e0e1bf91a0969f0b4ca4a4b49871e2d22582c22521dd03ae0a980ea94f706fc1e948db82b2457a075c37b25c1027604e80eb194d229687e8116906b0b54a194769887e17142ba466f80c2057a283c43914f50ac6428839a81d702740758b8305622d3c19a8507058a1d6c08682e31066384a283c09d05622d3c7ad87bd01d62e0c26986c50ed20a6c38f8653058a0cd43ad810d05c620d42c388db1912223c9a58c7085633d6c04e87bd0d8a134c0758b830cde141c806900b0562118c3ce843908d63fd48bd90748a0f02743378f5b0f7a03ac2838ff88f930de410d834c8cdf3d6c04e87bd0d8a134c0758b83053619bc568829d164e1bac38f837106f60b2c362858719121e743e4934b114a50ec5828c710c0e1dac17f83050a8250e4437901c99471aec309466f8536141e23184d305961b1453987c908724d2c8b1846518e202a41da84e70eea15046518b0528761dac337850706820e8a651c71f25421b943748c9d23f60f4c6518c07083e195c1ef90488ed30b1419a87990dd61b94593876919453fe61b88ff8a01b0abc805c3b7164d400630286db11413d6e04e946e9db313bc3a943b784360de41db488f8eb6223a709c84d07412f061bb9440969b1a2c1a648a98eb622a25a5c6f7087e1aaa594c3d308dd2c8e0f38326959b05bc6f34a9fa11a231a543c78503ce0caa53dc4c50b8a1bdc25045078eb618b418186530216141a452c43908da11942f980e90aa64e22447c77522f121ee70a844d1c2508ee411823a8a0f21ec283486f86220512427c6f90f7920c625886fc8ed347043028773038a20fa35ac1cf09130cc419342e5859e50420d4c6ed0efa193204ec0eb013a0b943dd81a9170232945a68acf06f60a9c9d48bc083530b941b6848903520dec16286b523822f049708a7b02b2519c55e46b5866a1d6c3dd883f214220cc42482e3073248e441e83930bde140480e41a989120cd4172836d0f762a1c5bf82a703521ad441e85f71f1245dc7cb46b58f762dfc54382a721920ae456e90890dae085c42741a989120b9419a875b03521ad41bb8781107a52942e585c716b62dc45b987750a82223c8af46b58f762dfc54382a706da20f41c9900122ee40320d4c7bb16fe0b9454382a706da0ae40d48f5a85cb1eec1728b8102a62d341bd92e110861f3435a883d0b9a171c601915f19091ad65a6837b25c242844248b25246e3d72172c489066a0b9427dc37b058a1da2172c2e5029e05545b992b10b3a2d4a172c48906de0b94864883d0bee171c0b18f4685cb043419a875b0ed20e6c396884d109620cc444880105ca1e3c0b981ad0a82161c04f826116e21f6c5b9448986de1eec594837b09120e4c41e84e98bee3e92244c15306f62b5c5a5900a838b1d6c27d409d8f7603ac0e2809d057212245c08acf06f608641c98781107a52942d185cb0b8e300c63784e9190912263dd82b905360e4c3c0883d294a168c2e585c709122dfc5668bff18d632041bd821909d310c48e681592179122616583930f02529441e85cb288a171c2d194b1153e0dec35a8219091213a40ac9183217a21043428431112e1bfc32d8bfc89132fbc62b848918fd1ed61ef886f11bd027607581c5013a49641bd94ab297108464188ed8813b496414d90c9013a4364592409d914a1eec86492590536027486c8b22813b054c3dd87df28f23d243cd87bb0fbe51e43c0933d0d9a0b2c3db87b520ba181c3b591c72542071c95c8663283200ec108906d060a0c0c04e945f057e08fc1868069035633f491991b0a0bb0a6c8058b1b0cbe3d54108905d0cf54cf6a4794a715ca2c6c32f83c11eaa4cf47a548a5a952053c3dd90c924b20a6c16593ad114a402c59153ad8f02058c2e3879b269649eca2e81070dda1ed40af9091003e4eb2452d2e3294e2b9458d83c1252e0e7442888a4a95f1df4a52c5cd24113f3e7e78e6703063c52a08c2232821098634a86a904c149663dd8b8116fe52c43dd8b7f17020a6c3cd8add0dae1e04a529259256252caa2fc43528bd49663ad879b02c6171c9a5945d16e21bb4379854116fa49645ad448b87564b8a1d4c22109160ea20e2c0eb038a52bca5a837b29730e4c41e85f7296f054c7a4448b8d9a088430391c7038e122aa5ac83d0b8e52ce2c38b728753181c36591c707524b8a54fcab7153e12245654fdb886a3f6ca2f54b187261e04165883d0b9a172c5ad944516e212245be500197021edc2f785cb200215045b854af838a03aca5554ad854e0e72a55c16328cf171c41e52d588de10542334259807200d412c483d8dea0e4c82741c58f7603ac41e81c524720dc496a946715b94b561b887bb24724b54a33c1531eb54b561b887bb247243245438b7f042e1b5c7ad9089109d)) (q (ReplayFast.packedGroup 6 0x15c434e87b8ab071e8c04e482f8cb6195464d4661905e1982ac0cb6316f92fde3b88bf696c7167c5b1523d812648f2abfc41907f155f621f85d30ae155ee19a95798706443496c5577803a04aaabac6d3054e44b2ab9c5c122b155c6269846e8ebb0cd43ae878ca2d31de48b452238702488aab7c7710f4955b61148b4aa9eb10e4a7a556b8e864212ab4c4ef2109559e1268ff4aacb11c48e85563883e00ec02380e1215d49c6929865724e1434e0a190d2aac31fc4087555f8d8a1c7c26987beaabb0ac48ff555b813a1efaaacc435098e1192aabc01d00f20452a97c709011d4e7e1c4939e96f31e7c5bc4189a9f20622a35c22f28d52d2e3ce8b4a8fdb1e743f653fd899a4ff2a1ec3812879179e06a85e6824b01ac09254eb8d8653aa959c7792a5d1d963b292b2aa031ddca8054e58d8a53928dcc7652371508e16a94228ecf1aec3b353858bfa4e12860c043218145063cf914080af07cc02b4b21960e2c841ef8af0aaab3aec0b88df6aaa71bac15783a8a9bb1df4a6e5551898e1282596c59d0b3e2cb2aa7c59f0b3a2e8aaa6c5c724f5552e2c38c56a67f199431753218cae492499091d8896b197c9ad933f09694da6368865b26d112d636a84b50df921a62158868a6d34da48ec554984360d22a98c7832a61551e1578ff6aa8b0e9c1e855438a863052aa0c6e9094954fea9c8b9ca1971e7430486f1219553ae37294eaaa7b1c7c9acc4650ca64d62a9dcb85210e2e3a956c6e9255954e630186b90f321b8410d88a0a6b71d649ad55378dee4aea9cfc88d20f64e7a421c5bf18ad1a168c788f910861f3427585b10f5a1a142b355358dd60a4a946d28d021d54ce32d88deaa630fcc29d552f8dbe16ec3d6552b8dc254aaa96c221052554ae36f8af0aa4b4934a925529a10e549e2ce8b8aa553172495443cb8d9245141e58028aa4b02f42e08e8887970f2c23255238d8607063b581c0aa4321dc99c5513886a544a5fbc75b17ed4cae37294fe860b0b3418280f92655547e01d803508d9547647987acaa37008c0af526f88561bf4937847aa8af515c43f551999ca3ff4235551784365422992c22126490e7e215839ea4931d6c92455158ee245a28f5c6d323d5513e263944e8953023425455138dd2131c96191fb08c95446372878529fd543e27792faaa1b054c1c493b9224d542e05a82988fb71f6c9b555098dc610ac3e8454d8eb615343c781310315541e363825ca84f5054a138570a68341648509340aa0b0c9c0e788cea7031b7c9c048cf8cae233a936d2c724da4d7aa81c6c704bd540636c863ca403086435f9200a9ff1dd42a084e710fa2224289926f111d3a1e1c280bd1d0d53f606f80c6a9f7080c15d54f98ba220f2989c2d5262553de0589449012215da3edc69d0fb553ce3bf8752821b0434a7941c190a60702a48d4910f7153d627785d10af153ce1ff859d176153c63b8923aa9df00e401b8304a9771bd49b554b98ba648229b5c77f26d517561bd85d4a9231b9c3e2523b87024e723e3c0a3047518ae3728665247618aa164c2c9058e1f1c40681b2a86b1e8c3df4c4f8b7e313a9d2c6e9098e1c7a341c7950d054e763709126a587131ca5d9332a5730cd48b0cec5073531d636986b126712fde32f92970e6713fc3c546898f3a1bac86541c586fa1dc43ca81c48d071a0c39988cb231e23cc9a041c5866a0b145fb81c50d071a243414bf7866a0df4a4848db82b24b0c46d4b798dd645825a3c6bf2671021e04380d101492c4637593a489e314d429984f107ed2b6e10182b6821b04343df47b18f361bd48b0466f82ba056c89b45d586fe2b6a27dcfb30cdd062641e85d32739043608687a305fd04362cf8a351466065c0c48b47066a043427d8b7918ea17542ad8c5f0a823e7c9dd8eb88bab10e4373877f0ba906260cb859f0dce1e6c0c4855b18be150469c87b116f231d43f6822b16223eac1bf83531f6d1ec60cb8d390d8a1b9c3cd834506f6054c7db8fab1ea21edc3d883711f660e4c7e5815f0b7a01845fb876b1583131ca5c41898b3e28d451986e70efe06245bc8c75087217562e884ef0f7250d42bc41898efe1b9c63a85d109de1ee40a9837b0efe1e6c165839325722c4410d87c9076e210442190a1053a20a4404884915820e6c2ea833117ee02f4371818904ee469608d91a498eb0bec63a54b1a9620d9aa76c3590d555136263944ca9d7199438f54e98f020b4c29c838f23764dd2a73c37b06994cce36284c72665175626385d529715396263843508d1538e08d833121e953860a98f4685ff02743e2414585fe05141824ba5813a164c2c3859d1749537e1c89250a9bb1bb43255469854a51a2a6dc379066a11848e0533d86f24cf446354d9854a1b5c3804853807600e431941c18382214a7fcc8511ff1535e3c48faea9ab0dec1cd52a389ce4a8aa69d47103c24522a68c22b0dd60abc91491e50f3a0e3496e829102ba056c0f0913722924e92a67c1a304b9533626994cb8d8a532621c846aa98f02f4785423b8d7e49d414e8217047623a2a62c78b09fe184aa61c12909e60422a60c665077152fe33292a0a97310d437486c50942485c8fd94b908d152f63c39234a9774a1425254b9814e02a40625175827e45d2a5ac6a10ea552c6112837485a30b3c16854ab9e3a1d4a397c6890e5e0d22a53c43f0ae9) (ReplayFast.packedGroup 6 0x10fc84193fd20d22b3ca24925701be0f5c0518dee8b6b144c2168bc70d7231241a88b810a2e2c9437093a30f2a180c3bc85bf258a23d4450842b1806163ca198c90885b0d445c08b610ed61ce4362842d20e6544a216cc030a2e2c949d185c121be0d445c08517164a2d8439c842d0eee32843729413053a2b3a216c5c10a2e2c9405e835117021b849d192c50fa623d40a7882928f623b456743518a2e2c941a88c6f0ef2054c21687d3180510b639d842d190a3124842842f8b263242216c58718910d469d18517085a2c9462481530b0e32149a590871922300c2d787d321521cb41a88806885b145c5928c4914ce298c28982dd0eaa2f1c2c18c850b6a300c41b86e10f2a180c3bc84e70b7e4b1485288f511e6228ca9c88cb0eca46e4217842d03f20b2243fd2c10b7e20de8438c6e8b6b10ac2e0953911ea4b020f6c819102a07b228bc87f1806170441b8b8107122d8428b8c490e7216d46428689159e424c8c788f922b121fe39b87390a2e4adc56788371702424c5b08517098e144c39b8739256e2b3c35d84350d8a20dc5c087551082228c9ac918f11f20e241dc91511941145e41b93a318922d84289876b0e721cdc5e383c124b24ea460185170b7216fc2d78c8518de324421f93fd20d22c44a1283d7159e028c1b88e188a2f144c62493a3178e49649d48c03106e2e045b087390e6e160c642843f16222b3c28b8ca10eee1b6485245178a2631245e3851711462d1a28bc51318924e8c5e392592752300c21f883717021cec420887f0332456c1ec8c6f29ce1de4273814f0a2e15e429f85c519214ea635c87950c061b7c21585c10fa2228444e88f523721eb432987770772328292cd259106f31249d48836a8672f1c5b0873b0e7241cc21f8acf014617149fe9433284a3892a19c43f0b8a4ff42bc942506aa387a9d4c22b16c21bac62487390fda4ea29d1cc4927464ea62c38c84a74708546248a6514d22d8439c93a317020e0c9d48acf0d8e41cc940947b06d25344601814f164a1f4c3bb8ca10dca1fb463353a9842a085c59286eb0fda20da9d1cb6104362c9410c8acf0e72312434488378b3a2f1a409c813106d498ea2b8518a4b30df45c051898a7e31ba5b0cb6111b71e8c3de45578dde1dac39d87350b924d7c1f9855724c516d62da88da986b1b4c3d54b61986a16643de8b61186a1cec17f8c2b2a9a163460f517387261e5a5b0cb61186b0bfc6244b6196c230c62d08b9a97a34ad42e387c496c32d8404e859b175d2d862f087c4968f49648dc4a4baab6312a289c76b0a26292c61a451394961dac5a38c190b1a144a5a3ca4b0ed61cd48c48b6118622d1c57c85130eaa0dfc9d18c39071e4034a5c8aa717a249d410b829d22e623a29d1ca4b0ed62d1c57c85130eaa1dc43709338a313054c525876b0a262d1c57c8c310f931f248c491be98631dac52585130d6230cc5a38af90e764ea4470943316c24e8c6188c38a7470de435e8b950ee248ec478907911de053c84a93a2a8671dac52585130d7e2a9c35e8b950d6230cc5a38af90e721cdc8069281044a51ec61c83771d96053c3b887d317a14ea635f8aa720b250cc5b0900d29e230e29d1c157183149b63dd82fa968f292c3b58b4718720e4c2898c0d18631eec2cc8c248c77239c44488e9115a1dcc3aa873d0e6a18ec35a878c981b1e5c3e24b478ee21dac2898a4b0eaa1ce45a38b6106fa49b460c93a3237e454c99c88e118621b7c82c819917a251441f98c0ca7471ac435e86bf18662e543448aa6a6071bac3f6526d94961dac5a3939f16c12d1e3b8876b0a26292c3aa8c9b20d630c41b486d9154e0e0c5a351818b22043283dc7550e7649b264ec43f0af1326e1c6906b05e22c8a5e0cbc10f51319e1ae918127f206f48a44b238e7a1cd45914bf9a5a64e8c0cc4bb9808a010ca804b7b813a043258dc6c516f1292e2cf8512948f17843df45138ed6326c61b85130b26043232ec73b2af9193e45d829d275114563aa873510fa222428a94e30f1d15362a6923a8a271dac61b85130b0e31e22a6d07b0f91144e39d90850ed6144c5bd9583193a0e240a98c9b186e1dc45238a4b0e7a1cd45fc86df0b8242943d688f511e623dc47c88ad11122024428864f16361534abc839d031a062c198833901a6046c543832b192e073c844863b0cba1f92327c76b1936560c64e87710a262dec1c481530fa5144e3b58c370b0e31e4289873b24f616745dc45138b461dacac18c9d193630dc39e873507064b6447b88090a262c6c96e838d20d6053c17893030315144e1c185a325b223cc444887d0ee2161c63c85c30b8a319c5fc84e70a82144c44787d30c9e053c46e947b1589560e3b59583186d193e0e783d90ca618dc3278c96a7bb171493d4bf791ea23cc451888917ed30ee6198c430cae30ea8e6c3e927b91ee66228c490cbe30da3dac8e9112e21623cbd5850e6a52943dd87a30ed602749e18c4518922f546108c370daa10c43cb86030d5e197c2db81550f72172c60a8775239a1ed42b38c3f1122225c45086ff28d2085414d91d516011ee66228c49186e197c3f387b90ce21bd481c837f16014f0eac284970e6a52943b587550b1a307460f8bcd18321ac436a865f222a23a445188970c261bfc37e885922760ed414d84ad15ea2a8c23786f52785561639d87350b8e))) (q (q (ReplayFast.packedGroup 6 0x53c2a0888f1176227464c868915950f5e12d887f03220434244885d06fa1dc4289876b0a2a186435a821d0cd231a42e1934b203e2efc17883c12372404c816878907ae107c81a46b584b61dc4334884518fd19a6444911f04b6144c39e8735119e1ad4929461984b61dc428a81910912222430c821d04b6144c3b8887f032204341be876b108a054c334468d8b9241ea334c34521362c1c586934b0b862b947b583c129520f54816461984b61dc43aa873d2881145612d837d0d0e4b64276c8f120f2462a244c37d11e64b62163c43f27f9087612d854109ce14520c8c25b0ee2144c0c88271032213b410e4271a3fe238482c868c843b096c28986b70ee21d5439e91ff26f6239c47086d90dc2222482c8b6317822b620c8c4ed16d2064412d8389155e1dc43d488f120f2424a0c8c4ed16d20e2412d89eb13de1dc4289876b05ba1d5411a8191188a1ee4a8a86af113a4cbc98088bd11ea23c409c840f03f6036c45190790faa185440a821d11720b1c1a4419184b613b45b4887f185a1dc4289876b0d8e064458092c511e622241388619187e195c12d87710f461d5439e8735091118663b5851304b621fc61684ed16d21b1c0c88b0104e21dc496288f311121cd47d186530ee21e8c3aa873d09130e54244878c84e31dc496288f5115a086c1c481cf119e235c1388c3f016a02f414d86e517aa133438f916b094a10a421a953e8323096c2768b6907121dc4289819103ce186461f911f0db254720c8c22104b613b45b482af0e6e1ce458886eb0d8e0e243b887550e7a1cd414980b5245e1c7c96c865311e623dc44488090f1a0cc4195811b02a6064230cc1cf03ce233c61f44ed9196144c12d8669044a0da4940837711ba311443f876504b61dc494083770f5223c48a688f3111223d445186c728f6053c1b48225185a144c3aa87390e6e11242698ecb17aa23b49fd81ad0c3219fc52394130e3e308432985670f161e3430b84eb09da04e41e14a478d3a1b942328c3f076a195c30b4619a7f606b426986c7280e1a74a36861891db0abc3e98b008ecb19a4465851304b608941b4928106ee237462286c728f627c44f6887f185a1d9461f86e518ce125a46ed5150da64b2447a86cd28062e72334c8cb04b61dac5578669188a1ee4a8a86d326e623d2334c8cb10fe30b43b28669187d1d963b288f7101223cc44488f5115a20a4533466991962abc3b288f3111223d44568829114627ac4f781ed148e2c020f6c38304b6144c35d877105ba1d5439a86e1042e237447681cf016e3e8c329866b0cd21e343c58ca30c2a07b409c833908161f52533c25b0a26291c580943d188a0e0c4f889ed0ee21cf439c87370e6a195c4679253039e0cc4195811b14ce2abca3d82250d8e0b940a780ff255a064405e8bd494cf1b841c186030d76419c10b829d085223b494f80b517aa1ba4266913c948f096c289873d0e6a41ac64d838d05e2541461f48cd8da61b8457e48cb8eca23c43e591ff0a2522763b8951526164d6a448c3d922d921fe3d18a468f9f1dc4ac08b7f0dca53fc326864b07722dc40e783d915ba4b1c8b68b5a8ecb4df412d468d86fa1ea22dac37d0d190d462d792c084b7096c1a88a468a2f10a42bc44c78b3e30c212dc51304b61d9428b825b098e16d42c28b668b6b145c2da85b90f9d20de1f9953124f24a2c094843c8f9f096c2da917f0a2e4b042c28aff193630f228bc517183e167c12d451784b6131c28b859f16cd145e28b85a104b5145e12d85170b3e2e6a28bc25b0a26145c3b2c8f10f9647fa28bcb610d8a1ce421c8b790e76096c2da85130d6e1d5428b8b0f070248ec37091530ef21eac6468c5d0b461b9484390ff221254945fa4517a4f60e0c28b45b586a2312c04e8c928b1f2cfca2744c786a2096c263858f0b6a312c2c28c868b6b096c28986b70eaa0df46a891ff11c24164850868d0b4616d49cf8b0a8d1b1eac3d486871b2116d62da939f183d16d612d851323fe238482c85850b6a4bdc5f645b596c21bac12d851323fe23a4451837d0d6e1d548a987390e6e16d41dc915b0ca6166c309868d0eca1b147ed47658b0a2ea2346c73d25a62c8c5fc813b05e240742818ee08b6b4e7c63e458f898e0d44649939f18e5131e12d83510a261cec2638c9318560df4a17814f0b3642545d744c784b6144c263837d02a650ba28bc5a30b8a170c8b2915917c1131e1a8809d189510bea4a8518885b167c615435184b6167c1a8825b0b3230aa1a8c7bb16c10bd674392f31f6d09de560944e84b7096c6538c4916c21eec217425b8a2e2c941c0825b0b1e2b3a12dc517164a131c60180bd16c231249d1842d190a16e42c18bc70d8a0d445c086e10e7a1cd4112947b06d2053c8af94a11122225414d88291016096c13b819105ea46922c7c4c7180610b46428517164a1e5428986030d761a32263cb61189210b464285b90b062f1c36283511702145c59287390dd210d42638b3f159e119426384350dd21b14289876b0eaa1ce439b83b523f6129455a871f0ca64b049038ca2885b144c2168bc718920d445c0851727462d843b587390b6a31bc2c78bc70d722c943ca86030eca227482c950910fe300a3b2cbc70d722c9437087951892180c8dc86530eca300c21587cf0b8222840e788f520a22334650476598922f1c64883c120e6) (ReplayFast.packedGroup 6 0x145c38f846903ce4e341208ada8a2f141c0c884d30a2e16646174517a302096a283c7bf0322139e04e8c4c896b0644aad421d83220874aad8b9e843b096c25a821d05eb04340c8809c843b12d45c9851305ea1adc12d821d1722171c3f387bb1732197c8df88e9112e21641c98ae0843b12d45c987350dda468428388e109ce08741bb879689cf26242d185b30b6e2e3c2738b848a0f144c8ff82f4843b08745a8851305ea1adc3aa90a11116056482f868b0ace1cc493344b58bc215f4283853d043a2d4412d82f50a261adc37687550a962e3c3ba85430a2e174c5c284b517320dec8df87cb10962264469839d0bd61e2c14d84ad0ca63fdc1dc8a8b053a2b8228bc25b0a0e1cec10e8b510a260bd435b86030a2e55f45c2454b8e76141c10e8b510a260bd435b825b0c0617448438b850a2f1e4c8df88e1107a2b843e4821b0dc6053c28b87d08a7b169c2d585ad2a762e42283c59105eb064412d873b173a027408681d705ea0e4c2bd8bab0a0e1edc572957d171602f428a9417252a032c73245159f964bcc74845078b5616b428a42f584b62e740c8809d021a0bd42bd8baa85eb096c5ce8735032208745a9809d03ae1bb439e94b926d62e2c2ad944506f60bd457243eda5e63a1a10ec191043a2e7412d859316f5087624b8191043a0e3cac29306843b167c5cf41918a0e1cec0c885a307da170412d821d0b5e043493d90852a52489a28acb8b210e2e8a1f6c1910b7206442d1825b0ee2144c3aa873b0e6a141c9108a21144a16fc2e0838318ae2fbc27383ed18fd141e2cf821c89cf1cec2ab84cd106d122632b934487bb0ddc31d43178d6e197c8ff82fd8da61dc447488e711c2225c44490590dfe1e341cb93a68593197c418421da86a087416483170a260bf435b825b03221dc43aa91ff11ce2384444905924762bd42d88af30d1a2bec8a983770cd10b2618b851305fa1adc12d87710eaa0b242e08190862f064418b821d0b7217045e6421d85fa08740c885bf0b821684a9d431787060c5c0c885a304b61dc428987550e761cd41eb915b07ba0fb632b88c322a20f644798531111249aa1eec5b918350f5e2dc85bf18110c5e39d908485fb064439d85b90b8230848428bd4843b06442d1873b24f608742dc8c2084e31ba4250421d8322168c39d927b04b61dc428987550d6e09c41be821d26721b4c36f933505fa16e45e642fd8ed61ce439b92b7289d09c60c885a30e7649ec39c827107060bf436986df266a1b142dc8b5d179a10d45bc42718322168c3b5873904e20e0c17e42718dbe1b841388ae685fb144c35b825b0ee21d5499c42c995ce1b841c0933884e31b3c37088cd0b1e2b6210ec5a306fa480c99c915315ea1b7c4668afb0b622b9c9bf8af283db1dc413841d78a9204320c8c8cb03ae096c43f8191021a1dc4289873b07ae07b45bf83dd190216748428bc317fe4d2c84a8383270231ac0a788f3043a1f4c97241ed9196096c43f8191021a1dc418b81ed22fe1e942c386df0e760b2464d8c7f210a2ff2164c6e12a56421458641ed91e6222447a88ad11460c5c465825b03221dc428987550e7a1cec39a83dd0b3a07b432b82c924a6233c3c594c50662073c27f86bb0656185c22b81ad05fa0da41aa8abd212a2a5a0f6c1910b3a0f7418b88f3111223d441488a31196096c43f810d0ee21cd41f68bab1446287c63f838319364cac5868c5703da4aa455e8bef09ce51ea1f6c73b04b621fc0c8810d210a167443e831711961dc439a838307da122410e925d071a4cac5df8bfd16424254273c14f0fa5122612d87710e762e8c5f18c69212a326c0a787d3160d0fb639d908504b61dc49a5935317162efc0a78c9b0fa62b921eec58703210c5e46581d703220f745a994b31196075c12d887f032204343b885130e761cd4842934b16b62dc436f93810a82139c18b88f326562df21eec8cb03ae144c12d819107ae21fc08687710e761cd42c18b73210a2d6c9c088f511e6228c92491b90ca61f3a1ebcbf72a290ef635b87710cae45fc47a88f311462224a62434d87da1282164d17f0cd223ca10fc6e520a2192c0e7889083af096c3b8851304e2075c12d8771032212243d1834507ae0e54164885d0a260ee4329888906fa0b743aa92d90f1a23c419c914d20f2054c1a6834b0d021a2c39886130ace00cc1de8a23043d075e12d877103221cec43f810d091221f43d1834507ae0e54164819907b2497442e85130772194c8dc81e704ca22241be87550e7a4b643c6878b11e20cc419c833b0a9641e454381d71746432c84a9237156d075e3d1934b024e14b442789a5134e268c0268635178619ac8de90bf019e1f543eb881910e6075c2618fe685931e8c1a283d7072a145412d81910e7621fc086848911121d543b885130cae1e2c29e911f119e494c0f886d90c720f64447885d24922ee41be87a911e241e439a82c90a0e14c42e488cf24a607c436c86570ee218e45dc82dd111a287c5f783dd0c2b054c10fd4e71176087c1a54507911a315a164c3d90a26096c32b82dd0eaa1cec35a8ba3140a4254283814f17c6539c45d834b07ba087e340821f0592185235ac73b0e6a4cb228ac7a3068a0f5c1ca81910a2a18662ce8bbe8a2b096c3b8837d0f5223c483c888d18fe1cec43f8191021a122444485130ed61ce49a5909518d2)) (q (ReplayFast.packedGroup 6 0x4baa42ec1cf2a15216616981e725ba4b4c888832704eb04fc968426f84ea1a1c137484f84320e1c422c6e10ed520d6652859f188520c61aa8328902f1bcc2554815886a5172403c42d19211f4620b83f88f5b1de42df87ac8f9f1c9c88a46698ef619a23e3c1910f3a1a8422294aa8f731e74a5a85788f4f079467e41c189ea13dc34a81c08d0b0df42d8877909d6055c2b3868516991e8607082be8f2f182430386768f1708641be876b8f421dac39388168ed7449c39087a08ca31a041a4464d8f9a23dc44a918f0b690eb6328864d075a4e3a39bc2d9045e0d9a047c08f01551cae370909d0a0e2124390931c8e4b05d422b8f068db708dc65846698db6447232ec26720c918ee08b93d725e918e61b4947b059a226c9f592468bbb023401443bb86d20eea2c7c79d1db1144e435848089731cc4395872506fa21dca9085dd22290a3e24d828e87db064401c8037060505160c881448383111421c81c08777064416694ef0b1d0bd6773850520450bc67db8e6303023c4213bce6308ea3f0212dc4352aa1087611283692161064612d819105ea164c0c8c3ed04ee16641dd82f1182e096c13b82f10e6a06445e7821d15ee144c8ff88e9115a1cf41c994f9288a302c613865711bd0876178821d16be144c3c5827687770bc428982770d6e064412d873b09720eec60b85d3087e15e431c814f0f922bda1ddc191077612e412d82770c72144c3aa837b23fe239c475888910a20e6c198839328622c8c604863b183518e60c887350c710eee13b84b90a260eec3c58af48973064410e873b097118ee32b87648c730e4ca5c46158daa4dba1ddc65d03210bc628982770d6e08740c8825b05e21eec5b283bb237d0bc61f6825b04ee144c35b8191237e0eec30a825b032209dc1f685130d6e46fc47083bb0c720bc4301873b2a9a1eec5cc866b15f918e6a3386158f7630721ddc8e9112e0fb412d827705e2144c35b81910e7650dc164861507762bd230ad54d0b8e12221ddc25b04ee23a444b85130cbe1adc17886d50dfe0a6c89d83ed03222a8c1c982210c76475460d43398f762d92178c3ed03221cec17883390f7655f460e43398f762f4a178c51304ee1adc12d91bf11d2225c1f68191286e0bc45e6946715cd0bc612d851304ee1adc31c91bf11d2228c94b8033112e50dc32f88eb10a2238485083ed03220b743aa873b0e6a52941bb82f115ea2504aa6833915c10bc6178819086730eec1cd83390c2918e61f6821d03221cec5aa84b9aafa2d7225ac5cb1079122641e8ae087db163413bc27703221eec1f68b01043a2da4289876b188a1ee4357933d28d10fb60c8917304ed0bc62e6883c84ef0644178848903220fb45ea873b2afa0bc413283ed17aa1dac3e282770af90fb6178821d16d2064412d851307da122641e8b0087db30b42d684710f32099410d80bd0dc612245ce84b5182a0fb461094f5249a065c73243ed870a16b41f644b58a12150c2ad85148913180c35c886924350fb60ac84312152201c8a690790ace1cc48cb42f185e230842c08c2c85e3096c616821d16d2064428987550ba617445ea855b182a0dec2a182f1187e1edc5ea821d16d21cf439a8fb7288a0fb458042f18eea0f7c36d8488843b064412d8739043a12d425c89ed13e231143dd8197185a18e42e8855b182a150c3db8fb706fe2c047d590cd05e21c4c7c846398972064425a93831889185e1ae9386897312d410e81910eaa1cf439c8735071e4034a5c86172922174431c86e70972537c96d822b05e215b41948b7925a21c4c03c906c8973065c25c859915ed12e62ad837f1f6e141c25c8aa48c73166461446178322403425a821d0eaa1cec39a954d0b8e1eec95a8afd17321f1c555458f8c2e51ea25ac735043a064437c8bd104b6144c32f86af0b1e12d4580458f83221be41c793c30f89141e93a915721390876283821d0c72163c17d8599182d18e62c68c1c8b1f1eec0c8450783220874622926d1841087612d85130d5e197c10e84b5a8d20a9486488c6843b087437c819116020e44606421d84b6144c32f81910e6a163435786f915ea0e4495a87c5250217348ff8aa3179a23a415386d5261d064625a8191189a144c8ff88eb10a218e4558873716d60874623837b295908760c884b50a0e2e7c2c78c23043a1d54626851323fe1adc47488a30cd2184a39bc191096a18e45588513189a47fc47588510e6e458c5814737832212d431c8ab1043a096c626851323fe23a4451914b035a225c2838b9f13ea27cc39e87390e6e1cd48358c9b25ba20d41c6822b05e23104194934f0c7603fc62386cf228a35623c5d43923fd18e60c884b50a0e2e7c10e875504b6313428991ff0d6e23a44518613076a225c39c858f18461e2c58194370c72311a3c5c6890f7918561bd86148ecb1dd48cc42c98daa0b22346c6c70f4d19ae3cc9516834b06941194669876a18e62a587be8c6b0cc41cd454b8d8a134c120c43908c90876289825b0cae06442a58241043a141e2d085068c2f319c9404241832209042c785ebaab6308a2c7c58d0a0d155e35484648483096c28981910cae09042a5c4b518810906289850704b6197c32981910e6a090432586e50a7b167c623424184b6144c32f8191048212d462345178eea4972120c76b23f610e432987370e6a1b143728fa30c92) (q (ReplayFast.packedGroup 6 0x182438d92148397115c66f4001816a03f434c86a10e9a181c3048001170e34345f1845f1a6a15dc0b68cdf276e34e42f48bf9094a34c423a817d1a7605ec0aa8b6517ce2fa45f5813b0b96072c5f78bff8d6e1d7c8a94bf9816a1a64350860922064644253852d16c92f8e686816f19612e1e07e83d5970e0f525d7c5f524392e1e07e80e528c24f122c5c58b171616345c3458b8b1616845f7445f8c0e182c20e845e800302d407e86990d4218240008bf9011a15442539103175e1d045fc86590e9a182407e86990d4202d40468551094e440c29d8be30c1203f488193b717e52f8e34c86a1016a129c3a6857117b216345f14bf981fa0f561ea93c4975f2ebc6c784751b0d2fce9d78bf30a16143467f4bf39b0a14446824b21827a4b4232cc04901fe1772000c0fd27aa4c1407e93b7016a03f434c86a10c0e00048fd84a4800334d469c840f17e6337c09b8bf901aa03f43a0874d0c0e18248818d3108ea2ffc2ee80ff0a6e33cc2878bdb17ba2c8469f865900012ffe5f98bfd99be05c46584bf397e603f25fccd351a7202d434c86a1009201345fb8cf3094a47146984bf381f24f140408112975f11dc23c8d8281fb2fcc07e85ff1a5d03f669786910d4211945d78ce701fa125a5fbc7410e9a0124026853697eb011c9524bf3832e34ba5e2c2dd214d2f0e0a1921c96c7011c5b14bc18c12182c3e84baf9a5e065c0b88cb901ca1a8434885ff08ca2eba2eec60d0c1600d42ee4893840609f44494bb984fe495a5d7c16d02e2345c9948cb8975b03948624ab581be4312409c213156906ce19e8813036512fe3a78739159e0c0425f4bab8bfe065a5d4c24d05712e4e128928483a307c40e84b91a11e45425c4c6570caa20d25c0c04700960a625bfc6ff225e445a5bec6a10d224e34234941b01552dde03f819296e3037c14b4b6599e605d46654b63806e1834305809301f200a259fcd470a063382591ccb9197e140c6554b07a78e337a568c2ef27752b1e5aa8d3e94fb2cfc6b248d5a83642b2418c33513ad072e0e5880589ce1efa3dcc07d09a202b20e5c1cb0662181c304955b1872310462591ff24aa494a36dccb11a4608dc68e42b3829251e20e5cb630e821d34351874f0c0e1a4439c81cb160e0acc6938d3f106209741b88d251a460e5c36d8d2b158e2b441aa838d23fe23546868b2314fa238408d81551a3e09ac4028abf031e168c3dc4831960e072c6938b65006a46cc3a0874f0c1a182c39c93ab011a0c0c014836f01fe20c25b2c2b316ca1ef25b5cc77013a308a5b2c6990d421d3430386910aee2d9463d8c890d6e1d7c8ff85a10b3223a45d68c771146134ca9e4b658b1a118c62646db8db634725a3c20703d123563a0874f0c12183419488d5071a07a41038d3e85672d8c3de8b6516b22c1c0e587bd0e821d3c5b5824d168e0c9c159836906aa429c8fb4b6f884e1e5a159c7bd16d6072c1594b6b96b2072c3a7873928fe0dd25b2c7191ae92c1e5838b59027a51e25a6c29307292c1e0e587bd0d321a843a686070c122d940cb8b4d0bfa17fc2fb82070ae245ac33b8b07094210844238d431b2a35a46c78d6f1afe361c09c84ff03f6113406d926096cb1d3c3a0832b027a1ef43df8b4d03260ad603e807b0f2d072e5b187bd039612fc9e48b6e83971ef43a786070c1a1ce45b5830116ca08240e582b5052e349a5b2cb6b16c61ef46ba820d16ca349a5b7c7bf169a34fa5b5cb6305f21d3c30387392ab631348838c3896cb065c5a694630f2d2d3634c86910bfe1c7a22fc45f07a10ace3a0874f055e0acc1268893169a0c9a5b1c60716c6556c61c4b638c12556c620865718952d868f391fe96b31d043a786090c1a0ca413d88d496ab4f4468e4b4d8d461a44984825c968f1a8c348825d055e0acc4494b3f99c6140c6ad4b23840e224a590c6070c1650ea587c0e5052d2c1e3a0874d0bee17f42984acf8c0e1834124820903952b2e69f91df1a452b062fe921887ab1a8430386910c16107423583d4956f03fc9ef4a9f953e201a55ac4250f2d2abe375922a953f04346174a678846469a523d17f22725402512c59905f6164c6104a23821a201a502c6bf237d0d86a58836093e3009c0f283f6934f0dd483549a3821a27524a0c29d054e252a476d313212d237639a873b118d235e26284a2857b13bc15e48cf8efe13bc4634817887e205a466c6f3086a12aa465c6e9009a011c21a9170917b1b7cab748bb88ea3d3245cc06b00de158a44ec06b00de158217ec6b10eae0bf48df4891854a2a7ca6c41b79bfa38841868e14821f043c00581b68e570e04395453d912214f445c889d0b7e31aa44ec89d117322e462388bb191e4d2c5e248bb8b5a421c60048b9917617049a584ef210a2f4c2ce8b888a7b224429e88bd1171231e024804d0a7522f62e0859f210e2f4a45dc5af1852043441a48b9912214f42df859f182122766238c6d0b560274647489b898a11ba44ac6cd22dd224644a889116ee16ac2d68b6f210e2d62448c891112b0e3c44a4899a26e1e740c8875309ea4d8401448958fb622542d685bd18b61e8c04e8c10912b226444a85ab17bd226644c85a326ce2fca44cc8950f4602745e948958b464d9a448c7a3013a2d92446c27921691f4e1c587d290ff1aa434b951e90ef039c0778b1290d708c489a486981fe) (ReplayFast.packedGroup 6 0x1d3405087410d422b2c7fe8d311a7615c429d85110b1a30221e1d5671a4d0bde06783c28143033c05082f71a6a0f0e06a80db1996348c5dc888685ef002c06780a10aa600041da874f0c0e1ce417b80f919be141461b8d2704a22b1c409830327622d0217bc6090bba0164037804b009a29746658d4901a6117c69140a18016343405081d580b22d92050c0a11a1a002c00083b50d421d342bb82f7078607549e68ac68787000469c84bf09fe2f0460a850f1a610bde00e80cf215a07ae1288d2683ab181c63c85810aca322c2f68d3a8143002c3a6874f0c0e183402ecd3501aa036c6658d23011601649429289021208d402e8d1d1126347c0d0805b019e0b7456792aa80bb4eec5ac4059806a18343058bf480170bdc06b83c307c2124425f8bc10016357467b80d71aca143c69180cf27de035c0688ccf019e00041da8ce314fa05ac0508d11281611c491f400b96b20f0c17b80d1019e002c44990ab1995002e5ac849115920f8425f8bc10786016402e805b019e00042f890ab1a72347c6a48d31074a143c1f281eb10ca002c0ea45f196b20f0c06790ab19e512fe3a0874d0be214da24dc0010c0e2cfc28181d719de33743088c6489230f0c17b80d701b2033c69a8d6121562d621f0c2f707c2036469a80d7270a35821f0c3c3019e486421183c305ee035c06880cf1996348c1f084910e3a13821f0cacb1592224c6a48d3f1a62011c6798423019e00041da87410e9a181c3048d3b0a76144463189ff16aa42bc10484bf028e299a1e1c2f701ae034406c8001076a1a8434886090786126c1f085fb178217b46798ccb1a4634c469d8ac91126144422a8d4908da2e821f0c0d907c1126e1f087410e9a17ec2f68ccb159614ea1f0c5fd1a690f0e17b80d90e821d341e185370a6a172442a85f71a690f0e17b80d701a200041e1849b10be220c3a38cf30bea2fcc1f048838002182469c8cd71aca17d4564889317e6340c22a8ba090bf00041da88578d421a4423647478bc2035c068805900ba000430386090bfe332c6918d311592224c1d2850f1a920f945d08c6310be0f04441854e89370f0c17b80d900020ed4350869108d234046c18d8b0a1e362c00083e188aa13fc5c743c385ee034406c80010c12182c5e0862707fa340466a8d8b1b26126c6c7850d02f234645b18ced0a06303a17bccb105ee32ec1e18747197a03541f08ca88e8f17ec3a343e1995a0bdc65d83c307c232c42fe8001076a330465687410e9a18243058cbf0a6a14343138cc302f232bc5b18b23181d0f8665880cf0bea32f406a8ca927fe0f846574747978217c620b93ca87870bdc65d86090c160f0c6608747178217c41fe474785ee32ec1e18cc119d232c4304860b22ba0fdc9e585f1893632f406a8ca887c3033c0bb8175196e32a4565849b197a032c06d827f19690f0e17b8cbb1962033c3a0874d0b460f0c90c853487871d043a787470c121ce48ae83ae85ef32b417b8cab01e60f0c2f883e1030632a21f0c51100020e9402c805d019e48fc23883e110ae1ff409045f182f232ba1e1c2f700020e946568cb100b20ed46608baf197a036c65a8bc5170e17842f88b23197e113428783c2978b05245ac4b87970e32c25d7ccc1196217d40cb42f7995a32c417b85110a1e330465f85f11962050c5c3c0cf03350bde00083a5195a0bdc65e80d519522d8c6578b8702f233025c3ccb1028601640678001092a47cc65f42f79962050c0678b871952034c65a82f71592330c65483d90e821a64350874d0c0e18242d184790a7612ac5ed8bdd0caa1c745ef4b87996232b45b18caf02f22ebc6604acf9dee2032565c48d10ab182430588549593109422f4ac38c0e18346a692891a812ade30386090cbe196c51e48118a1e1f6236dc38317fd0fa6613865718490f563a0874f0c1218340f48289065103f66cb93f71b11000607e83d5000107e638e87c480af167caa54001800203f4303860b199650ec9ea8d3f159e34740fc8031008e00ec69a841107d24edc69c80571a462b2c5f580db156e20448258cf301ee44dc04586db0626347c5e292aa956f036c43993b71a7217a4261844908a65094658405787d234d4023803b0c1a182c55b80d91962022c01480f716b20fa4023860b0c1a00ec69a8ab701b232c4045802901ee33cc9db8d39159e34744498d1f0342038469f8411041e43c420a8d310a1e015a55bcacf11260fa468f80431a7e34d42088d1d03f200c455b87d51032347c69f81f90c0e47ec6a48d52956f4edc69c81331a950fa669f8d350822337c1f48cb101b22adc5618135026e3494ab18d3895872b3c68e88931a3e068469f81f9006247d44498d1f01c2024c8604ab787d234fc56786990d46181c348860915961c7c36d825d15862e2456443e999be0fa409b8bf887d3011c01d8cdf1a6a0fa406d8d2325fe09fc4438ab727c9221e44987410e9e0cba1f4d4251a7e2b3c68e81f9006234d42088b8720aa221c3eb887308924edc66f84110c0e182469c85e90a02130c1f48554970f181c0228b8697f34edc69c4beb9a4a34fc3c48bf8959f34fc5f58d2527aa4edc69c878917f22b3c6934bf98d321a44565871f10692fae9d982ed1a4d2fa610990f097cf01a40ce4be39b2611d46c442f785ee33025d7c143175d2e1e8fd8d308e3703b40c9445f8c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26921e1c39313ce25bc17d883d06f60f0a17dc331066a0bec4af43c392de27b44f38073006e00d403a83d50686064416583c3122247943e285f724210f0e3ab80390076086493a88e711c2222485083490e5a51043c689df0ca6195c1e143d5806e00d47088ed702d63d8217dc2cb07d90a1617d8284878718c44ec42fba5ba0e4417d83c313ce0e4441e878110b2277c3b982d300e6019c0098011002e00ec03a8329065e0cc41a181cf201a24444f686bf0eae445443a88e713c62224929878d13b2194c953952287871e0416992dd107a0e440398071006e004400b803900ea01dc17d8329068606441e185d30ba2171c2b58bd1018e0fd42b090ab17e22abc38c849b1a710f0e96e80130022058217dc0730026004496894bb02c10a164f9859f14dd07ae53589f300e601d44b5834328de0cd40398071006e064c757404f807200ec364804e82d324b42d48916809f19e4317403d809e00f404285a3107a05a40f5828505f64d2c2ce89850b8226aa17dc2fb0b8216f450542fb939616fc4d942f78f0e0644165858e850b0a142ce8168850b00f4042804f02d207ac15e85a3107a26ac2df828513190af601a803b11350a16843804e83d707ac2d78a2283d7168c41e81eb146e16ac8438a0a82d300f404285a3107a27cc01e808502d216bc4ea41eb83d617042d789ba83d7272c2d68a3682d300f404285a3107a05a44f985c1135d05a62d1883d007a021402789f30b7e55a44e7404f807a0214a0e941b03d605a40278285006e00ec2d1883d0b7226044f9815906f63d9c2828ea0850b168c41e8a29050a0d141c48169032652da142c97303d7058496e41d587120b14a90404f807a02142d1883d06ee013c51485bf0b8216bc4fb89b7141e456c50a87770db2288489388f10f96286c3ab9063222e26448fc8a1683a3064416594ee809f00f404285b90b4620f42d38a37013a27ca01ec5a3107a011c026804f007a2734851843f086a28b44d6858313e900f62d1883d009e00f2029c04b008e1aa434e8298809f013c02981a18b7e17044da4053809a01242d187870a7613bc2dc85c11371013e02681990096011c02485a30dee428c21f84351fd248a434a829905360ddc02787870a7649dc2d188dd009a011c25185b90b5e28442669121143228749978a12809f16fc2dc89f8807b013402485a30b6e16f451682bd14190016021803f0fd23c6c72381eb000a00f46e7805303421b1436490ed009e3c6479e81d11e3e08dc491891b03aa184479d845d1e6d074607094fa834307ac3f481a10d860a140e88f3b00863c6c02981eb03421b0c8768f19007a373c227890b132608dc3088f1f0e1e3cf20e8c0431e36014c0f581a10d8643b478c803d1b9e1fa420b87150e1a551478f8f3d1e6e08dc308891a834300fc72387e903423cec07181d08343068479e81d505ed06860d08053007a373c00281eb007e391c0218f1b040e187430f8f371e32113c48582371e3e038415d42f780a600f46e78923014626720d0c053007a373c0218f1b0fd243b40278f191e7a0754520899d0c220f0caa28f3680a700f46e781eb00863c6c3f486cd0d8e1b2c0278f3d00a6105c1e18f3b03aa2672029c1eb0d961b1c366803f1c8e1fa4aa28f3700a63cec07181a080a71fa40218f1b03d61b1c365804f1e7a1b3401e8dcf03aa113c4ce403d800a07ac01f8e4700863c6c3f48d6b091a3cec01e86cd04aa1b1c3658f19009e3cf40ea82f71481013e103841b0c8e19d201ec03f250a391a002c03f1c8e00146e780dd0079001600282351e5600fc72380431e360a24799827d1e3e08dc78c939905da0e5c791403d800a08d401f881d1c8d001679581eb007e391c0028dcf01ba022c12b82fb015d00160218f1b03ba079c41e803f1c8e0a24799827d1e3e09943f48005009e014c01e83971e263c8c06f814907aa021485f841707863cf479d80a503aa4d1a1eac043008a23f452388fa8787105c20a8f3b089e3cda17dc0431e36079c41e81eb008a1b344978a47123d0bde30882859e6e1054aa241eb807e391c0f580df1e2507ae01f8e4700863c6c3f48d091a0e07ac142849d216907560ea86fb1e3d0a160648021003e025404b864921fa0fda0f5c03f1c8e010c78d87e91a12341c14290470502031a0eac6f900863c6c01f8e4704fa080c3d041d1882e068624684de81eb0e0c1bd8ade81434be40c8941880b3016481f84752079016623c84772075002e02c800b032e33ca02dc571092d002e02c8cf3001600041da86a10d2217fc68080d5198a1194a12405980b2016c2ff819700b1017651282fb0a3d016e00580cf00020ed4350874d0d2211949948577092d0166005874d0e9e181c306805900ba0164050800b019e1d343a781d50036007408490ad05ee348c0f583c3084a2fa4151800b0142016468681d50e9a1d3c08480cf003a42b417b8d2301a6332c0f58d1d00360f0c1ea8d1f03422b2c698823500b634940e88ef7103220343fd92ab01ea0b749ec43c380020ed456383c287ab109410390f107a90f0e3a686a10aee181c2cf858d18310bde00e80ab1a4d075600581d51a1901660058001076a181c304860d05ee34d41e185dd00b2012c0268ccb01a6348c9448ac9158e352451e43c380160f8466580d30786348a1f0c00105ee34d407c8cdf0a0a) (ReplayFast.packedGroup 6 0x23c20b4c1ed0df208ec0ea828f0f460c5c4899169226605a415e890e862f07b437c823b03aa0a3c18b891526960d4448b43178b724b02130c6cd006a00e401d826108d907561a3845f04760f740f686d3007a00ec49b88ff062e251c8e3894f12661dc40ea4317807a08ec1ee81ed062e253a22fc1ed0d621b4c01e8347126e08648f7876a87bb1d543b0875f009e2762147c03d00e200d401c80750d9a089415f825c847708ec1c085a107ba07b435886d3051e267a1eec7570ec2279a11dc03d04750d1e0f686b10da600f411e896f12f61d848f7828f8ee24ce211ec3870a3d08ee49c859b127d07b627e81ed0d7a167c01e803900760d1c11d853b047a1b0c317828f12be279c49f89110c66194c4ef90810ee21b841ee9338847b08ec1a381ed007a08f449988ff128e06c401e88ff006a00e422f423d868e167c488823b0b3e27640f680a323fe23a441181ed042e1af42cf823d0362257a11dc34703da1124033823b07a9019e03380130022005ca91423b8b3e00f449f82cd07da0cc40f6849b1232239405187210475126e1c082cd07da0cc42cf8b61053a24421a3c03700720d1c0c8849b06d2426224dc3470076471c0f686bd007a126c49b89770dc20e043af93390ee225ea24dc1ed0d7a167c01e91ef0a3e24fa1a3c1ed0d7a167c1a3849b0a7635442cf853b09361b841a381ed0d7a445499c88eb0ee221444bd86c7006a00e4112825d05363d7229dc76312bd126e2cf803d127d0d1e2cf834683db167c24d853b09fa07b41a3c03d070224fa0f6c1ed007200ec1a386b712be1d8c4ec862f051e279c32989df0ee24f4a1a3c95f0ec614fc41583468a7f1dc44f3453b8936167c27e8039007607b440f891103a20da429d86b713b114ee01e893f13b248144b7451f8436211224dc59f093606444c4804f13b21d7c01e893f053a0e049008b6112de0cc416683ec8937167c24d44fd8b3e278a24dc03d12be4204470905913ce53c449f43bd8d860a3a1a3c03d006a00ec9ce912712721b7ca72893c85f718d41f6428f807200ec99f41ed8d8a1b1c484404f807200ec3648632807b0bec24d804f068e0a3c3ab807300e200d401d807500ee00f427e83bd11c24164a8a88bd03da194c1dc8a51137e53942cd899683db013c1a3828f0ee213f4473888911d2228c24d875703da1ccc65144fd868e07b435f91bf051d126e0f6804f068e0a3c3ab87710f4601cc038807500ee49d447388e11112416401e951522fe4b6445e837706fa126c329878d066a147c3de86c309f9147e4bb8a3b07ca26f227ec0390076530440f8964893700e401d83b914a228ec248c6c30c5d07b61a3828f009e126c0f682fd0ca6196c27e41ed8936013c1a3828f0eae1dc40398071007200ec03a80771242147c0f689190c5e207c32986651206247419a878d11a200f49ab41ed8a3e126c4908491009e0d1c147875700e601c4008807500ee00f40f68585077a24740f38905122a18248ee822b1696031a28fc49b124212441a386c50b36242227ec3b91239126e8f288db009d12461478347009e00e401d891123ca278c17e86530cbe402c4ec428f868e279c3b0804f00e601c403a80770922249c93a88e120b2428401e828f045616d44bd428f893620d4375804f068e279c3b08491124e49d4470905922fe2954304828f0b36267a147c7ed051d126e027834713ce1d84248892724ea238482c807300e201d403b86d326de194c1dc803d22fe2952248c34713ce1d848f288350d6244541a391e5106a1ac402786d3044201cc038807500ee23a4470889720b200f48bf8c3514aa0ddc8c34347809e1e8c248804f14ca27b411a834712fa07141ea8966868f13f44b382cd071a013c24d89a50f4600ec3df87bd0a960d1a27ec23505ba269a24dc59d05f7279c03a807300e201dc01e804f05f655e2248c92923ca1ef222fc3751bf11176020924487cb4b74169915b03ce1e1484843e182fa05d478943c39cca05e471e43478456004c008816106cd0a167a492e91e110626366825c809f013c4f9809d009e27cc2c98a36809f0a1402780130022057a027c2850786013c17f807300e201d403b91e50f76249c5328a31263e239c43e883d007a062452a8347138615ec50d94f914061dec29f836d87be444a1a3c5d3051f161450d404f850a013c1e187bb03ae268c03980770ac647943ad8037007200ec03a839303120db4362859112fa24a452d87990c0a1dcc14782cb103e0fb452486770662195c35d92710f1e0d1c77c428f80e601d4147436d83ae268c03980770ac600e401d807507c2296c4d2877326422924361881f051f0d0c1b68967066a403a0c4c393107a0ee40cc81e703121c6414743e18b22268a1eac37103a106261c9807100220ee40f387192721013e14283c300e601c401a803b00ea01dc0c48979107a0e4c3c0809d0ac6268c0eb83d514c216544cd804f0d92066442990c30e7a11a488890e087ab1e643ad8037007601d403b867b147e0ee43018a510ee6195c8ec8ef920820d1e7b8903711a613f41a388c883130a141e18b7b050a0f0c00b807500ee16441ea8679031215ec51043d5850a0f0c2c8807300ee17842b1854907aa197c7b880351c5600dc0b58ef887ab00e401d83b907aa1ab43178a4887ab01d403b8a5b14921dcc9b4804f096e)) (q (ReplayFast.packedGroup 6 0xd401d871708d210e4510857b13d900ae01a803b002a005c53094e500720a6c01e8955053a24a410e86c504ba1aa423484d3277a271c0088071007a03244aa8037006a004c0af94c6802f1be40b481ea802b00f40388011007201d401583a10336032400a82bf002e194c0db895514c2271c4d2831703ae0a945248929036202f473441b7805600540b481b705fe26220dbc0170ca600ac18b81d7036e248448c865f124d06de00b8653062e00f401581b71296251c32f894e836f005c3298317074206dc14f821703360fbc4748825105242f44de41b783ae005c3298317007a01c403a802b057e0e8401c8a3f12820dd419b4017805605a400b82ff13c5005e00b802b074205a40db81eb85fe27b20ebc03d00e201d401582bf051e10b20dbc7b507dd005e01e802b002a066c1d08955129624f449c87630daa4dbc47f828f06de098200ac19b007a005449e802b13821b5c4e386bd074205a41f782a511d2225c38084b7137602744d74015807a00542d08954802b0054360821703d610ac0eb83a1005600f400b84b114c21e4c84088e911d640044288a510fce0ddc41a833512820e6200bc071005600f403a8017057601dc0cd844909be004406483a1006a09641348237036e36aa12cc6c1042e01c4015803d00ea005c15d86e3085601dc0cd844909be0e8401b80391ac63b3c7ea8d5f05c241941cf88bf11d21c0488a8a6083d709640f54015802e00ac4908015125109660eb802b096212bc53082b1145d06de01b8035007236fc6fd8e0905be09b413581b6802f075c015826714c207ac2578a2f04b20ddc05e80170563171c2c48a16802f01c403b802b0336112426f81d7002200f40648035002e00ec3f383f700b2113c6d684731b510966133802b03d6298435e83a1118a25e405e801100e200f40cd80c9005601d415882bf002201c401e819b019201cc01b803504b20d540c98f0a856300d401d8e81089e369a0f5c02b00e201dc0cd844909be004401e80c9017a07aa134c02b00e201dc0cd844909be004401e80c9007209a2133c07100ee00ac0cd844909be004401e80c9007212c41338269817a39aa133c02b04ce00f4038803700ea0afc1528ece84cf0e84015803d00e201d416f8267057e0a947f6426780e601d41a140158d660e843c98763002a44520f5c03500763a3422a8daa802b12c435986e3085601c403b802b0336112426f81d7002200f406483a1002a01d447488e110da225c38086fd0ca607ac23e8cd307b25424a6e826703d239c20f5c4b10d6600dc01c826d04d209aca848d4f1aee33ac6a2830d05be35b20cdc19b03af05a40f5419b807a075c4a7819b054a0ac20ebc3a10562066c14d802b007a01cc03a82a509fa0cd41a1895507de23ac42881d729aa24da0ebc03d00e601c403a807703ae064c365867b1eee251a158c19b05360e84015803d14c220d428f8941066a248429d8979051e266c15890628a770e840158a61007a252c01a8039118a1ab435e825d10fe266a28fc02b007a0dfc4a544bd83023c0a0cdc02b097a298401e895500e201d415f86f3074201cc01a8011007603141bf819b0b9a517c1a18a65134a0cd43598feb1c02113c448419b807a25541bf801100e203140158075057e0e8403980370072066c7568f8b1caa42ec7ba818305be3c0c1878f86897b0e8401e802b0de612f441a894b066a275c4bc87c50b9a14e225ec3a10ec600f401583ef11ce23ac4448851097a253c19a8f5b073225243e28377295d12f61d083ef11c242848e08b83074200ac19a897b09231e041c794a50f8910b61b78258805700ac1d0c9670b3e257a171c17d0f9100ae0b4802b03d5075e01a803923f906be3c0838f23ad00ae03a80730686075c01589e70f761644216402b8ec61be419a84910d6e47fc47488e711d6228c419888910a212f4329878d0ece452c30987910e5a06bc20582e3026e1eec38b839b074200f4039807100560044062819b1cae490401f826d0fc912f63dd8335092201cc038819b1eed124601c803b097a124419a87bb007a251c039807103360dfc7cc839b109641e48e0838f12ed12f63dd851f007a164449f8763066a1be401e807300e200d4008803b018a066c1bf8f9b1bd2141c72b8717017a12f47ce41d780ea01cc1a1807100ee299419a89ed0f76066c2b181d71f3d147e4d18a3089fb00f44a082a511fd13b6169832e89370dfc906445f807a086c10c88fe87bb3ab40b88de6877b3abc0b88de880b301647468e8f08e63a2a1c3c191266d0d4637484cd0b8a4d421a3c6030c0a29241de8a5a85f7114c80241d5832242620b4c8db03aa0e0417d81690ee248ec47c8851213905a60b48a6485f707540b482fb1252299412c86c705364fd40e8822512ce20c44be42fb82d224a453286c703aa05a401a80390ee20bec4be822506d209744b3838124760a6c19a91a285f71dc40ea8387043613b49ce423ba21a48ea0f6c2cb05f507560b4803d12a905a601e81ed0df21b4c11d83dd03aa0a3c0b4893f068e24cc01e88ff26de194c18b8947036243da1a3c6f9051e00f447f8191009e253c4a3865f26dd05a60ea82d303da08ec1ee816907da0cc488b88eb07023fe218bc0390076384a0b4c1ed0da605a411d83dd006a00ec430846e82d307b437c823b03aa0a3c481816926e2) (ReplayFast.packedGroup 6 0xa9448047b5872e3baa3d0c6c52ab11e4e3a5873f06511e463a4873f027a052c29a45d98f361e742ec42eb83220bac3a941f38f2207cc0fe81ef1fbd07ce3c88fd903e63fba3c8c1f103fe07ec7ee478f83fe523a2fac2d30be91dce72c8f470edb05d478343e1850a05ec0bb8e3c87870a1c941434986920f841e143499c923bec0c18f528433086435f87cf06911dae0ac888b21424a4c82f4767854e29da394c2210d5f181c36586aa8d0b1afc42744a581f24bb2104c20904920b02193c13702723aba140c6a10d32129211fc23f049e0a0214cc01d0189043e09a82df021d04fe97e9376805741ac96e82d304560e4c3c086f5064e0cbc1488299005604fc07086af247d193632686848df71ca437d86648eb739847c1826b1f1d1cc67b18ea705be3d5a2d3c5a70e6231842d98c768e8f1d1c6e1816d1bc11d1e0b781711d4d1ce6024804b03691cce02582070109133e26784cb01091cc62dc8c4e8b4f16bc2d585a718b11cb634b868f17011c867cc8f7b05be3aca38ac287245e1aaa387c7790b7e1ea2386cac50b3e2a9a382c77104770e0411d4701858a0d22318c4430c611bc607c8160877f1bc4115838d03ce4b741df947101260a62106c20d0426028237ed1a114ad1b0617681c88d77088c3fb46b98f0e1e148c845cf89de173c00846afa86204aa30fc2a7053a2b8a12cc22b25ba0e34029825886971cc41a544aba42e4bfc99944418e4e445a212c2012119048e3c286ef2342453c1f992c703ca081c00887490a76110493c84ab084a038c04a90b50e0a1b240914011a58e453c10381e507e61e1437791a10c3e14c4a988129028210f400884aa861723ac428830a8cf702c4059801d259519d6046815e8cdf298c2cf89e48cd7115c050466591be44e48994651866a16fcabc46498c922962327c8f1100205ca324c59f13b900460088a668c67004444c463180221f1a315c01111d9185e00886168c3f004441b461380224ab21e5c011079518460088ffe8c0b004498946038022509a2fac011297917c600894e887e300441f845dd80223b322d6c01128a90b4600882d08b530044a06459580223c722c8c0111aad160e00893748b0300448a3457b80224d7229fc011263514ee00892328a3f00448a044fd802248d226fc011227d12de00891b48967004445a44b18022415a21ec011087912be008914888ff0044829447d80224352014c01100510216008808488d304cc40842fb88d2115417d44699c121134703446386aa0dba22fc79b29e50ff627a84ef07f9113e37a86ed03d110b63d18ba485931abc16443ed86f2193a1f2c59f08c50c16374830486071a9c18141678132059a1eac74900790eb634e83ac877f0e341f243a18ba6205a1cfc2d729850e660c89290868f06445f8430183220c0219bc1910ed900160208004862f1744467408983220222185c38522f10c1621a92c286071a5c92d42e18f0a511215ec191220d0ac60c88304853f1b0c31542978f3a5022147c03324c109ee5dd800084d31f2c83c82c50ca20efa133c3930dea4aea130c32f064e040ca2142598022057434e843f29a50876008866f22f507b60c08f0e83d71f4c49a40b9885612cc05c847e83af372c2298f3483a33ce423a8f3a836f01ac5f341b1809a011c7e38e6508ea3f0a0cdc5e91f8d05a62629231094606e42644167802208bc6904157893e126435540c986e20dd41ab80a183220c0a03bc13f280a0c2a03ac0e124ae031c21a827880e704cc2f187d880e306d495f832880cf1d5c3b08c1e809f1d5c3b188b2807b051c050403b8daa225c43684b124dd00e60768296806f1b3411380a704b900d60469487265100ae1aa80ff065d005e194827b0655005600880492395004e2e683f48023004c01e8035002a0b2c1f68331129e00dc008955d128d00460098037002200f401a8937002a00e401d881f238e1ab4361801708be00ac8df4037802200f401a837b126d00d61bf8037002200ec00a8035120a471c4bb801323fe23ac42881ec806f00541bc82cb07da0cc41cd88ab282100d611a801107aa0052015c01511c223ac850885106920e64161833107d900460098169005600442d089aa8023004401580350076539415e87c0802305a401589cb002201c401e80c9002a256c0c88037007242641b4892d053a476c0398193017a3952015c01500e201cc0c88037007242640c9802b007a0da48ed803507b900ae00a8191006e00e484c8369002e1eec015803d128a0a7448b402b8b32004a00bc03d128213f449040138026269400a8017032200dc01c909906d224a4051803d12aa0a74015807300e200d40c98de6802f25f401e8955002a0b2c1f6837906620e6c00a8a65002600f44aa8379002e1f140338a490eb2269435c834714660b2c1f68331043621344258849111241e433592530692271c52d872d0f1a1e3c3298543258e281a00bc16914de005c3dd8a60805700ac01e91da80570a6c01e8955002a07441b483b712f9004e0b48a6f002a064401e80730026004401c803b00ea01dc0278a49002e298437387bb03a200ac38c871d23b608fc5be83690fda44044be8a2102ce055c7a58f3f0c223d52015c0150322013c00b8a6102d229bc3dd802b149200e401d819b277a3dd47c686111f29066e00b8a6102d229bc3dd8a330d8a))) (q (q (ReplayFast.packedGroup 6 0x102c81041238c12048a507ceb1026e3eaa505c043007e39b2503ce951dfa05ac6e34a03900e043457b49ff8cb6197c58a49f9881e1f62092c119022e4be409249f7a056143c7954705866a1c1222cc771066a0b141be934108b10db63bd836c885f1d4427283df0ef621f488f842e8a23142c2888f2893e70ee460d49ed872e148a4f3cedf02e2385a4d9c9b31da527964ec83971e9205bc6f649e3a362119421d90e900fa42b24efcacd1e8527664ec8f4493bb3d140b68eae93b305bc6f449d78c3e2a4a4eac90f06aa48424e7c02707f1272e04e8b028943133c25048a9911222a45eb46c18f0a1b024e3c4d30d8a11aa42ec3df10da22b4240885d0cd125161ef88e9128a239a4e1c381213927065028a8a937f224c30046738ce6327a46ec21b06f223724dec09d17ad26ee2cf8c129373409c812850d1e4d26de0b68ee8928b22b443e842f885e19a2460c2d306c11ace460832e80771acc01d4761a3fe445435f870c81d3196c40840b38ec22512048c0b3215a03a422d86c5012211924dac37d27721eaa4d9c1711c1926be34d86a5094d26ae23a910a934b1e7434a869d0872522a4c0cf4702f23c1a39ac7351f711ce64c08f49030a3bea302c7390c09268e3e38eb8933f160c2bb4549933e15248c4420b841606d24cfd54318912676017802d1b71266e0fd81fd2021265e7a88fb702ee3c424c9c9930e6605dc72341bb8376395a4c9c17b0e65264634a869d0e3d263604592ff03c200a2399ce891ed605d4799442188421cca4c4cffb1cfe09ac7f049858d2e1a7c38f498182f205fc78441bb9e8a05ec7cc41ab837606aa4becdeb02de3d1a1ffc3ff1762167461642f585ea13fc2808ee292f704cc4be40e981d225ec873497d82723c124bdd27f06591cd67a981771e25188e39a86228e531bdc394497981d24ca24bbc6531185101e203904280ab064402a497382623c4220ed52f272d105e19b80608767107420b83b292cb4f5ca51478b8d621b4c3c545e38d7e1e2a0cdc5e30335135e4b28fac89a3135c268808492df088c014496b81ea3e920cdc19b1f9517963ce91668bc7178c2f28fc492cf1c1c19649658bc63eaa2f4cfab0bd23ea2326c5b10c992526403810d153e0d3c5af89491859257e777901305be3f5a4a3c707128d256e363915492ab3aec6fb816b1ea5253e0fe81f503de3f42236c6c50d5208c42ab846d09ae42b24a5c46b0e0e1aaa22ac00108aa113465e4949847a2bda23ec2d30652053498c93e708fa13b24a3c7110d551036000840d08023622251c047009a128a4a2c7631675250636293a4927f0de4aa4493d803e546a13cd22d04f124e62358437165124de0be8e5a926b397c499cf0d02ea3d32497c435245924b669e8d0f02fa333201bc03702bd24a669e8d0f02fe34b2493c0ff25d91816302832884c31d44130475f8d6e1d7a42cc77b28b51b061c68858825f04bc7d842558f02095212dc6e904b5147e10586c087ab1d0c1ea435b86b6147a039c04100e5087e3c1821e8b5b0e342d641b383ee06ca25ecf8b097a3952490c92102c503d61bf80f492471edc14249218f3e4aba48fcdc502e23a4a48ecd9f02e238ba48dc769245a15d2481c9030b3e16345e644fb8ce6168427d490990c23e8227dc4fb1211246669d89151a7a4b7a44ad425112a4a1243dc87b08a6115480a4917922e389c2268e28922f114c22a903e922b3d4c0b78df691fb23f475849139ea605b475d49119fea528a487c90f1ba205c474d490f82de05b46d9489191223ada476c16d11d924265de8bb6920b0dc41b782510141240ea2c8bd4920352140b8949691ff478c98a48fd82da3d1a47dc439253123b60b88dd691cb399c7aa81751e2909fe13f9192911b1264446489991323ada46ec2a504e5236e7a188d19caa05d478148cf9e1e39840ba8f4e919314e40b14837a676482c0b0843d106d22f6a0a9142815f023405748b5818e0d223fac46f004210ec3fa48b3a45a15e2455c6910d421192451c35506e1226e1658300913305b47a7483b8df21f123e4c0410f91020e041883a859f0b3c050489380fa01e42b0483b80fe1582127c24f107522460b88df291170be412e4887879202b2441c695253513ee32f865b176510663cd84fa84a710641fd42438486094a43fc6cd08d521d604b80cc90cb0b2c05048619f260e5c7dc4255871e4b9a122c2550489217e34a9182905f0dfc7c547218e423df40c391e11ca119ce4178673192d214e0228043007e39ba427c02f006600b46de47c9808a1f22422c1fb03ea3b02412c8251d2604c475744a1887a128241bc093094d205e7338f1503023eea3f4ce931d66060471745578d2e155a1f0c041106d0a1614283e11c92060477d40db902e036c3f44837808600fc71f483383ee07fc7bf482b808220aa201c4090822100c77893111de920c606a8e2e903f207c74d482b807e38f2412c135025e3c1240fce9302ea38ba40ec81f103907b60f68e60903f036406a8d9e903b37cc0688e60903338bc75d817d1d3507b60f68fb48c6f18dc57748179b1a35f473b48139caa3c0c0c18f9290231ac43ab8b7e901b0a9c1528a788ff71a4c352846a8ebf47fc3af8d988fef0a9453a47e981a639823e7c40320911056026841501091f2601f8e4488d3010423447c7826e04bc78847c1854e) (ReplayFast.packedGroup 6 0x22ac02b828127d21152140c6070c1226844cc86571329016e026804908be2fdc2eb80fd009618244d08999056a15046814057808e01341408001076a22ac22f8d9319b611345f18986802f005c2fc80170bde1a843a6857100020ed4297401780ae005c2f984d30d421d3402d42b58c0e18249ed427b889a130a10ecb9517fe2e5a00bc001076a22ac02b87410d321d3c30386910c12183424b917b043a2ff422b84d527d6020403f8677002e1c7a10ed17b00020ed445586990e9a53dc99480e7056a3fda02bc6a10e9a181c3048671043a17cc2b8805710aa131413d8d3e80af08742f985370e821d3429886a10ae21824303867108ae2fcc02b8c15143234fa13dc6070c1219cc321827b0b3616145d3421d80020ed445585370c12181c338849722f6087451e84551a7e13ec13d8bb48a6f182430386710a6d1ace024804d08be2fdc2eb80fd0c0e1a8c55b827b14891a8e5fb845f009a012430386091402290c5298b8901f919b61098d808a6f14dc69f86438c0e18248e686070c1230ea316c4570691083e1078d808c4f1a843a681972902125a2ecc4ff08d1175e0008607131e27441e089fc8a6f00041da8b068a5f22ac24b451f84a2147a294d2dd06dd138e037806909c510de00181cb0f7e0d5c0c8879b08ae01dc44d440b81fe19d21abc7bf0f36102c96f89230006072c1ab879b03221ebc3db8061068e15ac21b4357811a1e6c0c8835702bd092e125934c87d3201c08683e88817072c4be800303961efca518d6727d6102a21bc163264e43ea20cc02d1bc5072e0cb8419086e14a432c8d0d02da072a294c419086e115c5fe44378f8a000c29482ef083214bc5fe9567086d14be001852905de0bb420c87410d461d3c304860d1ace14bc2a8919d0a6e4a145fe453780020ed4351869104ba22aca12452f8832359c3a086990d461d3c304860d0a5e0d9c7fe82950aa114be20c8d6706e21d043a786090c1a10dc7fe919f0aa114a620c87410006359c87a445f80de01b43cb4233859643d411981b48833065c20c43d1a99218b41e84419883246a422f8419000614bc6b387bf0f5e0d8c16687bf25b614a451b806909660172294c191121e0bbc29494188a5f10641b84529a8ca27944ef445f88be1efc2e8805c8a43550432186271309117e20c837100061efc3d783470ad64b5a205c78121e90b3e2978529068d08ce3c2908d014106960d282cf0465100672e840b08023f0220cc19700061efc3d78d6708320bbca3a441980061efc3e286e70d8e06441b487af083214843cd8d6725be117c03b82848a43000c3df81910f5e1f1437386c706d2106448782ef1ace51d222fc2cb1209095e1ca831f2a5901d63ce90d08007095c351874f000601d46b3835e80eb0dd43df87b70f8a095c03a80030e9e0d8432c8001076a1d0435086090c1a023412a85512632467c7fe8886886f45ec02e42578006095c2eb43578f5e018212bc7c504ae01d404680031ace1efc37383570aa601e498c86b304a90d5e36390db250e041404442578f8a01d41ba87eb0152095cab3800306ae0d64046879f1d9614843dc87bf0dce1ebc38f8a2128261764044843724164cec29d845f01fe0cdc29b94eb0cda0fda290c00306aa14843df87af08f91fae03a932900f24c64001835506ae02343df86b30f5e0ca23dcc96712f11ace07f92d10ba205822f4c6ab02ae21d203ac0750006175e3df87b71181175678281771e89105e7a28e5702ea3c1203ac197082e01d22a8c6b3065101d60cb896500ea1f12044c09b0ada058203ac00306aa0d5c1ac81970f3e0dd436387bf0dce28847d9856d24164cec0b084df01fe03e42a885d7088e117c044807504d9022699d86c7032e09740448ff71ffa09b22a8c3750d8e000c3cf87bf0dce3ecc510856d02c203e407f835506b2065c0ab826c882f4f5c5fe40bf8fae1fac05f41e9836a4e540f44071a72a01c21b5c07925a20952136c91d2422060448f424584da2472001c19706de349c001401f803e006400e82270c25000e12290a70006065c1b587bf0f364b7c6b3828486d70dbc001819712f909161b78003032e23f20fcce5d089a233a001cd670f7e1ebc9eb800306d6065ca5186750aa603fc082949c80074f5c3e286c702c6065c1b794a30cea03fc046856d295205946b387bf0ba2174c3d787b319ca467c2ad8a0f0baa15440fc89790e2e1ee417a800308923ebc1fa81fd048a0004005828f1ae1091612284168bab3e942f485d492f70334aab80ca91db23b46dc816f1d3d18be75a81711be1105e31784168f9f104420787ce92e725ec4b98f9e8c8726143219540947b03e433a4a3b8f0e0caa50ecf5102de37d247dd0dd07ed176612b85d9143a23eca454287850e055a27ec4fd06cd28de112927e946705b472448a58e761d243a1874d1149069e0d394ce9463191c5a34a2f9dae05c4708461b8232045c03c861a945b3b540b88e0e94531b143cf843b0462252a038c78700e1289609c81351dcd288e29985350f060fda510c79f29d9269635089a4943b091c12b86aa8a7f14cc026853e9437286c0b7816d1b6d286e6ea81711d3928662cf858d239a307250bcf4902da3aca4d1c02f00623aa23e3c7c7134604cc7494a138c520cda193c3271425285601780311d8528462078a1094273e7c09a8eb89423)) (q (ReplayFast.packedGroup 6 0x2fc541822b005643bc1df81cf152204744b28215151a17c414ac34706e9085642c8a890b9a164c547411d872652ec5848a8d151e15fc54b40bf854e0a9453a829315320e4c05f94bb085a2a2a05fc2a7054a29d41498a9906f6085453f8153070e139441e85a30726241c48582ab055225940ff81cf03ce2a44368829508e217342e98a8f151a12fc1ed80bf115e422454a40bf8f9a20242b3818b031a10cc08e80be897f1dec31e8a95115e22042d2429595222a241ef8859151a15ac1fe8f68842b0dec153829315320a9453a883d0b460e4c3c086f5053612fc970870102b20854343868b151a475414a8291297652e454880b5039e259454483df0a2619a225fc2a7214221248388a9485270a9c25f8a830526259426582f7273e2a32265c6d314fe0b140a9939f2a1a26d454687770b4617042778a9100222a2225fc29312ca0a9c1528a75134e0ebe17b849685270ebc1538a83054e0a4c544913311e20df447c885111ee202483c85bb0da60a9453a81530736539c4da818b06621a2c161811b150e1bec54843af854e0a4c544913311ea22b415382a514ea0efc548953315290a4e153896f054a29d414d85b1151a2a3c21f85c50f3a1bdc28490850e761d443a184f70ed219340af8093045a12fc14990a30996079c1d7464d921a016a2d8c2a7054a29d437b829b0b6247ac32688f7150620241c18155031a263605a922a92df0a9c2c9c5931515259e5959061173525962208ba292b71d5c3b88c748a0f0dfc28344418b3e2e3a066d0790f96110449f4097a506025c066494b8e1218ca4a3c5bf0b822a7249bc93717122c7432f8b1e926f2c644ff8b16844f089c4b74921924214047314921a93605f473d491182a605545ba48fb8dd2129a006c8d7001a48c22f6c5ed0b7216fc62a485780c2057a423d2d710ad14de42385370b72211a32cc6c70cb10d3621e834d005120363a0922f233d1e9e377927926be0fcc3d384f308791fde4068aba812f025c319461f8c3e1fdc4eb4767854a1d9a288c9b90a2227da2c0c36f0b020dc222fc5bf08bd14de2e08536851b4894146871480eb038c91f4001800201d2143c001050d0b3e00082ce803f000400f45e9800217a21abc00106ad10de0008436918f000451048b5800228a2455c00124950246000809085d70004175489d800255b2446c00126051076000841c911700044a345e58002179243ac00112b50156000805490df00044a548578002248242ac0012855210e000948a849f000412747ed80022232121c00104851c560008714827f000409f423f800208fa03bc00100ed116e000845a82af00040ab47eb80022c6a1eac00107a90bde00082f6807b000401e408f8002023a315c0010c55163e000858e828b00040a246138002184a3dcc00116f11a2600086888f6300047d9479780021ec23a9c00110dd1d3e00092b68e9b00043f6474180022c4239cc00128251cd60008eca868f00041a344878002121a030c00100c11bf6000941885e70004179430980020c2236dc00125f91ad6000908a8d67000496f46ab80024bba1c3c001070d1a8e00092fa8cc70004331432d80020cb21adc00106b51a8600090b48d33000483a46918002441233bc001225519ce00090c68cb3000486d4643800241ba319c0010d55189e00087528c1b18e460c453f825214fa27ec191059a13f2305cc190db6306a304c3831d8a0e72303c00126d916b600085ac8baf1bacaa3447f8042009c221847e8ac7045c08c80250bad143628685628bdb320c2d98c6c8bb303fc87c93630255175e04083ce8b5b1ad4a8745a982aa054c5b9459ba9a2269a2cbc00105ee2cca2c2c1f51e7d16063638221055e222c346456398e216cc64445378b7e2f62298c6df0db22bba297c66f235d09e68c9800101c209e2286c5b910850bfe17f8c4489ff115c08c811727ae01e400e84f7193a22d227dd49f1f9512fe21f945c88db0c74a96839488d31ce439a445f8b822f8222ac45508be05fc0c38e4888bf11547a9817b1cc911567dc89371e91108e92b9016881b0004a1443e98002543a168c58105a20dba1e0c28d07290ad6023898c851f053c4c94281933e238a130c22508d9016e3a1805a80171b5c00541ff8e860982096c2cd0c6501ce2868072821f1dec93140fd880a11a202dc4f70b59015e48888fc802f07dc087400b86f2443a000c001032e002a000c017001600041da85ff1155005e313800b80020ed407e88ab00ae108c00b93f30002016c69f8057076a03f445584230892005c35086910c12182c66f85630a0a04b40a681410c86349400587a103fe0a3c47d8d3080b700041da805b01fb005c14086070c1203f2140c057002e4a745b78d3e80af005c303860900ae0fa42c980170c12181c02b83e9056a4efc00083b50502215c02e917b0cb212fc60785431a710ad62cc8c488503005c304860700ae03f61f485970b260ad202bcd3f00020ed402b805ba79a22aa02bd3cd002e4efc1ff40178e821d3400b805700b617b4463889c80b7117c02680490bc200043038bf70502134c02d85d701fa10342cd83c11499103600d80190c0e16a44f4865713b50a0622f804d0096012400083b50e821a6435986a310ae2b0c1408643156e13fc68186fc8503103400580010066365c68585d91b11015e00b8001076a) (q (ReplayFast.packedGroup 6 0xd220d8cdcf02ea36b20d0c04d009202b429981a1099e012400c801b00d601a4023815f036102b645c80ad06ae01ac037934b0ac10d5e035806900360064023804903d705840d8c193069102b610b806b0036044c00c8049008e01a40568900834306844e685bd1419028e0c08f008097085c00d80190362058405185990b3e16840f580b31316012c4e341eb814616842cf84391315012e03489a500964fa4035806f23a6134c8c2419d803600640af804700923eb41aa938a80970d5c02382c70146167c4d883570b86028c2cf89d1003606c400c835702be01a42b6856b008e0b1c2e1804b138e01bc035806d11aa027c0ce814f03d60d1c940836906ee0c4444d92b30216193a0f5c19d0ef2006c0d8801906ae057c2b68047058e170c02587eb029e07ac3e9895083d7006c0d8801906ae057c034856d0b46011c16385c30096271c51b879d0a96116c36787eb033a053c3d288f910a20e0c83881ea8097028c2d0801b036200640af8987033a028c2d084410ef206c40a7804b008e47743e9893a86af028c1a9c599062f167c059419d833a028c18b859914710c5e0d8819d00d601a4026801b0032011c036806f062e232c36284d3139a057c905934b08722834a6487eb11aa257439c80bd0dca297c1ef8e5e862f028c0ce85a1135906de1aa8e588363122c0ce80a3008e01241a483570b3e278425f80a3008e01240d881b7062e0b4c1b3837706920d5c2c685a10b3e128402591dd00d601a400d801906a602b449d89d5022a1cac1b4890c86a7232c4e985c313a20f7c4d84317836e06c4023804906a60a120dbc1b105a601ac034801b06ca28dc28941b1836206740238049050a0e542658370836306740358069008e0124036806f050a0e544be84cb11a906760358069009206743dd819506ad06763dd806b00d2067402380490692006c00c84cf02bd028e0238049014606dc0d8834924160e4445c83170a0613ea1c8c0a30f7d06c605181b700920d5a051c01b0032011c02480a312fe085c0d8815f09420a14a70837109960e5424585cb0b9a0e420d8c2170146006c00c80470092057c1a440a380d601a40c9804b008e15fc0a7920b058e27240d880a30b86171c5048a730ef21f4c2ac41b18b821eec53940a380d2006402381b11cca134c05e80ad1352255c6fb84cb014624aa2bfc04700920d2414285a306ee012c02387bb14d229cc9be88f910a241c44b4947b1256270c2acd1dd12ad150e37386328a27044c8f443918722282214ec7c1124a0a744a644cb84420abc37592288723132c4e440538722014a281ca351412150c53444cf8f020e3c267405380a61cb43cb44cf85a646ea265c3df14b912fe04e89f48943013402380491269122e026804b085f1b9467e44298dbe178a103c5c10b6e3222008d2c7229e081c3c186ef23424a2c008812309e61564250411da58e453c103811d024e133c3d342738916471a137c82904dd02fe15280be843710d421740bf8d621e6436b821b06f209cc88a87230e4e02fc49f80b51082225c45094d9085244c2139c21b0dae1e6447488e11052225c850827329b21cbc05a84ad261910ee0c885950c4d10ce023804d09462334271442f8d9a18ca216c6cd0d550ffe373874c87b70884157868d19ca46721a7cdc902e23a5a053c43b003a089c053886e8697035406c8e4919ca3742015c02b22590c961a4845710310c2e35b91be85bf065c21b4123a2b6048a155c2e90c4d0aa620d8a310c8e273a125c13d2859007e363801e81e703cc19282df2ac107460e88e4684732f245df8b8b15ca1ddc3e9421780d601a40c9421580b23bcc28183e2835b039c12540138b96004a086c807021a02ca0a2c30b222d0476024921e817f0de447f893e816702cc4758851100e051455280bf16be04749408b3b066a085486c8af6823b047461780bf071e2d7a059c145154a30b405f8b5f016618e48ff8c24828b051410a823505722bdc14e811d185e06b42d181972176085a0d6c145042a08d415c8af7053a06b410bc21515ee065c41741ad842a08d40a282b915ee0a7405f8b5f032e3e241ff805d06aa4e220a2c11d185e1b9c616821515ee0a7410b80bf16be1e7c1a78807140a23a44118239035a0b4c1c78781209e0aa40e581448553047461780bf16be0e3c3738003209d02ce1a780b322290a4e2e0957a842b02fc5af834f042a0a4c6178c2d01660efc8f68c2685270854001883c842b02fc5af82cd023a30bca6f81cb107904766168807069e46fc470905900ba0e0c14940bf869e30b4155911511c2428405f941115ed02fe05f8c2f100e04746058775185a0aac1a7911511ce22241548b3b05960e1c3c08393107a51042d18c27085e08545e7411d985a02fc61782ab069e445447090a105522cec16587810322163c60b811d259a168c41e8af685571d5c40340bf8f4630b41a2834f100e25243ab9115017e2382154c37b185a09a44259071100d0a4e8a89573184e2f3c2e7870f181502fe1c4905922a24bdca2880bf184d08561a7837b042a30bc11e918d273e2bdc0a78c1721061e7421f8c0b28a223c483c87cb043247fc5528729184908561a78807237e2384850811d182e174c41e941114050476850815906f60d2c3b540bf8332302c1f98bce80570a9c1528a7505262a6437a883d0f02) (ReplayFast.packedGroup 6 0x514447887cb140a2a2c363835a84d31eec983423d8b1a002a10cc7bb0af9047613482190ca609bc5cb83b915c22e7411e86b10d6e0472137c26904322e6c32b865b023b2e5408e8b9884d32e6c3b8837d11e64e741348ae0843309bc08e8b95173a1adc10c823d15c109be5cd8b9905fa2e72134cb9b0ee20df441f88f30b6a45448938b970dbe079c5c2914f0b7e2e3a10cc11d172a2e6c22c8b2b05961d643b8837d11121e341988b9d043a0af422b8a86823b033408e88f1173a0df425c9151172e1e1414f875503222cac5cd82c50ee21a0a08ec37d20f21f2c5ce88ef04d208640a78b2b151609cc97184430aed03369cf800a80cf0dec1cd82691095002e21d811d08820dc40338c2304de3074610800b04de0332033c26f183a11045ae806711c241641be93a7183d019e610826f183a019c88b426f8f76308c610826f15461afc2208b5d183e019c342911515ea23841be905907ad09be13787bb184509be610844116ba307c033877109720df421e868316720b0c08e8c2108822d741be8ec50ee2054c1f9839b02c615340e3833115ea0284aa98581161e343a075c33506f61184075411d984211045ae805d04de0b8c55187bb18461a142f1842915ea1b645e68c1b22b60472171c44116ba0de4611837d087a2ce416582e30d0219f435b8b43183218d4923437984de1eec02e42e384de11045ae823d15ea0abc99283f284df11045ae8c1d04de308c1be895b183d09be1378c1d05c6002e57a86d700150b8e13780cd844211fa005c6b108822d741bc82a5019a231441388bf1672002c37f81cf0ca64a840d48c1926aa306a137cc1d0d6211045ae8aa3054e1e2c611826f15ea0ae41bc80cd1fe2209c3db88dd183e0b8c7fd426f80ba307c13784b518110f5e3b892d9224e454436f8c1b179a456c1eb4441891e110457a8c1f0916308c3b8923b11e21f2c610872b06161834551448f9842110457a8b390ec61284611848f0a0e2c1455144a1967211042508af4891f110457a848b1846123c59c84a18e0a307a247c48b1846110457a836918421cac551448b8876307c1c7844115ea30841378c0928621eec2e58bcd183a1f9c37182a501d2306a220c441184630842458b0900b9122e604826f183d11061df8c1b0eee0e0c2208c1d2aea2a8c89481c311e230849b88b38888330841df92dd26761e7c305811d0d861e1c3dc806d087a015459c426f8a120474611826f08671eec219426f8eae3074137844105fa308c3c083930f8a11fca528221179a1854551426f8a1209bc08e8c2284df2bd43ab8c1d028a2d742488af506fe0e3c60e82a5179a02f4137822525060ae473a426f86fe0b4c1c78781054a0d9c88b909111d2073c13744858eae4464a99447f984230743de87c5107a0e4c2e585cd18122f3436a8c1f0882019c88b881111d20a6c45691d511be306a22dc5f710791106329865b13e510f61c192b9183d04761c18c0928a223e4428844116723024a2888f10f960e0c08e8c19087a307c502895b154652fc60e443d8706306c8a888f910a210f459c8441a0e2307a21ec38322a223c43e59079183e2814551863926622d7208ec3830c1e04721f9cc190706047602e860b23fe238482c957328a22f34604801187e61724008811d0a6510ee61084338b3202ca008c5c907e600421e9c40f082641121e5c69f0d2e038c35043bb8bb2238a006c00d0875029e00680a6844f0034113434d801a0d32168c00d05a10e8e006847e850300341404167801a059a096c00d02590e460068630838300340e04363801a18aa1adc00d07750d5e006861685770034309429d801a0f2a130c00d0c21085e006860283d700342fa41a1801a177202dc00d00b506760068590832b00348db4115801a15ea056c00d07450216006853a80df00341ad406d801a137a035c00d096d01a600684b280a70034258404d801a10f2025c00d095d00a60068028808f0034042401b801a4e0c3cd87b70f5e0d1c362858300364a040c886e7008e43ec0258362808f00341a382cd032208bc1158261075613e434886db06820cfc2a884d1008e01f443b94eb07a5012e463806128e5006e00683470dce1e6c00d84fc8093003430b874c808f28dc589401b89e61ec40b04019a6ca46fa006c04b00d601a4026801b0032011c024806d00de00340568195042e0684029811509c2123c24284e3074219dc0b082bb053a236a08ac2170342014c0358069015a06540258047009201b408a82bb03d60a7425e4115834200343db8217044a06843cf806b00d202b40ca800d003600640238049050a4a040448115033a221c9f487b308b5085e00d801902be01ac03480ad032a011c024828503d70034056804b0f8502b605681a180961ef20cec01b0032243c0af80470092243ca51835504d902b600685c7042e006400d8161008e0124491800d815a00340358069008e01240ca8356815b00340d084a3015a07ac2ff819c83d7529c0d040ad80320684251801b008e01240b085ff069100360d0804d008e012403580690036006400683a103d5003600c8069009a06841c8800d009202b42998433131e16744e84433809a00640d08069072200342df89ad0b3a27d21c8c1a1009a01240568533009610cc1c885bf0b5628e21c8c9fb0b5e28320d0c0470092068410b8357833a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec280840f0fb212ec2858449091e497c6ed4073a8f2518c2148195032e17f403985011c3a382c23183971c4501cea3c81d128c610a40ca819301be12ac257807303f6380c23181871c0901ce0cb85f7117a04d401784ab28f20744a318429032a064c06780df01da12bc23b803f0bfa178425892d10966103c03984bb089211341e781d68967065c2fe81831b9912c601f85e10a1227e470e8463030e388a257c4af1b46366c6d0816d1b3a369423183971b4d12be0b781711c6a38b47198e3108c60e5c71b44ab832e17dca318429032a0744a3c811913ce26cc3a3824108c627b2250c787262e0ca2227c539089e06ba216ce1b02e23b921f1c6cd1271090677481711c3d07462148342839b48e42c687f6833b058c3f98093210a041c0af4059844a4d0c25080e5044a1e7c04684a90d66507c5d693e324d2065c214819328c60e640a585ff117a2c140ce8161039a0ee4307842d11ae14dc120890300b207441f18ef30c8a409a120c4a1011a05841dc810720d61e7c314885b0a222624774902b0a022bca0cec6cd033a29ec120419d934a0672251c3bf244d073621481cc833b427ca0a819c89432c1411295030f79127ea6b8faa89271e6c2a1446782c64b5c35a4435a646154a1f5c9650b7a2e321d7c3af1e410efe2d0859f00550ee600e80230f0e14fa1dacc57076a16844b243b58a6e168c1df850d04b612ac3d083b523220ee4a6086530ebe31421dfcc590706169c2d1853702d231642f684c5086a124c37783eb077e517c97f846689270f646299191118645bc32a86c918a10efe1df85ed16da14dc2d384c50b462054060843518b2127c249887f0e9e058c3a581531a1e344c58790c51209127e3c58c568927124c2dc85bf1565124e55f85b31571123e6ec844d1bb912260c883091135102664083dd8b3e002a080c0cb0dd21a8206bc0d701a6040206bce7301ae3692122c43b048a0f72079c13101e509ee204827a88772754a51441d8e261072202c49f091104b61b4812c87a71cec21d43818e7a0e0215ec04b05790f2e20283d284471a9c1e541ab844606aa16bc2d7004603fc2a8448b8d521482244c0e10fd911963628464812349fc04844879c4a369c0c18dc888ff09f48c944618a6e177c48a403d8f0e00f222cc4930e2a0f2c2434147828e4bc221ec2051b0110ee3a186fc822304449a444338bee243a214c07b16ed0b06073824d056e1a64160403581ca00d49f643f3827a438a1f7c56500150f5e7dc8f091bda060c3598e5a876709f47f943afa026060c73e43818e8a0ba4455437d8e660de61bc817d02f2390a1bcce4d03063bfa1adc4f700510bf639c835a85c7042401441cda7e20732162d46528f10b0e56e859f15b10af60ae819c853f2754139c91d030e55520d5c1db035509be1238b1284d306fc35d942303b64f0210fc9190c5a244a10ec395259d082e030867483871be433888131f9e1be41528936828b02141d9411d8402082a066c78700a902fe1c193a720b641c2015c02b173902ce059821e8057019c0598b9f0da61ac408e8b5100562cac1f7876311d2225c05f8ae104560e348c391ed172d02fe033802b16560fbc475885101662e7c1528381073900ae1d780b3173e04745a880670da62e3c3bc802b15c20a94896402b80ce02cc5cf86d3038600aa059cb9b017e2e7403380b3171e1e0406694a5170a12145cb87e701d3171c11e40cd97362e743ab8067071e0e4c570814516a102fe41d806681672e745cd8067019a02cc2e58757017e2d440a28488817f019c05f86d5019a02cc2e58b0915c20a9429c86ed01d22e5a05fc0cd0166172c03386f9170a2e7405f849116a102fe03386f3017e1222066c5991739019e10e826900ce2b845cc80cd16562e6ca6d8b5105be4e0a066c269016608743c0806715c203345cb8191070e0b2c5cd8b9d0eae141c5458273172a0a7c32b91ff171e49543b24269843a1eec5cc421d819a2e5c0338ae10dba2e7c3bb8381224e23e4428821d165641c45cd421d819a019c5708b9f173a04745a8838104d208745454269819a019c5708b9f172e1b743bb8381173a449c47887cb140a2e6a10ec6390439019e5ce82691732019c5cf811d16a2166c11e406784d22cac3b18067171e2e6437580cd172e20f41c987bb0b4602cc5cd896711b2234c3e58a05222a15f4545867d0cfe4654110885d170909a60668b9700ce2e3c3bd8b9904de1e741348b51173a04745cf82cb0f020e1c41e8393297213942b485a3170a1d045cd8945138109a65cc826f057a2e7c0338b8f070603345cb86d90f5a23dc40485bf0dd609a215ec05b070d09be005858d1739087e08e8b9e80cf019c5ce82f70479019e5cc821f173e1eec3bf806716a24ad42e8857c80cf2cac5cd8b9d066a019a10fcb2b019a087c5cb426987064b740a78b91031a0a6c4c6421f87062e6c19a910d22a103365cc80cd04de2e7c08e8b51043e0efc570421f84de2e7c5cd877104d22cac91d88f311121d743298b9b0ee24b1c10f8b8484df09a45958b9d0f7615f45cd83350ba2019c9c18b5084d309a45cf8433173909a65958b8f0ca22e6a066cb99173a09a41378b51057a2e7c17b80cc857b064413487830f760b2c14fc58f0af909be134878303220b342c7823c84d32e6c3728b8f047a09a45cf811d16a2) (ReplayFast.packedGroup 6 0x197c00a403b890a16f457d86ed00760a5c36680b2806f054c1db941107da0a6c152918f106a23ac075906306162aac59e806718660e1c9c481c709ee00da030c0190f4602743dd8061107a2c041db82a505fd018600c837b00c100663d1809d002600645b44061802617dc3db85c702c616a47a440198f460274009806100320b0c074883c80331ac400c40618f46027400983388033417442587cb237e2d9a00ac6b10031004e00a8331035e09543dd84910f020e3c3cd87a30132004c2e3958500c220f422b87e7027e21541bc84250fbe0754044809d12122cbc2de8b3681130cc43904013871e0054198809904aa0b4c3dd879b01461f9c37685f7015e0d8407f92d122864c9c044808100260d7c31992650d960dd2057c79b04aa115c169878103224a041cc885500f202bc1b3927f121d02be3c0884681470e3c00a8331013206bc12a82d30f021e6c05787b301460754212832d25b5028e169836101fe028c975808924a248ac1278374815f0e3c3c08015066209540d78099107a2d3c051d2d100fe42ca04cc1af04aa2c242e587db0252115ca3587e70a722d3c5a49327089e109434789270406097406440618b8e238a01ac28f06fa028c7274015806a0b341c79281032200542fb87e70bfa17fc1a287bb0f461e04248845b0a722d3c5a482b90d1e157426488bd28c610a433c806104aa1544176933b07a20274015891705f61d9c29e4061917a0fdc09e83bb092d00d600a85f70f76116c29c8b4f16921a3c21482e7291a0dd42278255035e00d40d34015813202bc9eb80af071e06043f38061002a1eeca4c8491107a06ec112878105a606bc29c84250d1e070c3ef820325a21f6c85941c3917a526407f87e704ba023449380290fb65614134812b28fa19c4040819f04223e641bf8af315ce2bf457d8b01090a2bfa0ddc2ab0303018400a838f015e171c2e58e571f320604782813b124e0ef2057c061002a0e3c0dd4061802a0e3c05781c30b9a172c45b924d00c1070e5a787bb06f102be41e92dd161200542e6836b247d01862ea8f98802b02643dd931905a6124400a80cb247e4b6a00ac09905a60e3c1b080990f76070c8bb838f002a1ecc89185c70b9617cc24882d30f024c649f39091040a02bc85981e500c102be057855308dd02be05781cc80c31e043cd91b124ca537430e86210f62181c03083ab005107363dd87a3039a027401541cd85f61fdc2c49238838700542e587bb013212441699319071e08945828367219e48fc13a81c3113e09b20e1c5cb27ce1eec24882d3071e08941b385c722860fd413a9319247e17cc3d18267013a070c00584bd054a163458041c38f761e8c04e8bd309362bf200ac09905560e3c827869f0d1e1eec3f3883d169e1244169878126321e6c91f88bd002a1f6cac282bd04ea424413481db060e0afc12e809f038607341eb401585ae4c649f38161267602342a89175276a0052155c09906ea2d220e6c7bb0f4602741bf8afc8133026415587bb039a0de641e849124990756166866a839b02641bc82ab059a0e3c3dd81cd0cd609d45a482f705de249c14f41cda502526441e81cd0fb6505415e939305de2404a4189bf0aa5073694081cc81330de4155838f03221ebc2e585c701320e820e6c2b9039a12f204cc7af068e06443cd80610b8e172c2e685f3071e4a043dd822b01320d641179283057200a40ea83ab0276155c1f4437985560e3c0c8879b06f21f9c3be85cb0b8e018499383cc87d312f491c861f0b121fda1e6c1910743211c87d4379871e0aac196842506f21ebc2e581ff068d0de6212949321f60bb40d7432d907a0e3ca1f8b0903221ebc2e3884685570e3c166836725b606443dd879b0556124494142ab88aa0a1422b807713b908661968978838307042ba41f18a3a03320f5c191055504569f084fe82034e6c3e883a081db111401440e38e061c2c319401b81da006c2f98436803703b438881eb00360e6409d90170f3e48bc07187b90201006e00d84db09b207c200dc01b0f7d03b616685ff01da2f0c855830080371e043cf8191059a189c00d811509ea09840b387110ade124a00dc01b04310ac616682b106c90cfe3cf82bb046200a20f5c2cd03221e7c0f580cd07d24fc41b2806d1115082651d81f1867e0d04023403581fe2c8409e803483a74d2c2e2843f0f3a1b249c4927b22de05a4262846b282a023408383cd0d560a740e9822925fd075e38e820883a311dc2398e82826b2c9c05e8c06810f0de40c2818702fe38ea039c119032603b4a318429032a0744a3c8073010e36fc70a8e0902da37742168463072e3882043c16f02e23b947518ecf1db6118c3da40738956065c2fe819301be033ca318429032a0744a3c84af00e605bc0b88453026a17840438ea51dce3b4423183971dd9021e0168477007e04e420785e7097621c40fd81f103ee1f847638ebf010e08d49cc4073895651e40e89463085206540c980cf01be12bc0cb85fd00e636dc0eb817d1b61075e6e081391b6a07ec23b803f0bc2075c284848f030e36ec231899c891f103c25d859d13f1075e96881831b5d01cea3c81d128c610a40ca819301be12ac2578073026b286c5168463030e28ba039c16d005e12aca3c81d128c610a40ca8193019e037c07684af08ee00fc0cb85fd0bc204d40398dd31bbe)) (q (ReplayFast.packedGroup 6 0x125c2828501125e3cb479885fb083e1fd496a816929f9032e06592691e11032e67d80871dfe1acc0b78dc880e33c5c03883ae815749a474b8cfb0d6605c46e4407f9e66021c77f891b07dd01c6784819703ee00c472180d51e6611dc1be8f09007e17842fe8f310272103c25d844908a612a424340238b9217dc038811719ca01fc01180ab11fa03dc10240ab819601c429485f70b92045c672807f0b8617cc03885a3039e13cc06640238b92045c672807f003a008c03885f30bee17bc28485e11c923d3c7a8803f01aa03ec47e8e9b015600bc09b85011f9a27e40fd81f51e8a147c79f40fb8bde17dc0388f510be63d3c2e4811719ca39242d185c3039e01fc00e85cb0a12178407b80fb1e8e3bec099828506ee042c72480d5007e027c055837502e6236c12887ff1e7e416401881f513f2123c8ac83e481f703ec0c886731176240a08bc07f00e2032c2f985f70bde17242e185a30bc200544be8a1d01ee03ec08b88cf052e240c24b8ad108ea11bc4998a872205045e00e80c722fa01e406789df01ee25f42848121008204cc08b8dd11e9e00b408c89f903f607bc7a2843d1e8104664ef897d0b3e161c24b811916260be40e081891579045e07b8121026603c4284815502de05dc6f98ded081e0a246f281ef0016079422e41139a1e05bc659407f8b8617242f9807f00e2168c672801519ca044c0408079049e031a03fc071019617cc2fb85ef0b92170c2f081510b46073c03f852b0a5a149c467811702da207c10281eb0a5108163b68e58822f14247a8834b081e081402a8116840b3bec099882b11fa207c017850100aa1f641ba824d04a2161446d407f80fe39247a68f4f08ea240a03fc07f11fa1c9472c407f82da05540a985a3039e081440f881b114a0f4c005807f00f2167c1608b7311a251ec34c8abd054e1022102c16d02aa054c22b921325ba2d5a0e7c79f239234dc68781cf02a605545ab415180e217cc2fb85c90b86168c00a815123921fec2c58d37039f34cc23a8ccc82a325f422b88cf052e240c24b811708ea11bc0c882e905e624ca090cefb02de3712038c5c90b86240c038858d0b860f72038c5c30bee17cc0388163029e032c2e585a30242322497b838311ee20240c6878705a60e34360832f1f6a31fc0e78475148d01c6296892701fe115c317889125d611d403841218b96139c218858702ca053c2d186df289623c48a6856709ca3124abd80cd1681032e02b85c3019616342c38b0081970f74586407188ae087202bc5c90b86168c02b837704be4b0447b8809051a17240658ce50b46170c2fb85f300ae097c96088f7101209a42f785090bc209b496088f710120ddc724818f1cc633340a88133081e396403880db02421fe43fe886310f2153c2ce92230985032e02b85f70b9617242e185a3051e00541ca8903017a0a5c065807904090a5e724816f1b3d0a3e2d185c30b92015c12f92c111ee20241bb828d829e0634136c0bd120509a61bb826904da226413ac457119d09b69478fa884d302d4672818d02de37ca12fc5c30b960f9412f85cb1899097e2e185cb047b0f9411e4255819e032c6be42058f3e0812127c7f5092d01c65d480e7049a1c2404840578bee01c4127805706fe285a02bc5f70b86058c02b956706fe10ea02bc5f7279e015a127c5c900e2464c2fb85c308ae0a140b2933b228603e401481c780d61c2438987b080e317dc2e585c90b86071c0384245946638ba0e3c1c7059e097c22b8245124e23020e3c16301ea115c50b40718b8601c4088c58d07b901c62e485f704aa0e2c2f985ef0b96170c2d185090bc2071c12f828500e21294759802f10563edc280824e80e30a1421d8fa5219e044403f80708223433c088425f8f3e3394065924d250625f4487807907020d9a12ac5f30bee17bc2e585c30a1217841f2825514da29c412742558b86172c1f285f30bee17bc28485e10b1a28ac513824f86fe3e2c7848fb51f6e0a84151813313f10876493891c840f04cc2a791c3025d08161e980cd023107962cf8587143d071603581c526960efa0e2c2f703ca170484381c483cb4d2c0f282f726962cb45a041e5aaf6076e5e3859d189107162cb8c0317aa0cd40e2877116b608ec2cd8af083a3074464a85ab18e107462d785bf18bd07363c3831d0a69071e1ca85a902c608742fb8f6a83873cfc0b78de2838337447a3823705f23cfa0ddd08f0f5106de731850f1cbd06be22c828c834f252c12f418180da1bc424440e9a41e07447428479205d01be0c8928100de51ea00cc01928f9027624f8f9680c302740098c4a8033018400c40c98b7e16e41da40b386b6421202dc05b04b215c2057c5b70b7226f2051c20717de16e460340998f3e0b4c1b286970d3e1aa435084a68113129407c808d0e8642e431d8079025a154a035c7bd00261f12033d24d036e396a030c75105aa041410b403b80d6288a01bc0df0fe622ca00cc7870b1d005621987468027004c00c80150bee1edc2e3816302a60dec7a4401580c21e8c04e823d00320dec0a9883d00c21e8c04e878100261eec01b8afd15fe1ac43ab80eb237e4eb456988e911c229dc1c388972142539c343803b05ee0054579403ba5621da40e0802b15ce0b2457c4015a82a13dc11386b1237e23a43cd815f0ade024c01d8ae70de64e6c35784ad15f2) (q (ReplayFast.packedGroup 6 0x47c403542ab8d1a01aa153c54b00d50a96aaf806a85470aec0354299860a01aa14ac68900d50a3e999806a851b1d340354281858e01aa13ed44d00d509863a0806a84a74fec035424b8e6a01aa11fcff700d507660ec806a846f485c0354233a33e01aa111c71900d5084e38b806a84131c4403542018e1601aa0ffc70900d507ae383806a83cf1c0c03541e18dd601aa0efc6e900d5075e373806a83a31b9403541b38d8e01aa0b5c6c500d50566361806a829b0abc035413f8e3a01aa091c4d300d50476266806a822f1c7c035410f86760ccc892410185b2045a077c38f1181038678f8f5f02ea39e2065c2cb0411008636680208193004c4e540c7830a146a042c3690109030e00984e6814f1e8c064409981de075a028c2130299008601080a6808f1bcc08040458ee21de40f040439d563af475a92130c6d005e3f7880f002d0106119811d10c900762de8c70801307441304007911601aa002c01d000a0c4c00e800708fe001400492f3063a2422004c043003a001c23f80050012014402282891212037c3f9813d0496031c00985ff0a12079c96e828106f640c48198041092a40b2021c01d000e11fc00280b500864024189901b072e40d4144851480870014003801d008601147e180df1581010e2928253063a0c6c17088b68083440c0ef8414803b088c1f98004800f010c003801d018208fc7c2401d808a010c0038fe5093a07fc7ac8099027e00747f18041070a05644a1404185860e2c8278982803b02641ca8043000e0014009824b1f09001e002831d013207fc09f800506260c8c904800702760074432804103ce030a020c00502760104515896d008e260a020c04100860114065958112e225d436c84eb021d032e1c48f6b12be05644b0404782b21cc200ec0cb0182080400281ff0626001c00e8909027a518c02340cb800a07fc003813b01874bfc4aa80df05324dda00ec13b01c209f414c92ff26ee2552003c005051a1494246849d06260c8c00e8127019607ac0919209013205ac1a680c3084a2d1c07a800700a2400c80990351c4a3f5c81c82370f1206cc4308b7112bd05ae002831303d605aa146c1eb008a40c4002831320320e5c803428180860114ac08a47130502660ff92dd013108fe9f180048133001404c831d07e6088e0218f84813307fc021822301323e12111c0df10d6031204cc0050626026411189090f3e038411f8ada844707fc02282231f86037c1819134844707fc169822306cd02660ff8099091a157c02280431fca0c74002409983fe3eb406f92dd013107fe09f8869000904fe21f91cf027d05ae8728908827f05ac00281ff06460c4c3ce84570d6604fc59083b3121104fe3ce8c9d0e7604fc4aa41ff82d610fc021800503fe15e45908f8482d70014021828102760c74764828d071a4bfc6ff8fe106aa05aa146c00505020c743ce80050276010c76486b3247a37fc0b5c16b1eb10a068418005024e48f487183551f5909b6202827884d30efc251825f97921674626425b820e49ea127c5bf07d508b69138c068457123497942298d361a9c5a6421d8f0a192a10dd329011a0f22105c28914762a1c1fc40cd940a03320e9d22705ee028a0ddc229045a00320dcc787106e13cc07f83b9068e11f2075c0eb034316342cf844081d7058c3d187bf00d604442d4849709a606845b98c850ee2153458686eb01d617dc0118f471a1e177c1b8826f043503ae2d48b730ee2153458686eb01d62d14269838302c61e8c0dc850d0146004412d944d18fe0f644bb85d683731dc4abc81bb1ea63d9468d83310536518c1b881e507520f8a0d0c587273e2da2066c0cd0f7e044410581c50342167c0dc8203043a053c1c18aad04563b148388347150106e6088820b038a0e0c2cf84e515422ab4a2985bf28a21d5c4ad91610c1206e44788aab053621f41df87cb09a61d84a7581d315522a6c33283df248508ae5508a850b7e46320d0c0cd0f7e06843a1820b0706167c08881c5210a251c10e814f20ee2a140888743034208740a7806b04161dbc842859f077e10e43f58a9b0fa629da10ed0950ae653dc2fb897c83431d0c08881a1212a0efa0d0c11104160d4c0e2837506e21dbc3a183830b3e056c0ae83bf08724f744a387a911e21f2c8ff870d03421b245508a9b0ca6231c332863f1551082e2cf80cd1561081647588f920f9080e14a8370837b0dcc26b40cd8b32004c18b4085844a1e7c06682b1037a0212018c031083107ae23f80e104fa080c0919400818f55dc06341e585962c3c44d8b0f1209074602e810d03ca065c2cc81cb0ab615244718fcb071e07420f2c1cb21fd07864dd8c6e83bb1f3c07283cb2099073e1a481c186aa405a0b4c169249a0d9a0dcc77111ce23cc93991be835700ac2cf8b5282531be4035402589062daa00ec025003a04a4302416984564a0a091c011024505461248374829b109c0a6804680c7106c031414593023eb2006c79d06b6003209cc56907210466034873705020d9c2218445022f0b6c01440fb91fa082ca5140eda052114c70e40e58822104c20340cba5fe077406e804703c233940dc808b02560ad40268145069902ae1d884f701d901fe16a81aa80e33ccc0658f091d2e01fc0558bab1e5e0d3c072808d1e4a431485b807080ff065c7998cfb010e037c48d86b300fe) (ReplayFast.packedGroup 6 0x3c11282c080af003c112879f00ae171402fc24b092d015e02b800f05a608941b3805f281e0474300405f80ae003c00b82d3044a0d9c00d879f0582007c08e88bd02c2180407c847d0f0a55fc15786b306fe484202bc00f002e0994169801b05ce10a4039813d065207a43a1908528d5003e02587bf0036089483f82d306ce005c044804b00ae1b84132800f05ce10a459081e9036a0ca4a3581a30e861dbc896829b063612a42fb927a801f178483f82d306ce0e2c02b806f0dc209940b4814f0f3e019c007803f016e04a4022923b225a08ec47b829b054209ac198810f10123e041ad818b1212046c1b9856d0be6188c9ca80e31f6a109440b805f0506474202bc38b05a609940b48787013e1efc02b8125053e01c40e2892681130b4c00b822506ce012c00d8089013e09941bf8067017a0d8409a409f8f0e0b9c03981270651022600b822505a60d9c025801b06fe01bc6028be5166a0cd483888a9109901be169826502d202f472d819705ce518c59085f70bfe4e541fd80e8802f022400d822500de005c04f8ad7164a55ec2dc82c11619027e044858d002e01bc112801b0582013e1c18b0b25722b5200bc08900de0b4c1128367029e006c042858d002e027c1c18205101621440c5834b0735005e044801b00de02142c682d3044a0d9c0278531002e027e2df85c115da2bac0e28ae8802f0e0c0a782350f5608144788803101621443e5818d03160e6c1ce859f23fe034c08d833103f60a6c0da82ad084a20b418d809f02e6005c7bd93051fad021656b8af105262c92027c04f15ae02fc592404f809e031a037c01b00de0212063d11711c24164358838323da4bdc4ad8bfa80df006c18b82d3044a0d9c8a1933b0dee1e7c03781b3060608cc19981b90d6603e4053809d8706148a037c01b044a41fc02581cb013a17140378232813b0c5c1b9408d968a55ec6424085862e0212044c089011a0272042c2d3044a0d9c99d804b0f3e06cc11981e104c21ec43df808502c102760258804811b012c11e408980961efc064801b062d01be169822506ce4bac99d879f036601bc0ab808480e33ee40638070810b1a740d9879f0d66012c00d8225088e09e4191825d0c4a0a92037c2250f3e0afc13081688097006c11281d701de0e3c009904f0366000402e401b844a0da40c082db00360e64a3d808d044a0da487d81910f3e0c240428311020e04b4233401b83020da4094801b05661e7c11282db0d66036ca3d90fb04a60eac0d9927d00de1efc2f0808d06ee053c07c8089094a22c417582a300960bdc10b82fd0ede098407185a30bde1b3c0e8831f12e60dec1f081f303ba4c8c99484491f520274261955b0b3e21cc3d487d711e2071c4a9409d83e60f844b9809c838f1e543e989c5075102762f0809d0a5e3eaa0c0c1b328f61e7c0ff81c706160bf4112836921f651ec3cf933b03010ace1b4930500b20acca3c814307310eae187845707310ea63eb91d110e602f42618e531992395422584510cb90dee8c883fb00fa221a1b7c3e10bc23ebc1418f8901b607f41b787e485070a0c337436f81b61f5c43984c30eb50a0e324865712c655ec527425b8fca19bc498957b12b107d6453846301f206441848864839313bc1c88002833b14e40014047a82a011a001c003032e0dec001819d21a6058c1b78073027a17dc0e484a904b619d20e4c1c9048100ee8cd803b07e907260e481831d2a05c46e341c99c6a05c46d24117964203fc277821680070dec1b7800327ae04160b294a31f4a102c3598063a6f23c1a001c36f06f605941d4840b0d66405c3db837b02ca0ea4359840b06de058c80b856d0cea041c082808d147a52a449e839503c209843218ff5290602c403d8079019e3e240b582c90392045c1418f79142a50840fa80030656178484285ef00c603f2035c31d00d60e521d4c36f29464f5c1bd40fd9d623eac7d38f070a0203f207dc1650e761d0c07d43a1a42255541398185247a247a139c27324210e260918978870b031c0c38e3c86f70dbc1bd4381805e05b4122911b1e990dee1c0837b214e1dcc4be8d290d650e0647e837ba60a0dbc1bd8f6500e6050c4db437b86f60de41bec13d00e50dee1bd8d131c961acc1be814311d90df61bd90e31c950dee0bc8073027a050c7208cf90d66281a1bcc17d03063bf2148c14b00e5091e12392ff112a108414843738bb6008c2ef436b8d66243a12fc3bf04bd0d862cf8bd686b708b42cf8bcb0b7e2f5a1a7c56d0b8e0d3a1a9c6fd09aa43aa0c4c5ff02862c3ca3c887f1626062417c888286a3244c3a3842928c606540a481e4869f09841ca434d8ba243fa1a5c33102364e52035d53500d50d1e1ed806a868b1194035433f8bae01aa19dc42f00d5069e0d3806a8037006c035433987fe01aa071c0e300d50cce19f806a865f124c035432da99a01aa191d57100d50c6ea83806a862f166c035430b8cb201aa024c04900d50086010806a860f5444035427184e201aa182c8fb00d50c0e406806a85ff271c035401f803e01aa174d4cb00d50b86245806a85b7540c03542d9916a01aa16ac3c700d50246048806a859f264403542cd930a01aa164c88d00d50b1e20e806a8587467403542c18bca01aa15fc87500d50aee4a0806a85731e8403542b586a201aa158c7eb00d5017e02f806a855f)))) (q (q (ReplayFast.packedGroup 6 0x2401b93890222004c11b80a2806f002424b83bf0026529c0e9825e8067000c00f800106ea0de4725401f80060b4c96e800b01be031404a801f06c900a601488c1000500a60058011156a037c0c9814b094206d45b8800900260064165889b10ca010487a81a325ba0a2c3a1837100520424121804d0a6d00a664e8036803300cc68d80290f3a1e6c00580190f2200d628680a7047900663cf80030e9251e40c980df0032331c0c18cf080671e7c001879d0f361d2439f800b001224440aa81530b5200cc6b9820306a216840c481aa80671e743cf80a70b821e445ab871b0326037c4d74029801600a46bc8d1b02f605dc66c83f31a1100a6005802902fe05f40bc8cfb07e63342014c00b1a2a06140c38cf107e6331a005c00b001224b434d89290d26198c019879f00061d2c35281131a52022c06e928525fe33945c98123068a08fca2382710c02107c02883a70142082c07b802880671e7424b400b8012004c005849704be529c87f84a3043d002e00480350c0200cc19289212712131400589030b6e087a01ac033001217e41a48455006a000c1698141064a042c96e803b00021584041889306ea109c15b82cd06c900ee001851d21fe0e7c00086a3092e0dd419b882106ca08c414e4035828206440f8832110a900ce1b58033007a0dac22b84690012180410481ae80670dac004803307aa1acc0a385f908de15cc24b403380121804917857500261acc2308009098a125a010c92f05fd0026004805c803f00041ba40098aea00240cb843f0d3a1a541d1879d08d20d24359827f012e0a240a282d1003e4b6c3df401f888a1aa434a800306e2097417282f901560b8a00dc2f70005002600d84570012000c17b812b26ee01e44d2890e8037040c2b94019870e0644206831d0451005e1c286408023021c01a400f882e1acc4ec400180961efc0008017001e0e341bb804b003600441aa924d0032007c05185b90b822fb495c8b30803f006c025800f071a005c000801106aa493400c83731cfe240c05e80850b1a013a00cc5eb06e602bc73f858d026900460008017009600440d080a280231e7c00d82d30096003c1c68017000208941b2801106e6087c17392f300e6050c3a3825103420dcc00c8085011a05543e98731166500661b985eb026a0554727401186e606cc3b780110146087c1739463052201cc09e832b00320114030877518e1006609e8533077213c424b89f100420fc2008c0110ee208f2008c76f06e6292c3bb80450b1a31f40928bed1616074405e85c1012e393c0b68e38800306cc00b800f071a006c112879f0022015c00c85c30bee17cc00f8355249a0574000856d03fe07440f38fd3034e0dec21280330076010c7c4826b1d5500ee00d93d7003d00ce9eb8e2e803f004400c85f7002e003c1c6837700361e7c01980b50d66007a019c2d3044a0d9400880190bde17cc2fb85c30bc204a40d98017001e0e341bb801b0f3e08d401d90a7119e012434e803304460924107808f12e6105c50e801f103a04844198fc9007e239401881750f1e47446e887e30176114c0524033809200cc1674049914a15da019d0a711b6036c46785e103ce038c336828d088625cc20b938f03f61f242b181f9080239742618033235500ee169822506ca004400c85ef0be617dc2e180570bc204a400b800f06ee1e7c21d881f04a20934187831d06423f3419388451f9a226440f803b0fba215416783ad066e199c3108d7b1c5e446c75a403b913220c40408079134a038c2bb84030e7613d48cd819f10a635ec90991d08033015c02580110366005c007838d00361e7c00c8575022a1a7404b832500e601e402f4019a82a015c0088017001e0e34169801b249a056c15e803b0092045400c949680930ddc21d90a7039d00ee0259415057a01fc0078017071a0d540a780110366006c3cf94630bfa01cc2ff805900f204f40ff822300760124421821d0b5a0f3c1df8269122e08e202bc04b002206cc00b800f00361e7c085805728c610a42fe85f700e6505403c813d00be0d5402c81ff0076012442185ad00e305c41348e1e80bf4d4c9c4857504d2269400a40578096004400b805700be4d4c10f938904d1017e02b9415002e003c1c6810b06ee10ec6b5801105a60d540ad82bd202e006600c83890c01006618e80190d760cda02bc017001e0e340858377087635ac01780110bc204a40d982d3003608942e185f30bde015c03e8079019e039c054931900be0d5400092d127f207440f3842507f607cc07e405f82160c9c112836511323f344ee825103f6017c870806f82160e0202fc2250f3e038c18587dd0aee07441fe805e80af00442f785f30b46005c007838d02160ddc025843b1ad600bc2f0812905a6006c112879f046a2694071830b03fe074406d805706ca22642bb8fcd04a20ff40ee805f061e0c7419381f310a6474412d80bd0489017e085802f0f8e09140b689331eaa435c4d540578252042c0078377009610ec4d2830b03a207fc3cf822501c600442f785f30b86168c00b838d1ad6006c11a835502b605742b59329283e086c7d7837b089210940728a13081a0c24412836f037e0a7200fc43b12f60a5a00bc225058208943cf805e8023012c3df400f80961efc007801704ca0b4c11283670f3e015c3c3801105ae01bc00f816080df) (ReplayFast.packedGroup 6 0x7840a685f3067e00040019537003e030408987930682091a01dc00b000a072c00985f70be6008c0d9800100060e5407a8a1705f20bbc09d8793050a1acc136801d10be11ac24b400b83660004001816502c6006400580090bc200cc2f9802108920cb4153826f051a10e4a8c82950bee17bc01b834f049a09442058a3d0d72079c0f680f521e612f412a89a30f8e1f24906881703fa12ea01cc74f092d00de0b281630ad60152019c005000e058a016d4a325fe018a015d555030a247a014c2c90011009e1478496803b0ba4004401783c2053423682328013005c0ed80070b4600242e180450042005c1c187a911ee2024478880111e621f447a886d0bde17dc2f9801d005627bc5ea8c1513d610ac36f80b92af6009c2a28547005211ec2408453017a2c04016811f02ea44b4abc817303f64a32016c519031613940a781530aee09645b440298a1e062c0c7814f02da02d423a82751d6d009e7e28453089a37d47de8ce5236209da00ec0070b86553c00385a30012170c0228021002e0e0c3d488f32a4e21f42a0836d060e186200bc009000e170c02285ef0bee17cc2d180210f3a004c1c187a911e623c443e88890f96131c8df80cd20c61ab4000802b12ca06ac2a092a30a2e223c83b811b07b2194c0a78175036e0cfc4cb83c3078217a2004c01304bd001e00385ff000a001c004816b24f60cb4a3b84f70aba00040af40098042001c0029463282a002c1e78017000624f417b811707ea001425492690fe6053c2fe825f00120ddc1ca8199003a245c0d5802b20ee08545c5401d804e007422f85bf0b821af43ab915317b9005e003800524d212a4a319415079e213c01087f3001617840ae810102ce00b42fe800105ce0dd400b835f05ea2894015805b01da0b1450880d705f607ec014850909de073450587d880530f3c1fa8028805b0014016856f0e860084a0a800728c60bdc1fa8b2102ce0f3c254800b0f3a17f412f80e300120b541aa906b000a053c2518917077e08e2016c021282a001ca3182f707ea001459083cf24d2002c3ce85fd04be00241aa84888013128c1c18009206900a6002926909521fcc13483bf00e2245c7798b8a800f001c17b8003000a05749a5800101621e1c09284ef0406528a003c0070042001491f8075137d001e00380110016001c3ce8349005208240f5813f0f62405c23188a306aa064412b88568053001c30090170692002c3ce88a306aa24f41ca802904c2094403681f480530d2449e890107aa03e410b4027849e2592003c02706320c3c09d8021000a503c300832100ea50540098007071a000c18080a1037602640354007800a503c9688601004e01e407f879d0052269433a8a37000d00a6009839506ee04ec21d4027827600843ce800501fe503c3008075282a009c0b3827303d60862013c0050cea0e82010c029004e1da414080930f3a008403c9257113a056419b802d09de0d8a016c2810ed2008403c9257005222741008081004e0ad41fc81e32ad6098a014c7690502024c2e294150165008614082b5023a171487190872742180200fc261093208ca00dcc03017a2c9200cc00b0f7d005e108887b0055002e00982df000a075c005904e8023005c9c5400b832e0064008810d00161e6c0cd8209035e13ec2cc854880330044086800b03ae1e6c07f8b2102760c3c968808100f220f429c831d24ae50540cd8213041206a43d8804709ba0ce411381a5037900460eb82f70339002e2ad84ef0ba2075c3bf800b07220672005c79b0ab61dfc0eb936b0ba2002c0088019252a13bca0b832f02b20cdc41e840d084500662ad84ef0ae20d540e4855a80230d342ad400b83ae156c9b585d106ae006a004cf33206640b48188133074a143c24a40058022001401d80090026002c06f80190d660014004801f05ee008424b401f80660042002c005002205e40be800b003e000c000837506fa3902008c00b002204f422b803c80230044002800b02de05b40d88b0f1c7205d474c4011801600643598b710e8d00160058009005200142fe8f6e800b00a400c800b0012012400285ff1eda035406c8e4f0d663782002c04d001600a40168005001200dc0a18b0f007200446f08f6d00ca219c2f081291db900de01b804d001600a4016800500121784753803f235e155444287ef002204f40a48f011ec604bc0fd82dd0e623d7c0a88f64802300a4005947903263d7c06f81fb03de3d8c7ac830d0626004201fc0291d4e00dc00c800b001200fc03c813d02923c047b1878901e63dcc7ab81e7002a02441288f64807f00a4005803d801210a4a318195002900de014803f00960124026803d0a82002c014802d08ae0f9c01b8f0101e21172026c029026e04cc75384571e01012e014800b019e064c0a1803e809300a40058009081e17fc7b6403d805200f401b803f8a023a9a01bc0290032002c0a1845716e251e4070801103f600da01ec00b005200b400280190faa20e42808ea708ae2dc49f0801105ba0cf401bc7531ec500b6017802d1d4e2c3c6f04005807e0014727401d845a489c00e40338012002c06f891b006900a6005802906fa00cc0144025815e028c07580248067002c1f9803a805300cc01e800b01be064c0a580091236004c00c86b30052518c01a80cb0a6600dc144822b125e4b5201ec0330077)) (q (ReplayFast.packedGroup 5 0x1e7c1ba82cb03220b744879285048a178440f816d1df604a42f785f3058e3d4444c8d8d0a02103c09782070fe2493c43184c104f611c41798e5c800f000c0028023000204ec003837112fa4a143b94007800600140008007250a4b7495e8013003a009c1b9400780064b74009879f000a008c09d8001050a001c2f782c700160dcc33d82d30f3e092c14c82b9057607641178a310d720caa005c79f00a601a4004861b05f2425421c82a7032213d407183530102067a003c00300261e7c0028023027600044be837505f20bbc01881210386003c09881f70006001414b812102ea3744068882b0bc204a42f785f3003a28744678373081e5592001c0030016001c006801501f2115c0b08093039e004200ac015002e249c0e08010802f0a7ca5140158002024c9428161087603fc015400d8016001c000800d012653f413e8496801b49a42fe85ff0002157400180130016001c0068355002a058404d83050482004c0058007004900561dc8035048100369348003001600042fe855d000e004c00681610772044401a809d0185003616c84968017000c009800b06e6008c2f98001004e077c8a18165250a51247fa89272456092c14c82a506ba0b8415484ec8017008c2f9800302ca1784000856b0ada0574010800b025200242f785f7003a1124158816b0aa64a149cb89e300f601e406792d10f8e1f240068f89005a3e941ae848901c60d0c7d790f31f2e266c7d5878900ce018433783c50cc22ffc00d400d8f921f1c0b2800106ea228c1ac820300820bc43f484bd03da038c17683151f7e00bc4a791ac801717cc00084350039000e0b180330be6000c51e801c8007000c00083710066058c2b58165091217dc0824001803e005400b80010066058c2b6800d02ca002c130834f12d5007e00b80010bee00ca00bc7bf001b00540058781160a000ca54893d02c60e1c01b800d000e024c0cb901708ae03ea00ac00505be004c00594890016005400280f5072a13a43df4015a5ba000c11080050016053415581e1002a0d1c6aa8393063e0dcc09c879d04c1005600a81e100160aac0a692dd0006088400b82c32a5a0c340f28772802f088400581b3000a055c9828d28802b002c15592dd002e00546724017829a099c00b4015844206cc002800b07e634a40ab400b8002000c165800b000a168c0e580230be6004c01d833f044200a41b9801f0276005c00a820d0182225448283410159007e00580050396004c01d822100520dcc2f785f70366000400182cb003e00f401c8d0f19ea333201ec00505120a1c39f811306560764a12401f801600140e585f7002600ec110802906e6) (q (ReplayFast.packedGroup 2 0xdd40c8807725ba243c0ea81ad1f9a2774011800903be024403c885506420e5c50b4009800a17cc44c800111fa0dc43cf8375032201dc2f7832713ba4b7448781d5035a3f340fd9285048a004c01185e106e601a408c8009063a10e40b589e30676038c0378eab04d6010a005c0010006001400388fd06e2) (ReplayFast.packedGroup 1 0x8197000600043df8001032e00640eb84371191000e21b80048003000c00285f70006001c0058129000a000447e83710f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33092 : (runProg 6 (evenMask 217) (s33092,get4 s33092 0) p33092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7655,(R u1 Z5 1)⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z5749,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2502 u110 110),Z6818,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u68 Z172 68),Z3722,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,(R Z5078 u106 106),Z1165,Z1165⟩,⟨Z2003,(R Z5833 u126 126),Z2003,Z2003⟩,⟨(R u53 Z2725 53),Z7001,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4124,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R (R Z5275 u106 106) u126 126),Z1337,Z1337⟩,⟨(R u46 Z2149 46),Z6210,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z2883 u64 64),Z7185,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4418,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1562 32),(R (R Z5584 u124 124) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6620,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7414 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7742 u30 30),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R Z4642 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R (R Z5766 u106 106) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2600,Z6850,Z2600,Z2600⟩⟩,⟨⟨(R u14 Z243 14),Z3778,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u32 Z1187 32),(R Z5148 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2024,(R (R Z5866 u124 124) u126 126),Z2024,Z2024⟩,⟨(R u117 Z2747 117),Z7059,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4174,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1386 91),(R Z5305 u126 126),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2222,(R Z6300 u16 16),Z2222,Z2222⟩,⟨(R u57 Z2914 57),Z7239,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4504 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5675,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6719,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7441 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3594,Z7810,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,Z4679,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R Z5782 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2645,(R Z6907 u30 30),Z2645,Z2645⟩⟩,⟨⟨Z317,Z3828,Z317,Z317⟩,⟨(R Z1234 u96 96),(R Z5176 u126 126),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2055,Z6018,Z2055,Z2055⟩,⟨(R u53 Z2763 53),Z7084,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4215 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),(R (R Z5380 u106 106) u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2245,Z6350,Z2245,Z2245⟩,⟨(R u121 Z2936 121),(R Z7294 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z899,Z4538,Z899,Z899⟩,⟨Z1729,(R Z5702 u124 124),Z1729,Z1729⟩,⟨(R u15 Z2421 15),Z6743,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u128 (R (R Z3314 u96 96) u126 126) 128),(R Z7469 u16 16),(R u128 (R (R Z3314 u96 96) u126 126) 128),(R u128 (R (R Z3314 u96 96) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1127,(R Z4714 u126 126),Z1127,Z1127⟩,⟨Z1966,Z5801,Z1966,Z1966⟩,⟨Z2691,(R Z6940 u16 16),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1308,(R Z5248 u106 106),Z1308,Z1308⟩,⟨Z2081,Z6114,Z2081,Z2081⟩,⟨(R u53 Z2821 53),(R Z7128 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4283,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1496,(R Z5545 u106 106),Z1496,Z1496⟩,⟨(R (R Z2292 u106 106) u124 124),Z6470,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2952 57),Z7344,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4572 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1787,(R Z5722 u124 124),Z1787,Z1787⟩,⟨Z2454,Z6776,Z2454,Z2454⟩,⟨Z3373,(R Z7594 u30 30),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7679,(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R Z4616 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5753 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6823,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,Z5127,Z1172,Z1172⟩,⟨Z2008,(R Z5837 u126 126),Z2008,Z2008⟩,⟨(R u53 Z2732 53),Z7006,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z436,Z4142,Z436,Z436⟩,⟨(R u91 Z1368 91),Z5288,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R u128 Z2894 128),(R Z7193 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R Z4474 u106 106),(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R u15 Z1569 15),Z5659,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u46 Z2356 46),Z6646,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3072,(R (R Z7424 u16 16) u30 30),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7754 u30 30),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4646,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R Z5770 u106 106),Z1871,Z1871⟩,⟨Z2606,Z6871,Z2606,Z2606⟩⟩,⟨⟨Z270,Z3786,Z270,Z270⟩,⟨(R u32 Z1200 32),(R Z5152 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2028,Z5954,Z2028,Z2028⟩,⟨(R u117 Z2751 117),(R Z7068 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4182 u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1390 91),(R Z5338 u126 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2228,(R (R Z6312 u16 16) u30 30),Z2228,Z2228⟩,⟨(R u57 Z2920 57),(R Z7252 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4508 u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z5684 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2407,Z6724,Z2407,Z2407⟩,⟨(R Z3234 u64 64),(R (R Z7447 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,Z7825,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R Z4686 u126 126),Z1113,Z1113⟩,⟨Z1924,(R (R (R Z5786 u106 106) u124 124) u126 126),Z1924,Z1924⟩,⟨Z2658,(R Z6917 u16 16),Z2658,Z2658⟩⟩,⟨⟨Z330,Z3835,Z330,Z330⟩,⟨(R u57 Z1254 57),Z5183,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2060,(R Z6041 u16 16),Z2060,Z2060⟩,⟨(R u117 Z2785 117),Z7104,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4234,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1469 u30 30),(R Z5410 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2254,Z6384,Z2254,Z2254⟩,⟨(R u121 Z2940 121),(R Z7298 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z911,(R Z4548 u126 126),Z911,Z911⟩,⟨Z1738,(R Z5707 u126 126),Z1738,Z1738⟩,⟨Z2432,Z6755,Z2432,Z2432⟩,⟨Z3325,(R Z7477 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1132,(R (R Z4724 u124 124) u126 126),Z1132,Z1132⟩,⟨Z1973,(R Z5809 u126 126),Z1973,Z1973⟩,⟨Z2698,Z6947,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z373 68),Z3877,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1320,Z5259,Z1320,Z1320⟩,⟨(R u57 Z2089 57),Z6142,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2835 117),(R Z7134 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4308 u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1531,(R (R Z5549 u106 106) u126 126),Z1531,Z1531⟩,⟨Z2332,Z6482,Z2332,Z2332⟩,⟨(R u57 Z2956 57),Z7363,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z966,(R (R Z4580 u106 106) u124 124),Z966,Z966⟩,⟨Z1796,Z5726,Z1796,Z1796⟩,⟨(R u46 Z2465 46),(R Z6782 u16 16),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3384,(R Z7633 u30 30),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7695 u30 30),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z4624,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5757 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2576,Z6830,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z208 65),Z3738,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,Z5133,Z1177,Z1177⟩,⟨Z2012,(R (R Z5850 u124 124) u126 126),Z2012,Z2012⟩,⟨(R u117 Z2738 117),Z7028,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4150 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1374 91),(R Z5296 u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2207,Z6246,Z2207,Z2207⟩,⟨(R u128 Z2899 128),(R Z7197 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4482,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1594,(R Z5664 u106 106),Z1594,Z1594⟩,⟨(R u46 Z2360 46),Z6664,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3078 u64 64),(R Z7429 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3564,Z7779,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4662 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R Z5774 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2610,Z6889,Z2610,Z2610⟩⟩,⟨⟨(R Z279 u78 78),Z3799,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1218,(R Z5156 u106 106),Z1218,Z1218⟩,⟨Z2033,(R Z5970 u16 16),Z2033,Z2033⟩,⟨(R u53 Z2755 53),(R (R Z7072 u16 16) u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4189,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5365,Z1394,Z1394⟩,⟨Z2236,(R Z6322 u16 16),Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z7260,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z882,(R Z4516 u106 106),Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5691 u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,Z6732,Z2413,Z2413⟩,⟨(R u128 Z3244 128),(R Z7453 u16 16),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3619,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1119,Z4694,Z1119,Z1119⟩,⟨(R u46 Z1938 46),Z5790,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨Z2665,(R Z6932 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5192 u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2068,Z6068,Z2068,Z2068⟩,⟨(R u53 Z2807 53),Z7113,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R Z4244 u124 124),(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1473,(R Z5522 u106 106),Z1473,Z1473⟩,⟨Z2266,Z6430,Z2266,Z2266⟩,⟨(R u121 Z2944 121),(R Z7302 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4556 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1761,(R Z5711 u106 106),Z1761,Z1761⟩,⟨Z2439,(R Z6764 u16 16),Z2439,Z2439⟩,⟨Z3341,Z7499,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3690,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R Z4731 u126 126),Z1151,Z1151⟩,⟨Z1977,(R Z5816 u126 126),Z1977,Z1977⟩,⟨(R Z2713 u124 124),Z6965,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1327,(R Z5266 u126 126),Z1327,Z1327⟩,⟨(R u121 Z2123 121),Z6172,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2845 117),Z7150,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4387,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z5557 u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R Z2342 u110 110),(R Z6542 u30 30),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3000 57),Z7390,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4584 u106 106) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5731,Z1805,Z1805⟩,⟨Z2487,(R Z6786 u16 16),Z2487,Z2487⟩,⟨Z3417,(R Z7643 u30 30),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7715,(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),Z4636,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z5762 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,(R Z6840 u30 30),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3759,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨Z2018,(R Z5858 u126 126),Z2018,Z2018⟩,⟨(R u117 Z2742 117),Z7050,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4166,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1379 91),(R Z5300 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2215,Z6270,Z2215,Z2215⟩,⟨(R u128 Z2903 128),Z7212,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4496,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5668 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6684,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7435 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3586,Z7794,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1098 u30 30),Z4672,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1905 117),(R Z5778 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2634,Z6898,Z2634,Z2634⟩⟩,⟨⟨(R u15 Z290 15),Z3809,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1230 u96 96),Z5164,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2051,Z5998,Z2051,Z2051⟩,⟨(R u53 Z2759 53),(R Z7077 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4206,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1412 32),(R Z5374 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2240,(R Z6330 u16 16),Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z7275,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z890,Z4524,Z890,Z890⟩,⟨Z1715,(R Z5696 u126 126),Z1715,Z1715⟩,⟨(R u15 Z2417 15),(R Z6738 u30 30),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3263,(R Z7458 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3635,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1123,(R Z4701 u126 126),Z1123,Z1123⟩,⟨Z1954,Z5795,Z1954,Z1954⟩,⟨Z2670,(R (R Z6936 u16 16) u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z347 4),Z3862,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z5225 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2073,Z6092,Z2073,Z2073⟩,⟨(R u53 Z2817 53),Z7120,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4249,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1481,Z5538,Z1481,Z1481⟩,⟨Z2275,(R Z6456 u30 30),Z2275,Z2275⟩,⟨(R u57 Z2948 57),Z7329,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z943 u27 27),(R Z4566 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1765,Z5717,Z1765,Z1765⟩,⟨(R Z2450 u79 79),Z6771,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,Z5065,Z1158,Z1158⟩,⟨Z1995,(R Z5826 u126 126),Z1995,Z1995⟩,⟨(R Z2717 u124 124),Z6979,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z5271 u106 106),Z1331,Z1331⟩,⟨(R Z2131 u106 106),(R Z6196 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,Z7165,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z718 15),Z4406,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1555 32),(R Z5570 u126 126),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2347,Z6592,Z2347,Z2347⟩,⟨(R u57 Z3011 57),(R (R Z7401 u16 16) u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z986 4),Z4592,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R Z5741 u126 126),Z1815,Z1815⟩,⟨(R u128 Z2497 128),(R Z6796 u30 30),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3427,(R Z7647 u30 30),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z7657,(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R Z4610 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R (R Z5750 u124 124) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6819 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3725,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1166,Z5103,Z1166,Z1166⟩,⟨Z2004,Z5834,Z2004,Z2004⟩,⟨(R u53 Z2726 53),Z7002,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4126,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5276 u106 106),Z1338,Z1338⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨(R u128 Z2890 128),(R Z7190 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4419,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5586 u126 126),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u46 Z2353 46),Z6630,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z3039 121),(R Z7417 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7743 u30 30),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R Z4643 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R Z5767 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2601,Z6851,Z2601,Z2601⟩⟩,⟨⟨(R u14 Z248 14),Z3780,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u32 Z1190 32),(R Z5149 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2025,(R Z5868 u126 126),Z2025,Z2025⟩,⟨(R u117 Z2748 117),Z7062,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z522 91),Z4175,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1387 91),(R Z5308 u126 126),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2223,(R Z6302 u16 16),Z2223,Z2223⟩,⟨(R u57 Z2916 57),Z7245,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4505 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5678 u126 126),Z1659,Z1659⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3211,(R Z7442 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3595,Z7818,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1107,Z4680,Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R (R Z5783 u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2647,Z6908,Z2647,Z2647⟩⟩,⟨⟨Z323,Z3829,Z323,Z323⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨Z2056,Z6022,Z2056,Z2056⟩,⟨(R u117 Z2780 117),(R Z7085 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4223,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5385,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2248,Z6370,Z2248,Z2248⟩,⟨(R u121 Z2937 121),(R Z7295 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z901,(R Z4542 u124 124),Z901,Z901⟩,⟨Z1734,(R Z5703 u126 126),Z1734,Z1734⟩,⟨Z2428,Z6745,Z2428,Z2428⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7471 u16 16),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1128,(R (R Z4721 u124 124) u126 126),Z1128,Z1128⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨Z2692,(R Z6941 u16 16),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u30 30),Z5254,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2082,Z6122,Z2082,Z2082⟩,⟨(R u53 Z2822 53),(R Z7129 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4289,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1497,(R Z5546 u106 106),Z1497,Z1497⟩,⟨(R (R Z2294 u106 106) u124 124),Z6471,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z2953 57),Z7350,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z956,(R Z4574 u106 106),Z956,Z956⟩,⟨Z1788,(R Z5723 u126 126),Z1788,Z1788⟩,⟨(R u46 Z2455 46),(R Z6779 u16 16),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,Z7685,(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z4618,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5754 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6824,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3733,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R Z5128 u106 106),Z1174,Z1174⟩,⟨Z2009,(R Z5841 u126 126),Z2009,Z2009⟩,⟨(R u53 Z2735 53),Z7009,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,⟨(R u91 Z1370 91),(R Z5289 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2194,Z6226,Z2194,Z2194⟩,⟨(R u128 Z2896 128),(R Z7194 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4476 u106 106),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u15 Z1573 15),(R Z5661 u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6654,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R Z3073 u64 64),(R Z7425 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R Z7760 u30 30),Z35⟩,⟨(R u117 Z1064 117),Z4647,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),(R (R Z5771 u106 106) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2607,Z6876,Z2607,Z2607⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1202 32),(R Z5153 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2029,Z5958,Z2029,Z2029⟩,⟨(R u117 Z2752 117),(R Z7069 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4184 u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1391 91),(R Z5353 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2232,(R Z6314 u16 16),Z2232,Z2232⟩,⟨(R u57 Z2921 57),(R Z7254 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z859,Z4510,Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5685 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2408 15),Z6725,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3235 u64 64),(R (R Z7448 u16 16) u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,Z7834,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z4687 u126 126),Z1114,Z1114⟩,⟨(R u46 Z1926 46),(R (R Z5787 u106 106) u124 124),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2660,(R Z6922 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R Z332 u79 79),Z3837,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5185 u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2061,(R Z6042 u16 16),Z2061,Z2061⟩,⟨(R u117 Z2786 117),(R Z7108 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4238,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1470 u30 30),(R Z5413 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2256,Z6394,Z2256,Z2256⟩,⟨(R u121 Z2941 121),(R Z7299 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z913,Z4550,Z913,Z913⟩,⟨Z1744,(R Z5708 u106 106),Z1744,Z1744⟩,⟨Z2433,Z6756,Z2433,Z2433⟩,⟨Z3331,(R Z7480 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R Z4726 u124 124),Z1135,Z1135⟩,⟨(R Z1974 u110 110),(R Z5812 u126 126),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2699,Z6953,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z377 68),Z3879,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,Z5260,Z1322,Z1322⟩,⟨(R u57 Z2095 57),Z6145,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2836 117),Z7139,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z657 14),Z4310,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5550 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2334,Z6486,Z2334,Z2334⟩,⟨(R u121 Z2981 121),Z7367,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z970,(R (R Z4581 u106 106) u126 126),Z970,Z970⟩,⟨Z1797,Z5727,Z1797,Z1797⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6783 u16 16) u30 30),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3385,Z7635,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7702,(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z4628,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R (R Z5758 u106 106) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z6831,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z212 65),Z3739,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z5134,Z1178,Z1178⟩,⟨Z2013,(R Z5851 u124 124),Z2013,Z2013⟩,⟨(R u117 Z2739 117),(R Z7038 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4154,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1375 91),Z5297,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2210,(R Z6256 u30 30),Z2210,Z2210⟩,⟨(R u128 Z2900 128),(R Z7199 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4491,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1597 91),(R Z5665 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6666,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7431 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,Z7784,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1070,(R Z4666 u126 126),Z1070,Z1070⟩,⟨(R u53 Z1891 53),(R Z5775 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2611,Z6890,Z2611,Z2611⟩⟩,⟨⟨(R Z280 u78 78),Z3801,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1221,Z5157,Z1221,Z1221⟩,⟨Z2034,(R Z5972 u16 16),Z2034,Z2034⟩,⟨(R u53 Z2756 53),(R Z7073 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4190,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),(R Z5371 u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2237,(R Z6324 u16 16),Z2237,Z2237⟩,⟨(R u57 Z2929 57),Z7262,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z885,Z4518,Z885,Z885⟩,⟨Z1706,Z5693,Z1706,Z1706⟩,⟨(R u15 Z2414 15),(R Z6733 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3245 128),(R Z7454 u16 16),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3620,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1120,Z4696,Z1120,Z1120⟩,⟨(R u46 Z1939 46),Z5791,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2666,(R Z6933 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5198 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2070,Z6077,Z2070,Z2070⟩,⟨(R u53 Z2808 53),Z7115,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4245 u126 126),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1475,(R Z5530 u126 126),Z1475,Z1475⟩,⟨Z2267,Z6432,Z2267,Z2267⟩,⟨(R u121 Z2945 121),(R Z7304 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z940,(R Z4560 u106 106),Z940,Z940⟩,⟨(R Z1762 u106 106),(R Z5713 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2441,Z6767,Z2441,Z2441⟩,⟨Z3351,(R Z7502 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R Z4732 u126 126),Z1153,Z1153⟩,⟨Z1982,(R Z5820 u124 124),Z1982,Z1982⟩,⟨(R Z2714 u124 124),(R Z6972 u30 30),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5268 u106 106),Z1328,Z1328⟩,⟨(R u121 Z2125 121),(R Z6174 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2846 117),Z7155,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4390,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5564 u126 126),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R Z2344 u110 110),(R Z6560 u30 30),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3001 57),Z7395,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4586 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5734,Z1808,Z1808⟩,⟨(R u128 Z2488 128),(R Z6787 u16 16),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3420,(R Z7644 u30 30),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7724,(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z4638 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z5763 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2597,(R Z6842 u30 30),Z2597,Z2597⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5138 u106 106),Z1182,Z1182⟩,⟨Z2021,(R (R Z5860 u124 124) u126 126),Z2021,Z2021⟩,⟨(R u117 Z2743 117),(R Z7053 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z4167,Z493,Z493⟩,⟨(R u91 Z1381 91),(R Z5301 u126 126),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2217,Z6284,Z2217,Z2217⟩,⟨Z2904,Z7224,Z2904,Z2904⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4498,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5669 u106 106) u124 124),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u46 Z2365 46),Z6713,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7436 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3589,Z7797,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u30 30),Z4674,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1907 117),(R Z5779 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,Z6901,Z2635,Z2635⟩⟩,⟨⟨(R u15 Z296 15),Z3823,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1231,Z5168,Z1231,Z1231⟩,⟨Z2052,Z6002,Z2052,Z2052⟩,⟨(R u53 Z2760 53),(R Z7079 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4208,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1413 32),(R Z5375 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2241,(R Z6338 u16 16),Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z7280,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z891,Z4526,Z891,Z891⟩,⟨Z1718,Z5698,Z1718,Z1718⟩,⟨Z2418,Z6739,Z2418,Z2418⟩,⟨(R u128 Z3298 128),(R Z7459 u16 16),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3637,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1124,(R Z4702 u126 126),Z1124,Z1124⟩,⟨Z1957,Z5798,Z1957,Z1957⟩,⟨Z2671,(R Z6937 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z353 4),Z3864,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5228,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,Z6094,Z2076,Z2076⟩,⟨(R u53 Z2818 53),Z7122,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z644,Z4250,Z644,Z644⟩,⟨Z1485,(R Z5540 u126 126),Z1485,Z1485⟩,⟨(R (R Z2289 u106 106) u124 124),Z6462,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2949 57),(R Z7333 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4568 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1773,Z5719,Z1773,Z1773⟩,⟨(R Z2451 u79 79),Z6772,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3357,(R Z7568 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3708,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1160,(R Z5071 u126 126),Z1160,Z1160⟩,⟨Z1998,Z5827,Z1998,Z1998⟩,⟨(R Z2718 u124 124),Z6980,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3955,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R Z5272 u106 106),Z1334,Z1334⟩,⟨Z2140,Z6200,Z2140,Z2140⟩,⟨Z2878,(R Z7173 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z719 15),(R Z4410 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5575 u126 126),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u46 Z2349 46),Z6610,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3013 57),(R Z7402 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z987 4),Z4596,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R Z5744 u124 124),Z1816,Z1816⟩,⟨Z2498,Z6800,Z2498,Z2498⟩,⟨Z3428,(R Z7649 u30 30),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7661,(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R Z4613 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5751 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6820,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3726,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R Z5105 u106 106),Z1167,Z1167⟩,⟨Z2005,(R (R Z5835 u124 124) u126 126),Z2005,Z2005⟩,⟨(R u53 Z2728 53),Z7003,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4134,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5278,Z1339,Z1339⟩,⟨(R u46 Z2154 46),Z6214,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2891,(R Z7191 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z724 15),Z4470,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1567 15),(R Z5653 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u46 Z2354 46),Z6634,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7420 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R Z7749 u30 30),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R Z4644 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),(R Z5768 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2602,Z6853,Z2602,Z2602⟩⟩,⟨⟨Z251,Z3783,Z251,Z251⟩,⟨(R u32 Z1191 32),(R Z5150 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2026,(R (R Z5869 u124 124) u126 126),Z2026,Z2026⟩,⟨(R u117 Z2749 117),Z7063,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z523,Z4176,Z523,Z523⟩,⟨(R u91 Z1388 91),(R (R Z5310 u124 124) u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2224,(R Z6306 u16 16),Z2224,Z2224⟩,⟨(R u57 Z2917 57),(R Z7248 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4506 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5680,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,(R Z6721 u30 30),Z2402,Z2402⟩,⟨(R Z3232 u64 64),(R (R Z7444 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3596,Z7821,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R Z4684 u124 124),Z1108,Z1108⟩,⟨(R u117 Z1917 117),(R (R Z5784 u106 106) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2648,Z6910,Z2648,Z2648⟩⟩,⟨⟨(R Z328 u79 79),Z3830,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R Z5181 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z6034,Z2058,Z2058⟩,⟨(R u117 Z2782 117),Z7087,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4226,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R Z5395 u126 126),Z1447,Z1447⟩,⟨Z2250,Z6377,Z2250,Z2250⟩,⟨(R u121 Z2938 121),(R Z7296 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z905,(R Z4545 u126 126),Z905,Z905⟩,⟨Z1735,Z5704,Z1735,Z1735⟩,⟨Z2429,(R Z6749 u16 16),Z2429,Z2429⟩,⟨(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),(R Z7474 u16 16),(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,(R (R Z4722 u124 124) u126 126),Z1129,Z1129⟩,⟨(R Z1971 u110 110),(R Z5804 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2693,(R Z6943 u16 16),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1314 u30 30),(R Z5256 u126 126),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2083,(R Z6132 u30 30),Z2083,Z2083⟩,⟨(R u117 Z2833 117),(R Z7131 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4294,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1498,(R Z5547 u106 106),Z1498,Z1498⟩,⟨(R u46 Z2299 46),Z6474,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2954 57),(R Z7359 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4577 u106 106) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1789,Z5724,Z1789,Z1789⟩,⟨(R u46 Z2456 46),(R Z6780 u16 16),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3378,Z7615,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R Z7688 u30 30),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z4620,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5755 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6826,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3735,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,Z5130,Z1175,Z1175⟩,⟨Z2010,(R Z5844 u124 124),Z2010,Z2010⟩,⟨(R u53 Z2736 53),Z7010,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4144,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1372 91),(R Z5290 u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2196,(R Z6234 u16 16),Z2196,Z2196⟩,⟨Z2897,(R Z7195 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4478,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u91 Z1590 91),Z5662,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6656,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R Z3074 u64 64),(R Z7426 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,Z7773,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4648,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1877 53),(R (R Z5772 u106 106) u126 126),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2608,Z6885,Z2608,Z2608⟩⟩,⟨⟨(R Z276 u78 78),Z3789,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1205,(R (R Z5154 u106 106) u124 124),Z1205,Z1205⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨Z2753,(R Z7070 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z546,Z4186,Z546,Z546⟩,⟨(R u91 Z1392 91),(R Z5361 u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2233,(R Z6316 u16 16),Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z7257,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z864,Z4512,Z864,Z864⟩,⟨(R u65 Z1698 65),Z5686,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2410 15),Z6728,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3237,(R (R Z7450 u16 16) u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3616,Z7835,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z4688 u126 126),Z1116,Z1116⟩,⟨(R u46 Z1935 46),(R (R Z5788 u106 106) u126 126),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2661,Z6923,Z2661,Z2661⟩⟩,⟨⟨(R Z333 u79 79),Z3841,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5188 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2064,(R Z6044 u16 16),Z2064,Z2064⟩,⟨(R u117 Z2789 117),Z7109,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4240,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u30 30),(R (R Z5415 u124 124) u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2258,Z6402,Z2258,Z2258⟩,⟨(R u121 Z2942 121),(R Z7300 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z914,Z4552,Z914,Z914⟩,⟨Z1750,(R Z5709 u106 106),Z1750,Z1750⟩,⟨Z2435,Z6759,Z2435,Z2435⟩,⟨Z3337,(R Z7481 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z4729 u126 126),Z1137,Z1137⟩,⟨(R Z1975 u110 110),Z5813,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2704,(R Z6961 u30 30),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,Z5261,Z1325,Z1325⟩,⟨(R u57 Z2100 57),Z6146,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2843 117),Z7140,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4311,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R (R Z1548 u96 96) u126 126),Z5551,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2336,Z6509,Z2336,Z2336⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7385,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4582 u106 106) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,(R Z5729 u124 124),Z1802,Z1802⟩,⟨Z2485,(R Z6784 u16 16),Z2485,Z2485⟩,⟨Z3412,Z7637,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7706,(R u65 Z22 65)⟩,⟨Z1023,Z4630,Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5759 u106 106) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z6833,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z213 65),Z3741,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R Z5135 u124 124),Z1179,Z1179⟩,⟨Z2014,(R Z5852 u126 126),Z2014,Z2014⟩,⟨(R u117 Z2740 117),(R Z7043 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4158,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1376 91),Z5298,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2212,Z6260,Z2212,Z2212⟩,⟨Z2901,(R Z7200 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4492,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5666 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u46 Z2362 46),Z6678,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7432 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3570,Z7788,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R Z4668 u126 126),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R (R Z5776 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2613,(R Z6891 u30 30),Z2613,Z2613⟩⟩,⟨⟨Z281,Z3803,Z281,Z281⟩,⟨Z1224,(R Z5162 u124 124),Z1224,Z1224⟩,⟨Z2038,Z5982,Z2038,Z2038⟩,⟨(R u53 Z2757 53),(R Z7075 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4192,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1407 32),Z5372,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2238,(R Z6326 u16 16),Z2238,Z2238⟩,⟨(R u121 Z2930 121),Z7266,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z887,Z4520,Z887,Z887⟩,⟨Z1712,Z5694,Z1712,Z1712⟩,⟨Z2415,Z6736,Z2415,Z2415⟩,⟨(R u128 Z3246 128),(R Z7455 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3632,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1121,(R Z4698 u124 124),Z1121,Z1121⟩,⟨(R u46 Z1942 46),Z5792,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2667,(R Z6934 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5200,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2071,Z6078,Z2071,Z2071⟩,⟨(R u53 Z2809 53),(R Z7118 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4246 u126 126),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1476,(R Z5532 u106 106),Z1476,Z1476⟩,⟨Z2268,Z6442,Z2268,Z2268⟩,⟨Z2946,(R Z7305 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z941 u27 27),(R Z4562 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1763 u106 106),(R (R Z5715 u106 106) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2444,Z6768,Z2444,Z2444⟩,⟨Z3352,Z7506,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1154,Z5061,Z1154,Z1154⟩,⟨Z1984,(R Z5821 u126 126),Z1984,Z1984⟩,⟨Z2715,Z6973,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,(R Z5269 u106 106),Z1329,Z1329⟩,⟨(R u121 Z2126 121),(R Z6176 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2847 117),Z7156,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z716 15),Z4391,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z5565,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R Z2345 u110 110),(R Z6562 u30 30),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3002 57),(R Z7399 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4588 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5735 u124 124),Z1813,Z1813⟩,⟨Z2489,(R Z6788 u16 16),Z2489,Z2489⟩,⟨Z3422,(R Z7645 u30 30),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R Z7736 u30 30),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R Z4640 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z5764 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2598,(R Z6843 u30 30),Z2598,Z2598⟩⟩,⟨⟨Z225,Z3775,Z225,Z225⟩,⟨(R u32 Z1184 32),Z5139,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2022,(R Z5862 u126 126),Z2022,Z2022⟩,⟨(R u117 Z2744 117),Z7057,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4170,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1384 91),Z5303,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2219,(R Z6294 u16 16),Z2219,Z2219⟩,⟨(R u128 Z2905 128),(R Z7228 u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4499,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5670 u106 106) u126 126),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6715,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7438 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7800,Z88⟩,⟨(R Z1101 u30 30),Z4676,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1909 117),(R (R Z5780 u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2639,(R Z6902 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R u15 Z301 15),Z3826,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1232 u96 96),(R Z5170 u126 126),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2053,Z6006,Z2053,Z2053⟩,⟨(R u53 Z2761 53),(R Z7080 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4210,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u27 27),(R Z5378 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2242,(R Z6340 u16 16),Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z7290,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z895,Z4530,Z895,Z895⟩,⟨Z1720,(R Z5699 u124 124),Z1720,Z1720⟩,⟨(R u15 Z2419 15),Z6740,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u128 (R (R (R Z3312 u96 96) u124 124) u126 126) 128),(R Z7463 u16 16),(R u128 (R (R (R Z3312 u96 96) u124 124) u126 126) 128),(R u128 (R (R (R Z3312 u96 96) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,(R Z4704 u126 126),Z1125,Z1125⟩,⟨Z1962,(R Z5799 u124 124),Z1962,Z1962⟩,⟨Z2674,(R Z6938 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,(R Z5233 u126 126),Z1288,Z1288⟩,⟨Z2078,Z6102,Z2078,Z2078⟩,⟨(R u53 Z2819 53),Z7123,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z645,Z4252,Z645,Z645⟩,⟨Z1487,(R Z5543 u106 106),Z1487,Z1487⟩,⟨(R Z2290 u106 106),Z6466,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2950 57),Z7334,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4569 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1777,Z5720,Z1777,Z1777⟩,⟨(R Z2452 u79 79),Z6773,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3719,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,Z5072,Z1161,Z1161⟩,⟨Z2000,(R Z5829 u124 124),Z2000,Z2000⟩,⟨(R u53 Z2721 53),Z6983,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3971,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R Z5273 u106 106),Z1335,Z1335⟩,⟨Z2145,Z6204,Z2145,Z2145⟩,⟨(R Z2880 u64 64),(R Z7178 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4414 u126 126),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1557 32),(R Z5579 u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2350 46),Z6612,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3036 121),(R Z7408 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z989 4),Z4600,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R Z5745 u126 126),Z1817,Z1817⟩,⟨(R u128 Z2499 128),Z6812,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3430,(R Z7650 u30 30),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3462,Z7670,(R u1 Z10 1)⟩,⟨(R u68 Z1006 68),(R Z4614 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5752 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6821,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3729,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R Z5113 u126 126),Z1169,Z1169⟩,⟨Z2007,(R Z5836 u124 124),Z2007,Z2007⟩,⟨(R u53 Z2729 53),Z7004,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4141,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z5283 u126 126),Z1340,Z1340⟩,⟨Z2160,Z6222,Z2160,Z2160⟩,⟨(R u128 Z2893 128),(R (R Z7192 u16 16) u30 30),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4472,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1568,Z5655,Z1568,Z1568⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6642,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7423 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3538,(R Z7751 u30 30),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),Z4645,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),(R Z5769 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2604,Z6860,Z2604,Z2604⟩⟩,⟨⟨Z264,Z3784,Z264,Z264⟩,⟨(R u32 Z1197 32),(R Z5151 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2027,(R (R Z5872 u124 124) u126 126),Z2027,Z2027⟩,⟨(R u117 Z2750 117),Z7065,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4178 u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1389 91),(R Z5312 u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2226,(R (R Z6310 u16 16) u30 30),Z2226,Z2226⟩,⟨(R u57 Z2918 57),(R Z7250 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4507 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5681,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2405 15),Z6722,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3233 u64 64),(R (R Z7446 u16 16) u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,Z7824,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R Z4685 u126 126),Z1110,Z1110⟩,⟨Z1919,(R Z5785 u106 106),Z1919,Z1919⟩,⟨Z2649,Z6914,Z2649,Z2649⟩⟩,⟨⟨(R Z329 u79 79),Z3832,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1253 57),Z5182,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2059,Z6040,Z2059,Z2059⟩,⟨(R u117 Z2783 117),Z7095,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4230,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1459,(R Z5401 u126 126),Z1459,Z1459⟩,⟨Z2252,Z6382,Z2252,Z2252⟩,⟨(R u121 Z2939 121),(R (R Z7297 u16 16) u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z908,(R Z4546 u126 126),Z908,Z908⟩,⟨Z1736,(R (R Z5705 u124 124) u126 126),Z1736,Z1736⟩,⟨Z2430,(R Z6754 u30 30),Z2430,Z2430⟩,⟨Z3317,(R Z7476 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3651,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1130,(R (R Z4723 u124 124) u126 126),Z1130,Z1130⟩,⟨(R Z1972 u110 110),(R Z5805 u126 126),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2696,(R Z6944 u16 16),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R Z5258 u106 106),Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z6138,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),(R Z7132 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4306 u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1499,(R (R Z5548 u106 106) u124 124),Z1499,Z1499⟩,⟨Z2321,Z6476,Z2321,Z2321⟩,⟨(R u57 Z2955 57),Z7362,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4578 u106 106) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1790,Z5725,Z1790,Z1790⟩,⟨Z2459,(R Z6781 u16 16),Z2459,Z2459⟩,⟨Z3380,Z7620,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7692 u30 30),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z4622,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5756 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,(R Z6829 u30 30),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z207 65),Z3737,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z5131,Z1176,Z1176⟩,⟨Z2011,Z5849,Z2011,Z2011⟩,⟨(R u117 Z2737 117),Z7013,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z464,Z4146,Z464,Z464⟩,⟨(R u91 Z1373 91),(R Z5295 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2198,(R Z6236 u16 16),Z2198,Z2198⟩,⟨Z2898,(R Z7196 u16 16),Z2898,Z2898⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4480,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u91 Z1592 91),(R Z5663 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u46 Z2359 46),Z6662,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3075 u64 64),(R Z7428 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,Z7776,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4658,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1881 53),(R Z5773 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2609,(R Z6886 u16 16),Z2609,Z2609⟩⟩,⟨⟨Z277,Z3791,Z277,Z277⟩,⟨Z1212,(R (R Z5155 u106 106) u126 126),Z1212,Z1212⟩,⟨Z2032,Z5966,Z2032,Z2032⟩,⟨(R u53 Z2754 53),(R Z7071 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4187,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1393 91),(R Z5363 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2234,(R Z6318 u16 16),Z2234,Z2234⟩,⟨(R u57 Z2927 57),Z7259,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z879,(R Z4514 u106 106),Z879,Z879⟩,⟨(R u65 Z1700 65),(R Z5690 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2411 15),Z6731,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3243 128),(R (R Z7451 u16 16) u30 30),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3617,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1117,Z4689,Z1117,Z1117⟩,⟨Z1937,Z5789,Z1937,Z1937⟩,⟨Z2663,Z6929,Z2663,Z2663⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5190 u124 124) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2065,Z6054,Z2065,Z2065⟩,⟨Z2806,Z7112,Z2806,Z2806⟩⟩,⟨⟨Z599,(R Z4242 u124 124),Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z5417 u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2264,Z6425,Z2264,Z2264⟩,⟨(R u121 Z2943 121),(R Z7301 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z917,(R Z4554 u106 106),Z917,Z917⟩,⟨(R Z1760 u106 106),(R Z5710 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,⟨Z3339,(R Z7486 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1150,(R Z4730 u126 126),Z1150,Z1150⟩,⟨(R Z1976 u110 110),(R (R Z5814 u124 124) u126 126),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2705,Z6964,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,Z5263,Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z6162,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2844 117),Z7142,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4382 u106 106),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z5555,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2339,Z6522,Z2339,Z2339⟩,⟨Z2999,Z7389,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4583 u106 106) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5730 u126 126),Z1803,Z1803⟩,⟨(R u128 Z2486 128),(R Z6785 u16 16),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3413,Z7641,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7707,(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),Z4634,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5761 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2584,Z6836,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z214 65),Z3756,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,(R Z5136 u126 126),Z1180,Z1180⟩,⟨Z2016,(R Z5855 u126 126),Z2016,Z2016⟩,⟨(R u117 Z2741 117),Z7044,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4162,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1377 91),Z5299,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2213,Z6262,Z2213,Z2213⟩,⟨(R u128 Z2902 128),Z7206,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4494,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1611 32),(R Z5667 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6682,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7434 u16 16) u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3585,Z7789,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z4670,Z1088,Z1088⟩,⟨(R u117 Z1903 117),(R (R Z5777 u106 106) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2623,Z6892,Z2623,Z2623⟩⟩,⟨⟨(R u15 Z289 15),Z3806,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1229 u96 96),(R Z5163 u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2044,Z5994,Z2044,Z2044⟩,⟨(R u53 Z2758 53),(R Z7076 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4198,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,(R Z5373 u106 106),Z1409,Z1409⟩,⟨Z2239,(R Z6328 u16 16),Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z7269,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z888,Z4522,Z888,Z888⟩,⟨Z1713,(R Z5695 u124 124),Z1713,Z1713⟩,⟨(R u15 Z2416 15),Z6737,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 Z3247 128),(R Z7456 u16 16),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3633,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1122,(R Z4700 u124 124),Z1122,Z1122⟩,⟨Z1951,(R Z5794 u126 126),Z1951,Z1951⟩,⟨Z2668,(R Z6935 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5206 u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2072,Z6082,Z2072,Z2072⟩,⟨(R u53 Z2810 53),Z7119,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4248 u126 126),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1479,Z5534,Z1479,Z1479⟩,⟨Z2273,(R Z6454 u30 30),Z2273,Z2273⟩,⟨(R u57 Z2947 57),Z7317,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4564 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1764 u106 106),(R Z5716 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2449 u79 79),(R Z6769 u30 30),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3353,Z7536,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3694,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z5063 u106 106),Z1155,Z1155⟩,⟨Z1986,Z5822,Z1986,Z1986⟩,⟨(R Z2716 u124 124),Z6976,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R Z5270 u106 106),Z1330,Z1330⟩,⟨(R u121 Z2128 121),Z6186,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2848 117),Z7160,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4398,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1553,Z5568,Z1553,Z1553⟩,⟨(R Z2346 u110 110),Z6577,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3010 57),(R Z7400 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z984 4),Z4590,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5736 u126 126),Z1814,Z1814⟩,⟨(R u128 Z2490 128),(R Z6790 u16 16),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3424,(R Z7646 u30 30),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7738 u30 30),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R Z4641 u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),(R (R Z5765 u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2599,(R Z6845 u30 30),Z2599,Z2599⟩⟩,⟨⟨Z228,Z3776,Z228,Z228⟩,⟨Z1186,(R Z5146 u126 126),Z1186,Z1186⟩,⟨Z2023,(R Z5864 u126 126),Z2023,Z2023⟩,⟨(R u117 Z2745 117),(R Z7058 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4171,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1385 91),(R Z5304 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2220,(R Z6298 u16 16),Z2220,Z2220⟩,⟨Z2908,Z7235,Z2908,Z2908⟩⟩,⟨⟨Z811,(R Z4502 u124 124),Z811,Z811⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5671 u106 106),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z6716 u16 16),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7439 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3593,Z7805,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1104,Z4678,Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R (R Z5781 u106 106) u126 126),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2644,Z6904,Z2644,Z2644⟩⟩,⟨⟨Z304,Z3827,Z304,Z304⟩,⟨(R Z1233 u96 96),Z5171,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2054,Z6010,Z2054,Z2054⟩,⟨(R u53 Z2762 53),Z7083,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4214 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),(R (R Z5379 u106 106) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2243,(R Z6342 u16 16),Z2243,Z2243⟩,⟨(R u121 Z2935 121),(R Z7293 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z897,Z4534,Z897,Z897⟩,⟨Z1724,(R Z5700 u126 126),Z1724,Z1724⟩,⟨(R u15 Z2420 15),Z6742,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 (R (R (R Z3313 u96 96) u124 124) u126 126) 128),(R Z7468 u16 16),(R u128 (R (R (R Z3313 u96 96) u124 124) u126 126) 128),(R u128 (R (R (R Z3313 u96 96) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1126,Z4708,Z1126,Z1126⟩,⟨Z1963,(R Z5800 u126 126),Z1963,Z1963⟩,⟨Z2677,(R Z6939 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,Z5234,Z1302,Z1302⟩,⟨Z2079,(R Z6110 u16 16),Z2079,Z2079⟩,⟨(R u53 Z2820 53),Z7125,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4274 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1495,(R Z5544 u106 106),Z1495,Z1495⟩,⟨(R (R Z2291 u106 106) u124 124),Z6469,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2951 57),Z7340,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z950,(R Z4570 u106 106),Z950,Z950⟩,⟨Z1782,Z5721,Z1782,Z1782⟩,⟨(R Z2453 u79 79),Z6774,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3721,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,Z5076,Z1163,Z1163⟩,⟨Z2001,(R Z5830 u126 126),Z2001,Z2001⟩,⟨(R u53 Z2724 53),(R Z6998 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4122,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R (R Z5274 u106 106) u124 124),Z1336,Z1336⟩,⟨(R u46 Z2147 46),Z6206,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z2881 u64 64),Z7179,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4416 u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5582 u126 126),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u46 Z2351 46),Z6618,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z3037 121),(R Z7409 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z990 4),Z4602,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z5748 u126 126),Z1818,Z1818⟩,⟨(R u128 Z2500 128),Z6815,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3451,Z7652,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33092 ok33092)
