import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39792 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 846759199492243478) (lf 90117)) (node (lf 105014032031895) (lf 1135024762768031830) (lf 140752388227166) (lf 105014032031895)) (node (lf 16980091061) (lf 1135006070466281524) (lf 16980091061) (lf 16980091061)) (node (lf 1585318752055656480) (lf 138002669436984) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 1646745) (lf 3309929) (lf 6936804522011184791584) (lf 1646745)) (node (lf 3288670247) (lf 810734801861902366) (lf 3288670247) (lf 3288670247)) (node (lf 56630151028807) (lf 1026938369496236110) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056429) (lf 8559955859918876213260) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 1144001175697211422) (lf 1153018272770555942) (lf 1543675923)) (node (lf 105015105872015) (lf 98963563118636) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534031) (lf 1044959917515800588) (lf 52232104534031) (lf 52232104534031)) (node (lf 137454121795762) (lf 6936696425724523053070) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 12550660251) (lf 98965107114036) (lf 1153029269094957112) (lf 12550660251)) (node (lf 846777897163571364) (lf 918829986730311726) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5973401673) (lf 1022418281220735008) (lf 5973401673) (lf 5973401673)) (node (lf 3260681) (lf 8560081965106489327636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3211591) (lf 720660608948895770) (lf 1335431)) (node (lf 2214846481) (lf 1035953267547095140) (lf 2214846481) (lf 2214846481)) (node (lf 105015911243935) (lf 1135009369000886330) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132901) (lf 124807186972732) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476885643) (lf 3424627) (lf 7231979448788838760480) (lf 11476885643)) (node (lf 12416589993) (lf 918821192918990878) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1144052852273938510) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 6493992581253686394892) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243022085866012676) (lf 119855693643820) (lf 1153022671488221232) (lf 1243022085866012676)) (node (lf 7583703085) (lf 1035940071326973996) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 1022435872199081998) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 1153018271159943182) (lf 1040507) (lf 1040507))) (node (node (lf 10403094669) (lf 963872583899070522) (lf 7969849227131725791292) (lf 10403094669)) (node (lf 104465954128022) (lf 9371909855430677545006) (lf 104465954128022) (lf 104465954128022)) (node (lf 104576584816600607743361050) (lf 140752723378208) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 936857584076898324) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3473751) (lf 1153024869035114522) (lf 122887)) (node (lf 1351717) (lf 139646903238768) (lf 1351717) (lf 1351717)) (node (lf 4094042145) (lf 9371972912422530613306) (lf 4094042145) (lf 4094042145)) (node (lf 1071984270166999206) (lf 140752723673156) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 140751448309792) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 8486484145493424947230) (lf 12550758539) (lf 12550758539)) (node (lf 5302214723) (lf 1035947768579670106) (lf 5302214723) (lf 5302214723)) (node (lf 7584210991) (lf 7305739392490930634764) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671546515) (lf 810743599364210734) (lf 1153025970023153712) (lf 10671546515)) (node (lf 1482931) (lf 1035947767908483116) (lf 1482931) (lf 1482931)) (node (lf 14497235092) (lf 114359142211604) (lf 14497235092) (lf 14497235092)) (node (lf 1153060609606910140) (lf 114358739501070) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636831121435) (lf 963882479369502796) (lf 140750105575484) (lf 34636831121435)) (node (lf 34638576050203) (lf 7896044232040197341236) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604059) (lf 140752723410980) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 1153006177068728342) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335897) (lf 3440993) (lf 6789149504627947126816) (lf 335897)) (node (lf 1368103) (lf 6862972508620426952734) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 9371909871923351961676) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257833) (lf 140752723837016) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473615) (lf 86870478929950) (lf 936849888569131044) (lf 3288473615)) (node (lf 26941189316623) (lf 918829986595848236) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 1022398488668962828) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958563) (lf 140746884349964) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 1144009971790233646) (lf 999895880608481328) (lf 10805780631)) (node (lf 64325524299813) (lf 810743595673223214) (lf 64325524299813) (lf 64325524299813)) (node (lf 122610110882003) (lf 1022435872735952918) (lf 122610110882003) (lf 122610110882003)) (node (lf 1148555359906676926) (lf 6789122476433113088020) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 52231030431767) (lf 126452897726542) (lf 999913479639646276) (lf 52231030431767)) (node (lf 9224218816401005428890) (lf 1135006070466002996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418591) (lf 1022425978875985968) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522861) (lf 6789194535126662774806) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 1153025968278323222) (lf 155659)) (node (lf 122608365592731) (lf 1026940570734198874) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 7896125300132025040954) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 1130531062167699512) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3457387) (lf 8191183119025716002848) (lf 1006739467)) (node (lf 3825541157) (lf 837756397344473118) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 1144031961552699470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 6789077436038792790028) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 98959536521221) (lf 936853187238281254) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 102259816349740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879339945998) (lf 1022401787338113038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523800679) (lf 936836692953006094) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 1135006071204577332) (lf 999913478834339896) (lf 12550627467)) (node (lf 846777897163456660) (lf 9298077843139431333934) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777879) (lf 855771896774901792) (lf 1777879) (lf 1777879)) (node (lf 3195149) (lf 936849887495389204) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3375437) (lf 936838892781600794) (lf 1597579)) (node (lf 10805829785) (lf 1135032459483644004) (lf 10805829785) (lf 10805829785)) (node (lf 17114325167) (lf 8486466146488078221370) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 140752723607612) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 855771896305139744) (lf 9887652990688889487364)) (node (lf 1400875) (lf 981871586225799198) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1026938370301657174) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 1153011673955860492) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147925139) (lf 125353251864620) (lf 936852088397725744) (lf 12147925139)) (node (lf 97318457376912) (lf 119852807864364) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728707) (lf 140752723230734) (lf 1728707) (lf 1728707)) (node (lf 2089211) (lf 1153022669206519822) (lf 2089211) (lf 2089211))) (node (node (lf 12684894357) (lf 1035930177802911802) (lf 1153025970828460092) (lf 12684894357)) (node (lf 1515577) (lf 9371927869829187059758) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 1022418281489170468) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 140751448211476) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3227993) (lf 1153025968546758682) (lf 1171591)) (node (lf 55528894341157) (lf 783713199668428830) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969645944864) (lf 1135009369001164858) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1908841) (lf 1022439174492110918) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3539327) (lf 8560289137286418513952) (lf 87420906365067)) (node (lf 33538124898317) (lf 8486529181489698734110) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107521035) (lf 1144034160576168026) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 8560117989505461846028) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 95666437734446) (lf 1153029268558086192) (lf 1253401)) (node (lf 1532083) (lf 1035953265466703916) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1044959918052671508) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529118) (lf 999877188910809102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52229017165847) (lf 1026932874152804428) (lf 1153030369009254462) (lf 52229017165847)) (node (lf 94905178124558541550600218) (lf 837768494254080052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376054815) (lf 1022421580158320678) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 6789122477532624715798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3375461) (lf 8560036935707285307424) (lf 1187975)) (node (lf 10847144907794660253702) (lf 8043564129339985739806) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953940561512800755716) (lf 9298140910026889052236) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909421) (lf 140752387334238) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 981871589245796382) (lf 846766896073637924) (lf 9731956877)) (node (lf 34637770711055) (lf 1026916379263352876) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1022407284762116108) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 5903633721598635327502) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 98964972617780) (lf 7010609525898806263864) (lf 14563877013)) (node (lf 93091568025198314593337364) (lf 8486313017503677579310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 1022405086678351898) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 936836693355659284) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550765582) (lf 138547525812302) (lf 114362497597510) (lf 86441664369572614550765582)) (node (lf 4094124077) (lf 9298122882434240004148) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612319) (lf 1022435874480783408) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506479) (lf 936845489583030294) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 140751448227862) (lf 548883)) (node (lf 122608365592719) (lf 119854284357637) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 918836586081779770) (lf 8523341855) (lf 8523341855)) (node (lf 1892579) (lf 1022421581634715708) (lf 1892579) (lf 1892579))) (node (node (lf 2885902347) (lf 3408241) (lf 7231970441589584003104) (lf 2885902347)) (node (lf 7046897705) (lf 8486340030305348829214) (lf 7046897705) (lf 7046897705)) (node (lf 1035937878814244998) (lf 125351842578510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 6789122472035066576908) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 102263507337260) (lf 140751448358950) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 1035930175722176556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912656949392) (lf 1022413881966198798) (lf 114912656949392) (lf 114912656949392)) (node (lf 17248886969) (lf 6493992582353198022670) (lf 17248886969) (lf 17248886969))) (node (node (lf 102815008776331) (lf 1144013270459334708) (lf 999900278654992440) (lf 102815008776331)) (node (lf 12819308711) (lf 1035923578652573742) (lf 12819308711) (lf 12819308711)) (node (lf 1794139) (lf 1022425977802244128) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 1153022669609173012) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3359055) (lf 1153018271965249562) (lf 106501)) (node (lf 2617548835) (lf 126451354222599) (lf 2617548835) (lf 2617548835)) (node (lf 4228358201) (lf 8412697184591615311930) (lf 4228358201) (lf 4228358201)) (node (lf 57731273252903) (lf 124808529952830) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270329483268) (lf 3391869) (lf 936856485370560544) (lf 9887797121270329483268)) (node (lf 3959808043) (lf 1134993975838097438) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 9298194958719975735382) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 7010555458514021908492) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 8926396460) (lf 8560136023695180660784) (lf 1237015)) (node (lf 97318457376912) (lf 139646433083436) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 1022407285298987028) (lf 14430134419) (lf 14430134419)) (node (lf 68727329366109) (lf 1153024868229808142) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971266199692) (lf 1135009369000722437) (lf 972891881338503228) (lf 87971266199692)) (node (lf 12416622761) (lf 9371972905825460846638) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 1022424878559035428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 1153049057888632852) (lf 3293463) (lf 3293463)))) (node (node (node (lf 139271) (lf 3391835) (lf 140751448260634) (lf 139271)) (node (lf 99517145063587) (lf 86866653446174) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277955) (lf 981896874993238092) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 13959454812) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 6420178585566483398790) (lf 86870478651422) (lf 6936768495413189017636) (lf 6420178585566483398790)) (node (lf 33538124849165) (lf 1035914783230836766) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 9371981942711529554020) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 1153024868095590412) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 981880385338818606) (lf 972891880533196848) (lf 5972893719)) (node (lf 12550824083) (lf 126451354222636) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1022405086409916438) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457101795695841518534718) (lf 5903633724897170210836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 17044242358287) (lf 1135019265344110668) (lf 140751448555582) (lf 17044242358287)) (node (lf 105016045559963) (lf 7896125296833490157620) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 124808529756198) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7305631311597431685142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3539301) (lf 7231916398394055458848) (lf 1187973)) (node (lf 15503532199) (lf 9297942726354516951070) (lf 15503532199) (lf 15503532199)) (node (lf 15369543875) (lf 9298185946023162839116) (lf 15369543875) (lf 15369543875)) (node (lf 909387) (lf 5903597691702104670220) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 86868935032837) (lf 936856485638996004) (lf 10805715085)) (node (lf 91277957943850287122137102) (lf 1144009971319816236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 846753702403866636) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 8191029986742780477454) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 981883683739484212) (lf 8560136028093227171896) (lf 1269787)) (node (lf 101716973740197) (lf 837765193437495342) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1022425977399590938) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 936838892378947604) (lf 3326211) (lf 3326211))) (node (node (lf 122606352326811) (lf 981902375571374166) (lf 140750776664134) (lf 122606352326811)) (node (lf 68723570860077) (lf 9298140896832749518900) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144036915530088606) (lf 140749300326448) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3424565) (lf 1153018271696814102) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1153043560464629782) (lf 1335429)) (node (lf 8191210140627843072142) (lf 1135026961791287386) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216607263) (lf 981886979388588090) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 114361826566204) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624254603) (lf 3506545) (lf 846764697050382368) (lf 13624254603)) (node (lf 15637749927) (lf 918821190637289502) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 1135033558256894030) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 7305631306099873546252) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 9060335660) (lf 936849889374437424) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 112155421147180) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 1022424877082640398) (lf 1728595) (lf 1728595)) (node (lf 17181769912) (lf 1153012773601722382) (lf 17181769912) (lf 17181769912))) (node (node (lf 8043618172539877081226) (lf 918836587625283642) (lf 1153043562746331192) (lf 8043618172539877081226)) (node (lf 12819259543) (lf 8043744282121173909550) (lf 12819259543) (lf 12819259543)) (node (lf 52232909840411) (lf 124805307924512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 936853186030321684) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3490127) (lf 1153022670011826202) (lf 1155205)) (node (lf 11476983971) (lf 1144040758115811430) (lf 11476983971) (lf 11476983971)) (node (lf 4228325409) (lf 9371927876426256826426) (lf 4228325409) (lf 4228325409)) (node (lf 131407277777095) (lf 1022435875822960708) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918813498284261508) (lf 3506557) (lf 972891879459455008) (lf 918813498284261508)) (node (lf 11745452195) (lf 963857189192777758) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 8486529214475047567450) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999))) (node (node (lf 10256777031044749778950) (lf 138546786959367) (lf 936853187909369904) (lf 10256777031044749778950)) (node (lf 3557187619) (lf 117655261069356) (lf 3557187619) (lf 3557187619)) (node (lf 14564352149) (lf 846758100450377748) (lf 14564352149) (lf 14564352149)) (node (lf 14020088513050138345532) (lf 1153025967741452302) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 103364831641740) (lf 1144016568860000314) (lf 972880879779774524) (lf 103364831641740)) (node (lf 1515673) (lf 1144009971320356910) (lf 1515673) (lf 1515673)) (node (lf 8389369933) (lf 1022435873675477028) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 7305604289999667413014) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598021) (lf 3539291) (lf 7010501426313609642016) (lf 598021)) (node (lf 1026913085091496068) (lf 1035914782559272990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14161633475) (lf 1135019264605536332) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 127558584238184) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 783713206178758790) (lf 810734803405406238) (lf 792723700545093668) (lf 783713206178758790)) (node (lf 1433647) (lf 1144001175227334686) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 1144040757645934694) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657386792662138928) (lf 114358605283340) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3825475609) (lf 95665028186119) (lf 140751448440880) (lf 3825475609)) (node (lf 33538930286613) (lf 139646433361964) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 846759199962005526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773386943) (lf 8559964871516177481748) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 117656804573262) (lf 999903577189875774) (lf 52228882915343)) (node (lf 105015911211163) (lf 9298077846437966217268) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909873183) (lf 1022418282294476848) (lf 52232909873183) (lf 52232909873183)) (node (lf 3375405) (lf 8560009908611962896406) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3457383) (lf 792721501521838112) (lf 1253521)) (node (lf 15503581351) (lf 810734799580200990) (lf 15503581351) (lf 15503581351)) (node (lf 15369609413) (lf 1135019264605814860) (lf 15369609413) (lf 15369609413)) (node (lf 614443) (lf 1152999579327774732) (lf 614443) (lf 614443))) (node (node (lf 14027071633) (lf 1134993975837704197) (lf 1153043561404153892) (lf 14027071633)) (node (lf 97318524477583) (lf 963869282075574316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697804) (lf 124808529543180) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056371) (lf 936833394418073614) (lf 2056371) (lf 2056371))) (node (node (lf 10404224882845061103626) (lf 1035926879268028468) (lf 8560145035292481929272) (lf 10404224882845061103626)) (node (lf 103916265447589) (lf 8486340039101441851438) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 1022407286104293408) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3383707) (lf 7231916391796985692180) (lf 3383707) (lf 3383707))) (node (node (lf 105014166282383) (lf 117655261069317) (lf 140751985573976) (lf 105014166282383)) (node (lf 68723570810925) (lf 9371972909123995729972) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376103969) (lf 1022420481854636088) (lf 6376103969) (lf 6376103969)) (node (lf 3309881) (lf 8560117995003019984918) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 1153024868766679062) (lf 90119)) (node (lf 122606218076311) (lf 1135024762902249558) (lf 140753059315816) (lf 122606218076311)) (node (lf 138551150198964) (lf 1144013269855240244) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520355475488) (lf 1022435875017654328) (lf 193520355475488) (lf 193520355475488))) (node (node (lf 1646761) (lf 3342697) (lf 7010591498306157215776) (lf 1646761)) (node (lf 3825541159) (lf 9297969747952281223198) (lf 3825541159) (lf 3825541159)) (node (lf 47834057990211) (lf 1035945568885194830) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941707) (lf 5682272791614206427148) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 1144001175831429150) (lf 8560118003799113007142) (lf 1812111379)) (node (lf 131404458746023) (lf 1135006070465789996) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 140752723214348) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566565) (lf 7010483402019495477262) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698143899) (lf 1135006070465789957) (lf 936857586492817464) (lf 14698143899)) (node (lf 846777897163571348) (lf 7896125293534955274286) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 5973401625) (lf 846764697520144416) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 1153018271562596372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3260743) (lf 8191075029336124031002) (lf 1597575)) (node (lf 270367) (lf 1035953267681312868) (lf 270367) (lf 270367)) (node (lf 140200551866543) (lf 1144016568389845050) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 999902478013808700) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3473779) (lf 7305766425083811184672) (lf 13624369291)) (node (lf 15637815465) (lf 9298077834343338311710) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 981902374027870294) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 7010501415318493364236) (lf 7584194605) (lf 7584194605))) (node (node (lf 1243022086067363844) (lf 119852807585799) (lf 7010609521500759752752) (lf 1243022086067363844)) (node (lf 7583703081) (lf 112157702848556) (lf 7583703081) (lf 7583703081)) (node (lf 6107586579) (lf 124804099964942) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 7231952417295469838350) (lf 1007707) (lf 1007707))) (node (node (lf 12684845205) (lf 981886982408585274) (lf 855787289467928636) (lf 12684845205)) (node (lf 101167016493206) (lf 8486484154289517969454) (lf 101167016493206) (lf 101167016493206)) (node (lf 104576584825607806998102042) (lf 140754333990944) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 114359142154260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3490135) (lf 936853186432974874) (lf 188423)) (node (lf 29140078338083) (lf 139647037456496) (lf 29140078338083) (lf 29140078338083)) (node (lf 3825606689) (lf 1035930176393625658) (lf 3825606689) (lf 3825606689)) (node (lf 8781695141208057757862) (lf 124808530018374) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 999887084515459104) (lf 81605370723237347941498886)) (node (lf 837765199679471754) (lf 981871587702292510) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107553867) (lf 9298194960918998990938) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 936849886958518284) (lf 8523735143) (lf 8523735143))) (node (node (lf 118208171532435) (lf 810743599498428462) (lf 7305793455477668479024) (lf 118208171532435)) (node (lf 12550840499) (lf 119854284357676) (lf 12550840499) (lf 12550840499)) (node (lf 118761350267028) (lf 124808529608724) (lf 118761350267028) (lf 118761350267028)) (node (lf 140754468946108) (lf 999913476015767566) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 52229017165851) (lf 963882479503720524) (lf 1153043563014766652) (lf 52229017165851)) (node (lf 32439015923739) (lf 8043618184630142189620) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087583) (lf 1022413883576811558) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 6051252714582900473878) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598041) (lf 3473761) (lf 6936723457217891975200) (lf 598041)) (node (lf 10846892702916925472774) (lf 7527055295275178770462) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953832472922519257092) (lf 8412697194487219961932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241481) (lf 127558583386204) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731789) (lf 963857190602063902) (lf 8560118002699601379364) (lf 2214731789)) (node (lf 34637904994319) (lf 95662746484780) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 1022399588180606988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 1153043559793541132) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 1144009971924451374) (lf 140749300269104) (lf 12416393367)) (node (lf 64324987297813) (lf 7896017207143898185774) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1022439171270885398) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249067261) (lf 6936696429023057936404) (lf 17249067261) (lf 17249067261))) (node (node (lf 52231030431759) (lf 8926396494) (lf 140751448604740) (lf 52231030431759)) (node (lf 9224227823600260169882) (lf 1144013269854961716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364353055) (lf 114361021259824) (lf 69825364353055) (lf 69825364353055)) (node (lf 3359023) (lf 6936768487716607623190) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 936857584211116054) (lf 286731)) (node (lf 105014031999119) (lf 1026940570868416602) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 140752723574840) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3506539) (lf 8560118000500578123808) (lf 1812045835)) (node (lf 7046766629) (lf 7896044219945569435678) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 119854284357710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 8559964867118130970636) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 98964972404780) (lf 1153025969352065062) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 963872580610506796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 1022405085873045518) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800663) (lf 720654011879129102) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 1144013269854748677) (lf 1044949475108126776) (lf 14698111115)) (node (lf 12819308723) (lf 9371864819434403758126) (lf 12819308723) (lf 12819308723)) (node (lf 14564384921) (lf 1022421579755667488) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 828743701471100948) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3391821) (lf 7231916395095520575514) (lf 1597587)) (node (lf 10805829777) (lf 1144039658604183652) (lf 10805829777) (lf 10805829777)) (node (lf 17114325151) (lf 963872582355566650) (lf 17114325151) (lf 17114325151)) (node (lf 1044961022799544484) (lf 140754334220348) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 8191210140623480274976) (lf 9887797105876965343236)) (node (lf 3154485291) (lf 1026907583170592798) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 9298185951520720978006) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 936839991353720844) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147957909) (lf 125353386082348) (lf 7969840213335401267248) (lf 12147957909)) (node (lf 11879694504) (lf 125351037091884) (lf 11879694504) (lf 11879694504)) (node (lf 1728659) (lf 140754333843470) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 7010609502809062080526) (lf 2056411) (lf 2056411))) (node (node (lf 12684894349) (lf 1035930177937129530) (lf 936856487249608764) (lf 12684894349)) (node (lf 3825639465) (lf 8486529190285791756334) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868826) (lf 846766896543399972) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211543) (lf 1044916484390486036) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3277145) (lf 936856484967907354) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 810734797835304990) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441184869865881632) (lf 1144016568390123578) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243941) (lf 1044959921408114758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 96216999387275) (lf 86864371630085) (lf 1153043561135718432) (lf 96216999387275)) (node (lf 33538393350181) (lf 1026907583976079390) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 9372081016405773746266) (lf 13758980291) (lf 13758980291)) (node (lf 7449731119) (lf 1153022669072302092) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 95666571952174) (lf 936857585955946544) (lf 1677910037)) (node (lf 1466531) (lf 125351842578476) (lf 1466531) (lf 1466531)) (node (lf 48934106587207) (lf 1130531059751780372) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902529086) (lf 140747018567694) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121423) (lf 112159112429644) (lf 972891881472720958) (lf 34636831121423)) (node (lf 94905178115550791936065562) (lf 9297996781644673400884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604047) (lf 1022424878693253158) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 6936696430122569564182) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3391845) (lf 6789194540624220913696) (lf 1253511)) (node (lf 10847144907794593103878) (lf 8412499010814847860766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495683) (lf 9371927886321861476428) (lf 13490495683) (lf 13490495683)) (node (lf 893003) (lf 140752723886174) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 1026907585385365534) (lf 1153024869706203172) (lf 10805715087)) (node (lf 91276186993368266130636814) (lf 1035923578652311596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 1022408384273760268) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 6493929531958414721038) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 98965106835508) (lf 7231970454783723536440) (lf 12416458905)) (node (lf 93091568025196665124454420) (lf 810743597954924590) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1022407285701640218) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 720657310414012436) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615255) (lf 139646903238734) (lf 999913479773864006) (lf 88521357615255)) (node (lf 8389107771) (lf 9371909858729212428340) (lf 8389107771) (lf 8389107771)) (node (lf 140202699579551) (lf 124806381666352) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522863) (lf 792716003963699222) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1153040261929697302) (lf 77978150488493595035746308)) (node (lf 7010483411371519295630) (lf 119855693824090) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576082975) (lf 9298077849736501100602) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859779) (lf 882808887701962812) (lf 1859779) (lf 1859779))) (node (node (lf 9597722763) (lf 3441009) (lf 7305757417884556427296) (lf 9597722763)) (node (lf 11342766245) (lf 837756399626174494) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1135032458745249870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 6936696424625011425292) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 102263641554988) (lf 6936804530807277813808) (lf 14161207443)) (node (lf 1450033) (lf 102262098051116) (lf 1450033) (lf 1450033)) (node (lf 14027423888) (lf 1022418280012775438) (lf 14027423888) (lf 14027423888)) (node (lf 17248755897) (lf 936838891976294414) (lf 17248755897) (lf 17248755897))) (node (node (lf 120409073901723) (lf 918836583665713157) (lf 1044936275599786040) (lf 120409073901723)) (node (lf 12819308695) (lf 95665028448302) (lf 12819308695) (lf 12819308695)) (node (lf 52233044189211) (lf 124808529707040) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162383) (lf 936852086518677524) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3408207) (lf 7231952423892539605018) (lf 172037)) (node (lf 11208532131) (lf 126452897808486) (lf 11208532131) (lf 11208532131)) (node (lf 4228358193) (lf 8486484160886587736122) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798918) (lf 1022435875420307518) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731940491) (lf 3416479) (lf 8560172043696106668064) (lf 9731940491)) (node (lf 3154468875) (lf 1144001175227056158) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 9371981935014948159574) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 7231916387398939181068) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256524826167014998022) (lf 9060614188) (lf 1153024870511509552) (lf 10256524826167014998022)) (node (lf 11879645328) (lf 981902372551442476) (lf 11879645328) (lf 11879645328)) (node (lf 14698569923) (lf 1022408384810631188) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050675347548) (lf 936853185627668494) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 103364831690900) (lf 1135009369605242938) (lf 114361826508860) (lf 103364831690900)) (node (lf 12416622745) (lf 1035923579323858990) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 1022425978070679588) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 5903651740395191353366) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204807) (lf 3440987) (lf 6493992592248802672672) (lf 204807)) (node (lf 125906229436579) (lf 963857187447603230) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 1026932871938031692) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 15235416156) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 711647915559436422) (lf 783713199668314119) (lf 7010555471708161441828) (lf 711647915559436422)) (node (lf 90673421238059478307651620) (lf 9298194927933650157598) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 1135032458745348196) (lf 14698504331) (lf 14698504331)) (node (lf 1657386792662171752) (lf 936853185493450764) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214797333) (lf 1026916381478387758) (lf 114361021202480) (lf 2214797333)) (node (lf 1482805) (lf 1135033558256893996) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1022407285433204758) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304358887647) (lf 6493929535256949604372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 34636696870935) (lf 1144026464464650316) (lf 972881979291402302) (lf 34636696870935)) (node (lf 103916399648923) (lf 8043699249423435006004) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 1022435873809694758) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 936836693489877014) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3359079) (lf 7305703374689027883040) (lf 1253509)) (node (lf 11745419427) (lf 9371729702649489375262) (lf 11745419427) (lf 11745419427)) (node (lf 13758963909) (lf 9371972922318135263308) (lf 13758963909) (lf 13758963909)) (node (lf 909355) (lf 6493893502061884063756) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 86870344990750) (lf 114360215896100) (lf 11879456909)) (node (lf 105015240155307) (lf 837768490630152236) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062963875027697860) (lf 1022421578413490188) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111830139851395718072385586) (lf 1153003977508569102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 981883683873701940) (lf 1153024871048380472) (lf 50031738740763)) (node (lf 101716973740181) (lf 7896044228741662457902) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 124808529657882) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 6789194534027151147028) (lf 3416479) (lf 3416479))) (node (node (lf 88521357582479) (lf 1026938371710943318) (lf 1153043563685855302) (lf 88521357582479)) (node (lf 4094074925) (lf 9371927873127721943092) (lf 4094074925) (lf 4094074925)) (node (lf 139652943790238) (lf 140752723509296) (lf 139652943790238) (lf 139652943790238)) (node (lf 3473717) (lf 7231952421693516349462) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 6936696432321592819738) (lf 1597573)) (node (lf 8191210140077751713934) (lf 1135026961925505114) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 1026922976333381690) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 124808529936444) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403045515) (lf 3539313) (lf 8191201133424225517600) (lf 10403045515)) (node (lf 11879653541) (lf 7896125284738862252062) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 1144040757645852750) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 936836692818788364) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 117656670355500) (lf 828759094633889840) (lf 1220629)) (node (lf 3288719377) (lf 963882476215304236) (lf 3288719377) (lf 3288719377)) (node (lf 6107619411) (lf 1022425976594284558) (lf 6107619411) (lf 6107619411)) (node (lf 17181638840) (lf 6936768483318561112078) (lf 17181638840) (lf 17181638840))) (node (node (lf 10805797013) (lf 102263507501114) (lf 1153049060304551992) (lf 10805797013)) (node (lf 12013854871) (lf 8486466139891008454702) (lf 12013854871) (lf 12013854871)) (node (lf 104576584825608357357961290) (lf 1022439171941974048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 8560145015501272629268) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3539279) (lf 7010609509406131847194) (lf 1220741)) (node (lf 12013854883) (lf 1144040758250029158) (lf 12013854883) (lf 12013854883)) (node (lf 4228259873) (lf 8486529196882861523002) (lf 4228259873) (lf 4228259873)) (node (lf 128108608413863) (lf 124807723843652) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3539325) (lf 114359947460640) (lf 1171471)) (node (lf 12550791339) (lf 9298122870339612098590) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1026940569324912730) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1153018271025725452) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777031044682629126) (lf 138547525812268) (lf 855780692398161968) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 1135024762163740716) (lf 3557187603) (lf 3557187603)) (node (lf 14161584277) (lf 1022420479438716948) (lf 14161584277) (lf 14161584277)) (node (lf 114852565098911132447113276) (lf 936856484162600974) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 1144016568994218042) (lf 8191327249606954909756) (lf 1302559)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 124805576359972) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 936833394954944534) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204817) (lf 3318163) (lf 936838893184253984) (lf 204817)) (node (lf 8412526037914533249156) (lf 86868935147550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 1144026463994495052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960214593576) (lf 17181573219) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187857) (lf 837756401169678366) (lf 8560081973902582349860) (lf 1187857)) (node (lf 26941189349415) (lf 9372080983420424912926) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458639373) (lf 1144052852273938544) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792527921200) (lf 999913475881549836) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 5972959257) (lf 1135002771930857477) (lf 972874282710007856) (lf 5972959257)) (node (lf 31339638464533) (lf 1144052852273938476) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 1022424877619511318) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153061709118554334) (lf 936833394820726804) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 52231030431771) (lf 119855693643854) (lf 140750239793214) (lf 52231030431771)) (node (lf 9224227824150620029098) (lf 9371864822732938641460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451359) (lf 846773493613166640) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391789) (lf 1153009475603660822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3506535) (lf 8191147090228696973344) (lf 1384593)) (node (lf 8486285992611741450374) (lf 8043591150937750011934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1144026463994773580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 5903624713299868942348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027202705) (lf 1134993976442454046) (lf 6789194543922755797030) (lf 14027202705)) (node (lf 105015240155279) (lf 981883680853491756) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1022435872064864268) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 8191048001141289992206) (lf 1859795) (lf 1859795))) (node (node (lf 10404368998033136959498) (lf 1035926879402246196) (lf 1153025970560024632) (lf 10404368998033136959498)) (node (lf 103916265447573) (lf 837765195719196718) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917878962077846) (lf 1022408385615937568) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3178761) (lf 936845489448812564) (lf 3178761) (lf 3178761))) (node (node (lf 122606352326799) (lf 117656670568534) (lf 122059750096988) (lf 122606352326799)) (node (lf 12685107381) (lf 1035926877858742324) (lf 12685107381) (lf 12685107381)) (node (lf 6376071201) (lf 1022424879901212728) (lf 6376071201) (lf 6376071201)) (node (lf 3359035) (lf 1153022669743390742) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 936853186164539414) (lf 155655)) (node (lf 105014032031887) (lf 1144031962022789206) (lf 140751984623704) (lf 105014032031887)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (node (lf 193520355442720) (lf 124806918537272) (lf 193520355442720) (lf 193520355442720))) (node (node (lf 7379454317793767374980) (lf 3359083) (lf 7231952427191074488352) (lf 7379454317793767374980)) (node (lf 7046766631) (lf 9371756724247253647390) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 117655261069390) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 5903633720499123699724) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 95666437472300) (lf 7010609516003201613862) (lf 1812127763)) (node (lf 131403384938639) (lf 1144013269854748716) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879339946054) (lf 1022398488803180558) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389566517) (lf 7231844330904412749838) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 1135006071070359604) (lf 972891881070067768) (lf 12550627475)) (node (lf 828761849185206420) (lf 8043699246124900122670) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549287205854838808) (lf 1022420480244023328) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3326217) (lf 7010591491709087449108) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8560009910810986151962) (lf 1204363)) (node (lf 270361) (lf 125353251962980) (lf 270361) (lf 270361)) (node (lf 140200551866527) (lf 8043744288718243676218) (lf 140200551866527) (lf 140200551866527)) (node (lf 1062977070778040516) (lf 1044938474623098940) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 936853186835628064) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 9371864810638310735902) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 9298140915524447191126) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 7231862344203410636812) (lf 8389501029) (lf 8389501029))) (node (node (lf 12147925139) (lf 119855827861548) (lf 7231970450385677025328) (lf 12147925139)) (node (lf 7583703057) (lf 1135019264605519916) (lf 7583703057) (lf 7583703057)) (node (lf 1761491) (lf 1022439170734014478) (lf 1761491) (lf 1761491)) (node (lf 1007675) (lf 936849887092736014) (lf 1007675) (lf 1007675))) (node (node (lf 12684845197) (lf 1026922978548154426) (lf 8191210156016643063868) (lf 12684845197)) (node (lf 104465954029718) (lf 981880383795314734) (lf 104465954029718) (lf 104465954029718)) (node (lf 122610245066907) (lf 1022408385884373028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 999913476418420756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3178841) (lf 8191210137324945391642) (lf 319495)) (node (lf 29140078370853) (lf 1144052852743716988) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441185969646010416) (lf 9298194943326812946490) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1044962122311188646) (lf 1022435875957178438) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81605370723245044590043142) (lf 3473791) (lf 1044923081460252704) (lf 81605370723245044590043142)) (node (lf 26941055131661) (lf 9298140884738121613342) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 9371981937213971415130) (lf 5302214667) (lf 5302214667)) (node (lf 7449927759) (lf 828739303424589836) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429708439) (lf 837765197262700590) (lf 936856486444302384) (lf 14429708439)) (node (lf 12148170915) (lf 1135026961187029036) (lf 12148170915) (lf 12148170915)) (node (lf 14094467220) (lf 124804502618132) (lf 14094467220) (lf 14094467220)) (node (lf 139105000063164) (lf 140751448162318) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 18144022421519) (lf 981896877879017548) (lf 1153049060572987452) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 8412553066105004310580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376054863) (lf 846767996055027750) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 6125039690877872898070) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3490145) (lf 7010510433512864399392) (lf 598057)) (node (lf 88859811084653856798556166) (lf 783713201815928862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 8486484170782192386124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 17181728860) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473613) (lf 963857190736281630) (lf 7010609514903689986084) (lf 3288473613)) (node (lf 25841409253391) (lf 963865983540641836) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 1022401787203895308) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 1153002877996924942) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 837768495663366196) (lf 1153043562209460272) (lf 14563877015)) (node (lf 93089501971846011145191444) (lf 8043591159733843034158) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249059068) (lf 7010483405318030360596) (lf 17249059068) (lf 17249059068))) (node (node (lf 86441664369572614550798358) (lf 9060614222) (lf 1153043563551637572) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 8486466143189543338036) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 124808529838128) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408175) (lf 7010555464011580047382) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 114359276371990) (lf 548875)) (node (lf 122606218043535) (lf 1035947769988956250) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 8412634134196832010298) (lf 4228243487) (lf 4228243487)) (node (lf 811043) (lf 140754334187576) (lf 811043) (lf 811043))) (node (node (lf 5033271307) (lf 3285391) (lf 1153022670414479392) (lf 5033271307)) (node (lf 3825606697) (lf 8043618172535514284062) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1135026961187029070) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 936833394283855884) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 98965106622508) (lf 999913477626380326) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 981886979388424236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027423944) (lf 1022407284896333838) (lf 14027423944) (lf 14027423944)) (node (lf 7986798679) (lf 8191075022739054264334) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 1144013270325116980) (lf 140751448506424) (lf 14698373275)) (node (lf 12416606375) (lf 963865983540903982) (lf 12416606375) (lf 12416606375)) (node (lf 1777865) (lf 1130507970812559392) (lf 1777865) (lf 1777865)) (node (lf 3260685) (lf 8191183112428646236180) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3457357) (lf 936845489851465754) (lf 1597603)) (node (lf 88521290481808) (lf 1144039658738401380) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551768223) (lf 9298122885732774887482) (lf 140200551768223) (lf 140200551768223)) (node (lf 1062975421309026468) (lf 1022424880303865918) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 8560145022098342395936) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 1035914782559551518) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 9371972927815693402198) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 6789194529629104635916) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253525) (lf 126452763508780) (lf 846773493143404592) (lf 1253525)) (node (lf 97318457376912) (lf 7516831788) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698602707) (lf 1022399588717477908) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 936852086116024334) (lf 2056379) (lf 2056379))) (node (node (lf 12684796045) (lf 102263507779642) (lf 1153029269363392572) (lf 12684796045)) (node (lf 3825639449) (lf 1026916380069101614) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331803290) (lf 1022420480512458788) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227927) (lf 8560289130689348747284) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3342681) (lf 114359544807450) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 837756396002181150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 9372080998813587701818) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 140752723689542) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 96217938927759) (lf 86870344433694) (lf 1153049058693939232) (lf 96217938927759)) (node (lf 26941055082509) (lf 9298185920734395400222) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 1035953266137808996) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 7010609501709550452748) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 963865986829303854) (lf 8560181059691454447664) (lf 2214797335)) (node (lf 1466515) (lf 1135032458745249836) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 140752723279892) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902398014) (lf 1153043559927758862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52229017165839) (lf 112159246647372) (lf 999913479236993086) (lf 52229017165839)) (node (lf 94905178124557991190806554) (lf 9371783757939645825076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6375989279) (lf 1022425978204897318) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 7010483406417541988374) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3424613) (lf 6936768493214165762080) (lf 1384583)) (node (lf 11342766243) (lf 8486285987109820284958) (lf 11342766243) (lf 11342766243)) (node (lf 13758931139) (lf 8486529206778466173004) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 140754334498910) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 1026907585519583262) (lf 936853187104063524) (lf 11879456911)) (node (lf 91277957943850287122169894) (lf 95665028186156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 1022413881831981068) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 936831195394785294) (lf 811091) (lf 811091))) (node (node (lf 14563942553) (lf 963869285229969460) (lf 936852088934596664) (lf 14563942553)) (node (lf 93091568025198314593222676) (lf 9297969756748374245422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631495) (lf 846761398985261082) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 8560009907512451268628) (lf 3260675) (lf 3260675))) (node (node (lf 88521357615247) (lf 139647037456462) (lf 140751448621126) (lf 88521357615247)) (node (lf 33539064504365) (lf 8412697181293080428596) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790294) (lf 1022439173015715888) (lf 139652943790294) (lf 139652943790294)) (node (lf 3309873) (lf 8191147084731138834454) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 999881586957320214) (lf 1138821)) (node (lf 8191075032088930599054) (lf 119854284357639) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705583) (lf 9371864826031473524794) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1022424880169648188) (lf 1859747) (lf 1859747))) (node (node (lf 10403029131) (lf 3457393) (lf 936852087323983904) (lf 10403029131)) (node (lf 11879653543) (lf 9297996769550045495326) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789254) (lf 1144039658134208590) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 7010483400919983849484) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 112155286667271) (lf 7010591507102250238000) (lf 12013756563)) (node (lf 3288719405) (lf 1135009369000722476) (lf 3288719405) (lf 3288719405)) (node (lf 14027391120) (lf 846754801915494414) (lf 14027391120) (lf 14027391120)) (node (lf 15638143161) (lf 1153011674090078222) (lf 15638143161) (lf 15638143161))) (node (node (lf 120409073868947) (lf 918836587491065914) (lf 140749837140024) (lf 120409073868947)) (node (lf 12416508055) (lf 1135002771931119662) (lf 12416508055) (lf 12416508055)) (node (lf 51133398278171) (lf 138002669240352) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211535) (lf 7969840197942238478356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3440975) (lf 936849887898042394) (lf 303109)) (node (lf 11476967587) (lf 1135033558861054054) (lf 11476967587) (lf 11476967587)) (node (lf 4228358177) (lf 981886980865081402) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798886) (lf 1044959920871243838) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472331) (lf 3441021) (lf 1153029267484344352) (lf 13758472331)) (node (lf 3959775267) (lf 8043744273325080887326) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 1135024762163953750) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 7305703363693911605260) (lf 16980484301) (lf 16980484301))) (node (node (lf 84023517438318590189256710) (lf 138546786959365) (lf 7231979457584931782704) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 1026938369496236076) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1022413882368851988) (lf 14698569875) (lf 14698569875)) (node (lf 14020088513050675347516) (lf 855762000700489742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103364831690892) (lf 1135009369000722439) (lf 1044949475376562236) (lf 103364831690892)) (node (lf 1515701) (lf 9298194936729743179822) (lf 1515701) (lf 1515701)) (node (lf 8389369947) (lf 114360215953444) (lf 8389369947) (lf 8389369947)) (node (lf 3162395) (lf 6051225692985136201750) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598023) (lf 3473755) (lf 6789140497428692369440) (lf 598023)) (node (lf 125906229469349) (lf 981871586225520670) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624729795) (lf 1035940071326990412) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 122059750137950) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 783705509597364358) (lf 783713205641134110) (lf 7231916400593078714404) (lf 783705509597364358)) (node (lf 90673421238059478307651596) (lf 9371981904228622581790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1144039658134306916) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 8560145011103226118156) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 1035923580867362862) (lf 999913478297468976) (lf 3825410069)) (node (lf 33538661834789) (lf 1144040757645852716) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 1022408384944848918) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358887615) (lf 6789077440436839301140) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882915351) (lf 1144026464598868044) (lf 8191327250706466537534) (lf 52228882915351)) (node (lf 105015911276715) (lf 8412634130898297126964) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938719) (lf 1044959919260631078) (lf 52232909938719) (lf 52232909938719)) (node (lf 3309863) (lf 720658409925640214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3408231) (lf 936845490254118944) (lf 1384581)) (node (lf 127005338427555) (lf 6862999530218191224862) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840344261) (lf 1035940071998275660) (lf 125907840344261) (lf 125907840344261)) (node (lf 811083) (lf 6936615359831718608908) (lf 811083) (lf 811083))) (node (node (lf 14026940557) (lf 86868935032839) (lf 1044949473765949476) (lf 14026940557)) (node (lf 97318524510351) (lf 918833285130780716) (lf 97318524510351) (lf 97318524510351)) (node (lf 936861435992506508) (lf 1022424876948422668) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056419) (lf 5903651735997144842254) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707987) (lf 1026919680013271092) (lf 936853188446240824) (lf 50031738707987)) (node (lf 103915996995749) (lf 8043618181331607306286) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917878962176198) (lf 1044959918455324698) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3514795) (lf 6936768486617095995412) (lf 3514795) (lf 3514795))) (node (node (lf 105014166282391) (lf 1035945570965700694) (lf 118761215197272) (lf 105014166282391)) (node (lf 8389107765) (lf 1026919678603984948) (lf 8389107765) (lf 8389107765)) (node (lf 139652943757470) (lf 140754334122032) (lf 139652943757470) (lf 139652943757470)) (node (lf 3522869) (lf 936849887629606934) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 7010483408616565243930) (lf 1138823)) (node (lf 1318945) (lf 1144034161046044762) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 1035930175722340410) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 972880880249536572) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476787339) (lf 3359091) (lf 8560136014899087638560) (lf 11476787339)) (node (lf 12416524453) (lf 8043699237328807100446) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 138546787516494) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 8560009903114404757516) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243006692703223812) (lf 117656804573228) (lf 8191183127821809025072) (lf 1243006692703223812)) (node (lf 7583703087) (lf 981896874993221676) (lf 7583703087) (lf 7583703087)) (node (lf 5839151171) (lf 114358739558414) (lf 5839151171) (lf 5839151171)) (node (lf 15571026104) (lf 936845489046159374) (lf 15571026104) (lf 15571026104))) (node (node (lf 10805797005) (lf 102263641718842) (lf 7231979464182001549372) (lf 10805797005)) (node (lf 12819161239) (lf 963865985285799982) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357961242) (lf 1044959918857977888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 1153025968144105492) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3408215) (lf 936852086921330714) (lf 1351813)) (node (lf 12013887651) (lf 138547391594608) (lf 12013887651) (lf 12013887651)) (node (lf 4094107697) (lf 1026922977138868282) (lf 4094107697) (lf 4094107697)) (node (lf 131407143297191) (lf 1022439174357893188) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863667727) (lf 3359103) (lf 999913477223727136) (lf 43433863667727)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 9298185953719744233562) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 7010591487311040937996) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671562903) (lf 139646903238700) (lf 8191210149419573297200) (lf 10671562903)) (node (lf 3959840803) (lf 1144031961552699436) (lf 3959840803) (lf 3959840803)) (node (lf 14564237461) (lf 1022424877485293588) (lf 14564237461) (lf 14564237461)) (node (lf 141304224653501) (lf 1153029266276384782) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022454295) (lf 112159112151116) (lf 1153040264479834172) (lf 18144022454295)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 1022439172210409508) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 8191048005539336503318) (lf 3359007) (lf 3359007)))) (node (node (node (lf 335889) (lf 3375457) (lf 8560027928508030550048) (lf 335889)) (node (lf 1026919682161262724) (lf 1134993975837818910) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 963882477960216652) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 17181728976) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140973581) (lf 918821194462494750) (lf 1153018272636338212) (lf 1140973581)) (node (lf 26941189349391) (lf 810743593928343596) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285601153092) (lf 138001326563388) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 974965) (lf 1044949472155336716) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 1135002772535476270) (lf 8191327243009885143088) (lf 5973155865)) (node (lf 64325255864357) (lf 6862999539014284247086) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 1022425977131155478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118554302) (lf 8559982885914686996500) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 34636696838159) (lf 119855827861582) (lf 1153043563148984382) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 1035926877187457076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 1022420481317765168) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440941) (lf 6789140491931134230550) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646737) (lf 3211625) (lf 8560081971703559094304) (lf 1646737)) (node (lf 1384489) (lf 8412526032412612132894) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 6493920523659648335884) (lf 1958125) (lf 1958125))) (node (node (lf 7674638256168252850316) (lf 1134993975837704199) (lf 936845490656772134) (lf 7674638256168252850316)) (node (lf 131403519221903) (lf 1026919677798285356) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 124803965747212) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 1153006176531857422) (lf 1859763) (lf 1859763))) (node (node (lf 10671579283) (lf 98963563118597) (lf 936856486981173304) (lf 10671579283)) (node (lf 101716973625493) (lf 9297996778346138517550) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917328870719638) (lf 1022413883174158368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 792714904452071444) (lf 3211529) (lf 3211529))) (node (node (lf 122608365609119) (lf 117655261069319) (lf 17181573212) (lf 122608365609119)) (node (lf 139100906021045) (lf 9298194940028278063156) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241853473) (lf 114361558130744) (lf 6241853473) (lf 6241853473)) (node (lf 3391803) (lf 7010609507207108591638) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 855766398747000854) (lf 548871)) (node (lf 122606218076303) (lf 1144031962157006934) (lf 140752387293276) (lf 122606218076303)) (node (lf 4228341807) (lf 918836583800078394) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3391851) (lf 936849888300695584) (lf 1138699)) (node (lf 3288670245) (lf 7527109338470707314718) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 1135024762163740750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 6493929530858903093260) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 95666571690028) (lf 1153024869840420902) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 918836583665713196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920480632667160590) (lf 1022399588314824718) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852564533) (lf 7305631307199385174030) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111123) (lf 1135006070465789959) (lf 114361558073400) (lf 14698111123)) (node (lf 846776247694688404) (lf 918829989012013102) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564384969) (lf 1130506871300915232) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 7231952420594004721684) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1153009475872096282) (lf 1335435)) (node (lf 270353) (lf 1135032459349426276) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 8412679170193105797178) (lf 12819226783) (lf 12819226783)) (node (lf 1062977070778040484) (lf 140750105632828) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155085) (lf 3252619) (lf 7969849211738563002400) (lf 1155085)) (node (lf 8560118009301034123428) (lf 963857187447881758) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 9371927891819419615318) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 936838891842076684) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220755) (lf 125351036813317) (lf 7305757426680649449520) (lf 1220755)) (node (lf 91882494582086001678942224) (lf 1144026463994478636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1794259) (lf 1044959917650018318) (lf 1794259) (lf 1794259)) (node (lf 2072827) (lf 8560117990604973473806) (lf 2072827) (lf 2072827))) (node (node (lf 10805747853) (lf 1026922978682372154) (lf 8560145037491505184828) (lf 10805747853)) (node (lf 104465551376534) (lf 9298140893534214635566) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610245001371) (lf 1022413883442593828) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 1044949472692207636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3211609) (lf 8560145018799807512602) (lf 581639)) (node (lf 55528357437477) (lf 1144052852877934716) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441185969646010400) (lf 9371981919621785370682) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1071983720075411622) (lf 124807858061382) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044522893318) (lf 3506559) (lf 140748226527264) (lf 81605370723245044522893318)) (node (lf 24741897609229) (lf 9371927861033094037534) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521091) (lf 1135026961187209306) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 8191183108030599725068) (lf 8523735119) (lf 8523735119))) (node (node (lf 7895918115861830975622) (lf 918829990421299246) (lf 8560172052492199690288) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 1144034160575987756) (lf 12148170899) (lf 12148170899)) (node (lf 14497120404) (lf 1022439171136667668) (lf 14497120404) (lf 14497120404)) (node (lf 2089087) (lf 1153040261392826382) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121431) (lf 981896878013235276) (lf 936857586895470654) (lf 34636831121431)) (node (lf 94905178124558541550665754) (lf 8486340042399976734772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604055) (lf 1022420480646676518) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 6493974572352735019030) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 936839992695898144) (lf 79791760605869320014184452)) (node (lf 10847144904496058220550) (lf 7895990176750040891422) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953940561512599404548) (lf 981896876469731404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1049465172316979368) (lf 1044959923018727518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288604689) (lf 981871589111578654) (lf 936852087592419364) (lf 3288604689)) (node (lf 34637770743823) (lf 981880382318559276) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082829) (lf 1022405085738827788) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 5682272792713718054926) (lf 974947) (lf 974947))) (node (node (lf 10805780629) (lf 918833288956182580) (lf 1153049059767681072) (lf 10805780629)) (node (lf 93091568025198314593337380) (lf 8412526041208705155118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 140752723296278) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798350) (lf 138547391594574) (lf 972891882009591878) (lf 86441664369572614550798350)) (node (lf 4094124085) (lf 963869283820683316) (lf 4094124085) (lf 4094124085)) (node (lf 122610245099679) (lf 114361021456432) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457327) (lf 7231916392896497319958) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 999913476552638486) (lf 286739)) (node (lf 122608365592727) (lf 1035947770123173978) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341871) (lf 8486421110491804434490) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 855787289937690684) (lf 1876195) (lf 1876195))) (node (node (lf 1812062219) (lf 3375473) (lf 7010609512704666730528) (lf 1812062219)) (node (lf 7046832169) (lf 8412553054010376405022) (lf 7046832169) (lf 7046832169)) (node (lf 963880284776317062) (lf 1144034160575987790) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 6493974566855176880140) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 102258474057733) (lf 1044949473900167206) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1026922976333217836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912656949392) (lf 1022408384407977998) (lf 114912656949392) (lf 114912656949392)) (node (lf 17248887001) (lf 1153009475066789902) (lf 17248887001) (lf 17248887001))) (node (node (lf 102815008776339) (lf 1144013269854748679) (lf 1153040264211398712) (lf 102815008776339)) (node (lf 12416606359) (lf 981880382318821422) (lf 12416606359) (lf 12416606359)) (node (lf 1777817) (lf 1022424878290599968) (lf 1777817) (lf 1777817)) (node (lf 3293453) (lf 8560117993903508357140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 8560081968405024210970) (lf 7158066364012550996100)) (node (lf 1335331) (lf 126452763590758) (lf 1335331) (lf 1335331)) (node (lf 1144019321196232862) (lf 9371909862027747311674) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 114361960783934) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3375485) (lf 1153025968949411872) (lf 9887797121270128132100)) (node (lf 3154468899) (lf 86868935426078) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 1035945569556414550) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 6936768482219049484300) (lf 7315497005) (lf 7315497005))) (node (node (lf 1482901) (lf 126452897726508) (lf 8191201142220318539824) (lf 1482901)) (node (lf 11879694480) (lf 138546787237932) (lf 11879694480) (lf 11879694480)) (node (lf 14430134467) (lf 1022405086275698708) (lf 14430134467) (lf 14430134467)) (node (lf 2072701) (lf 846754801445732366) (lf 2072701) (lf 2072701))) (node (node (lf 846764701211852940) (lf 102263641997370) (lf 1153030368875036732) (lf 846764701211852940)) (node (lf 1405154423310975000) (lf 9298185929530488422446) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126020317460381850) (lf 1022421580024102948) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 1153043560330412052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3359067) (lf 999913476821073946) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 918821190502809630) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 963882476215320652) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 124809066971224) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96217938911371) (lf 86864371630087) (lf 6789194542823244169252) (lf 96217938911371)) (node (lf 33538393350157) (lf 9371972897029367824414) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 9298194966416557129828) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 936852085981806604) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 981880385204600878) (lf 1153030368069730352) (lf 3825410071)) (node (lf 12550824099) (lf 1144039658134208556) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1022401787874983958) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544365527102) (lf 1153049057485979662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 52231030448159) (lf 1135019265209892940) (lf 1044949475510779966) (lf 52231030448159)) (node (lf 105016045559987) (lf 918833285265195060) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523603999) (lf 114360350171174) (lf 8523603999) (lf 8523603999)) (node (lf 3162407) (lf 7231844335302459260950) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3457381) (lf 7010555469509138186272) (lf 1646727)) (node (lf 11745435815) (lf 783713204097630238) (lf 11745435815) (lf 11745435815)) (node (lf 125907840311491) (lf 1026932872743518284) (lf 125907840311491) (lf 125907840311491)) (node (lf 909411) (lf 140753059471464) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 1035914784774340638) (lf 8191210142822503530532) (lf 14026940559)) (node (lf 91277957943850287122169870) (lf 1135002771930857516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1022418279878557708) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 675618015605342222) (lf 811059) (lf 811059))) (node (node (lf 14564139161) (lf 963869285364187188) (lf 846777891189915704) (lf 14564139161)) (node (lf 103916265447603) (lf 7527109347266800336942) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976631447) (lf 1022424877887946778) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 1153009475469443092) (lf 3293443) (lf 3293443))) (node (node (lf 105014166282395) (lf 981902375437156438) (lf 999907975236386886) (lf 105014166282395)) (node (lf 68723570860085) (lf 981883682330198068) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610177982622) (lf 1044959919931719728) (lf 122610177982622) (lf 122610177982622)) (node (lf 3375413) (lf 8560081966206000955414) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 140747555438614) (lf 1204357)) (node (lf 8191210140627843104910) (lf 119855828041818) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705567) (lf 963872580610670650) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 891816086956720188) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3482023) (lf 7969840204539308245024) (lf 11476770955)) (node (lf 12416524455) (lf 9371783745845017919518) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 126451354222670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 7231844329804901122060) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 112159246352428) (lf 7231952435987167510576) (lf 14161240211)) (node (lf 62125695688749) (lf 1144016568389681196) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912656949392) (lf 1022420479036063758) (lf 114912656949392) (lf 114912656949392)) (node (lf 17181769944) (lf 936839991487938574) (lf 17181769944) (lf 17181769944))) (node (node (lf 120409073868939) (lf 918836583665713159) (lf 8560289150480558047288) (lf 120409073868939)) (node (lf 12819259559) (lf 1144009971320078382) (lf 12819259559) (lf 12819259559)) (node (lf 51133398212635) (lf 1022435873407041568) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 1153024868632461332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3457359) (lf 8560117997202043240474) (lf 565253)) (node (lf 12013838499) (lf 1135033558995271782) (lf 12013838499) (lf 12013838499)) (node (lf 4228325425) (lf 9298140900131284402234) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758505101) (lf 3473789) (lf 936857584882204704) (lf 13758505101)) (node (lf 3959775243) (lf 8486466131094915432478) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 1144031961552912470) (lf 15638077641) (lf 15638077641)) (node (lf 138554371768524) (lf 936845488911941644) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10256777027746147745798) (lf 138547391594540) (lf 7305766433879904206896) (lf 10256777027746147745798)) (node (lf 3959857203) (lf 1035945568885194796) (lf 3959857203) (lf 3959857203)) (node (lf 14564352197) (lf 1022418280415428628) (lf 14564352197) (lf 14564352197)) (node (lf 14020088513050675216444) (lf 8191210130727875624974) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 103364428988556) (lf 1135009369739460666) (lf 140751448539196) (lf 103364428988556)) (node (lf 1515689) (lf 1135002771931398190) (lf 1515689) (lf 1515689)) (node (lf 68725718605901) (lf 124808529739812) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195163) (lf 6789095455934860443670) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204805) (lf 3490139) (lf 6936714450018637217824) (lf 204805)) (node (lf 810740302977712260) (lf 1026907583170314270) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161600707) (lf 112157702864972) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 124809469624414) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 783713206245908614) (lf 810734797835190277) (lf 936845490522554404) (lf 783713206245908614)) (node (lf 90673421238057828838834188) (lf 1134993975838375966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 1135033558256975974) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171696) (lf 1153025967607234572) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972893717) (lf 95666438012974) (lf 1044949474571255856) (lf 5972893717)) (node (lf 33538930286629) (lf 138546787516460) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 1022418280549646358) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358756543) (lf 936831195797438484) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 34636696870927) (lf 117656670355534) (lf 1153040264614051902) (lf 34636696870927)) (node (lf 105015911276699) (lf 918833287546896436) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 140752723427366) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 8191075027137100775446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646725) (lf 3424615) (lf 7969786161343779700768) (lf 1646725)) (node (lf 15503515811) (lf 7527082316872943042590) (lf 15503515811) (lf 15503515811)) (node (lf 15369576645) (lf 9371981929517390020684) (lf 15369576645) (lf 15369576645)) (node (lf 811051) (lf 936826797213990924) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 86870479208478) (lf 140751448342564) (lf 11879587985)) (node (lf 105015240155303) (lf 98961281417260) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1022425976460066828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 7010456380421731205134) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707979) (lf 1026919677798285319) (lf 8191210153817619808312) (lf 50031738707979)) (node (lf 99517816152213) (lf 8412553062806469427246) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917878962176150) (lf 140752723329050) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3547567) (lf 7010555462912068419604) (lf 3547567) (lf 3547567))) (node (node (lf 122606352326807) (lf 1035945571099918422) (lf 999917878491463768) (lf 122606352326807)) (node (lf 8389107757) (lf 9298185932829023305780) (lf 8389107757) (lf 8389107757)) (node (lf 6376104025) (lf 846777891659677752) (lf 6376104025) (lf 6376104025)) (node (lf 3277113) (lf 828744800982728726) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 936836693758312474) (lf 1204359)) (node (lf 2214846489) (lf 1144034161180262490) (lf 2214846489) (lf 2214846489)) (node (lf 17114325179) (lf 102262098214970) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 103360737542204) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624270987) (lf 3391859) (lf 1153024869437767712) (lf 13624270987)) (node (lf 15637749925) (lf 8412634118803669221406) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 139646433361998) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 1153009474932572172) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182836929063844724740) (lf 119852807585797) (lf 8560118009296671146032) (lf 10182836929063844724740)) (node (lf 3288702993) (lf 1026932871938015276) (lf 3288702993) (lf 3288702993)) (node (lf 5839151123) (lf 124808529559566) (lf 5839151123) (lf 5839151123)) (node (lf 1024123) (lf 8191147080333092323342) (lf 1024123) (lf 1024123))) (node (node (lf 12684894363) (lf 963872583764852794) (lf 936853188714676284) (lf 12684894363)) (node (lf 104465954128038) (lf 9298122879135705120814) (lf 104465954128038) (lf 104465954128038)) (node (lf 104576584825608357357895706) (lf 1130531060557086752) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 936856484565254164) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3424599) (lf 8191201130125690634266) (lf 1613957)) (node (lf 8338730055520019054755) (lf 138547525812336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107681) (lf 9298185936127558189114) (lf 4094107681) (lf 4094107681)) (node (lf 1071984270166999238) (lf 1044959921273897028) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 1044949473497514016) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 8412697169198452523038) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 9371972930014716657754) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 7231952416195958210572) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429659287) (lf 139647037456428) (lf 8560145030894435418160) (lf 14429659287)) (node (lf 3959840787) (lf 1026940568519524396) (lf 3959840787) (lf 3959840787)) (node (lf 14497235140) (lf 1022425976996937748) (lf 14497235140) (lf 14497235140)) (node (lf 140754468946156) (lf 1153030365788028942) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 18144022454287) (lf 112159246368844) (lf 999902477678247996) (lf 18144022454287)) (node (lf 34638710399003) (lf 837768491972378676) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087631) (lf 1044959919126413348) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 8559982887014198624278) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598033) (lf 3408225) (lf 6494001599448057430048) (lf 598033)) (node (lf 1026919682362613892) (lf 1144001175226777630) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 55530236715075) (lf 9298122895628379537484) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638257865) (lf 1044959922616074328) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731791) (lf 86870344712222) (lf 6936804524210208047140) (lf 2214731791)) (node (lf 34637904994343) (lf 837765192095219756) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124496039062568972) (lf 1022395190134030348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007733) (lf 140751448145932) (lf 1007733) (lf 1007733))) (node (node (lf 10268893333) (lf 1135002772669693998) (lf 1153040263674527792) (lf 10268893333)) (node (lf 33538661720085) (lf 7527082325669036064814) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 124808529625110) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061709118423230) (lf 6493974571253223391252) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 52228882882575) (lf 125353386082382) (lf 936857587298123844) (lf 52228882882575)) (node (lf 9224227824150619963546) (lf 98963563331636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232641437727) (lf 1130506872374657072) (lf 52232641437727) (lf 52232641437727)) (node (lf 3457325) (lf 936838892513165334) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3228009) (lf 1153018272367902752) (lf 1384601)) (node (lf 2751782949) (lf 8486313008707584557086) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 981902372551442510) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 936830095748923404) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 1134993976576671774) (lf 8560081975002093977638) (lf 1204243)) (node (lf 105015105904807) (lf 1035926877187244076) (lf 105015105904807) (lf 105015105904807)) (node (lf 43435743043599) (lf 1022439170599796748) (lf 43435743043599) (lf 43435743043599)) (node (lf 1728691) (lf 6493974567954688507918) (lf 1728691) (lf 1728691))) (node (node (lf 10671579275) (lf 98964972896308) (lf 8560172056890246201400) (lf 10671579275)) (node (lf 103915996881045) (lf 9371783754641110941742) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1130500274231050272) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 8191147083631627206676) (lf 3227913) (lf 3227913))) (node (node (lf 87421577519247) (lf 117656804786262) (lf 1044957173300133982) (lf 87421577519247)) (node (lf 16980091067) (lf 9371981916323250487348) (lf 16980091067) (lf 16980091067)) (node (lf 193520355475544) (lf 124808529903672) (lf 193520355475544) (lf 193520355475544)) (node (lf 3440955) (lf 936852086652895254) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p39792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e466b8caf0b82485439383d515a228c46218181243610141ef86850e89486e1ea8ad10302336491c8cd7195e170490a8727199a1de43ec921b237e468c0fe8421036a2ecc053831505561d1434d82d4a437336491c8cd7195e170490a921e946333641ea8ad116a248e466b8caf243623043b988510ffa170490a872114620ab490e83e9080a46fc1e283c903fa084410786f1067e05dc84c8f2f2002166c06f814d0266130c06092258f5a229c3cb521d99b22d442058cd92472335c65785c1242a487c8d1521b96a2170490a921f0b8248543938721244a2ecc92d88570eea200c90d8c430692060421083dca4370ab42059248a42b1c841f283ff0802310c5fd82ad08160cdc1e287fd10061dcc3ba88c110ae1d343a786e9243532be91c8cd70e4e0f545688cd90e4232bc66085c10b6631d435a874507ca0ffc2008c4317f60ab42058337078a1ff43b988c1243932be39387210306499465788c10ee61ff490a87270d061a2c3a283e507fe10046218bfb055a48c492652658a4e16aa91ccccd0ef222bc1ea8ad119b21c8491c88510ee6230491485b50b72330463a872b030632bc26685aca4731ab466c8ccd0ef222bc1ea8ad10e4248e42dd83f70e6a1ce437185b50b7249946608c7524c7149c928c72b099a16ba91cd23911821dcc3fe8cd9199a1de4457921719b21c8492f8bfb0d5a1cbc93383f707f61cd462186e5055a102c1e2523999b21c846668779115e497c5fd921724a248e41fd840b188548e666c83d515a2498c90b872f24cd333666c884f117a333490b9238a4cf335c3b283f7238548e666c83d515a2335c9318721192e1b1c3a78749080a1ba493287650816103c7368c4317660d2491c526582e2060c66085b50b39498e2dd8caf198216d492dcc97247b1c8436384c30e921ba42cd4caf8b761c842f38caf192e1c2c91e52498e420f14375874d242f172c64b4ccd8ff633643908ccd07ca0ffc2008c4317f60ab4205924c999b3364393888507aa2b4490b8cc103061d1491b8c750d5e1c9c39086830d0a1ac490c8ccd1886181c64b82ad0d8e12f433d523d8d8e1d2291bc7272445485e3938cd9242e31d4911c6b50e89486e338859aa42f170445e884f0e4216cc25f859b0dd2486c3a443d5a47a33642e783d519ae485c42b87751006488a90bccd9247a0f5466b87270e8a336491e9249242e33041ea8cd70e4e173c39086850d6a31d425f85b30b3e05c40b992371885485e1ea8cd70e4e173c39087450e8619f433f8683242e2d445d984110446489418a924b91921124407c777101d488e3938cd90e42231c91187450e8619f433f8683244a485c5d95223918e33649118cc0a4930f5490f8cd6a4471c9c3908411244a1d343a78bb30dd619cc9208c430692488c924524182e60f3290fd21f2482310a923d22b10b9488e3909246a43f1c9c3a286830d0a1ad463a8b512446487c660524187d22d421eac5cf0e420f54621841724961de4457925111821dcc3fe925b0dca0fac920525d8e7219b41e2525b87d6496a925c4170e4222f490e43d58b9e1c84925925d07aa22bc3bc88bd248f1d3c364841b17650f5692e872107aa491a930c60f08f218b2923c72124c6491c0b892610dba1b8c3a688c1031a1dcc66088510b39498e39683e10d2e2d4491485b5242a3302930c72102e2491c39986690cd61d3c460818d0ee63304428859e87ab0d0c1eb83d517f61c1493083f50e6d498639685b50b72330463a84cd2431497e38286ad24bd4976390924f05762ecc5a886c90d5a1d3c45e8779115e49741a18bfb0e0a497e1fc8734a4bb1cb41ee92472451493e396834907b5491e2da9246a4971cb4925523d99b210441f28cd90b9e48f4393872b0e5a335c6608c4302e6494a91eccd90e42493c621925d0ef222bc1ff8cd7247a16d42dc8cc118ea13340c69214a47b0f9491e8738a4bb22f44278cd9249e310c2e787210e9a1d3c1a486e90ce21b245d982bb08360f8c0b885a3248d493e1f285cf0e42493c66b925d115e1de43fd88bd0e9a1d3c3758673078949761f2872124b223043b987fd24b61b94920d2410789496e91e8734a4b31c8492c52538e42494c3bc88af247e1ff43b988c124b31d343a786dd0cd21cd291fc3c70dca48fa92bc8c124ab22cc3fe52538e421fec45e83c70dd61d32927c721249e1ff43b988c10b9e4946390921ca49f0f942008b5117f60ab4926c3370789492e202841917660d24924c2bb07b5491e0c68cc0a48b181c921c2490c3d49061568b50a47f0f243368734a47b1ab45a8523b8e42213c42887790ee622bc46087330cd21d2291cc2bb07c548de1a483e0a46b19ec46092339166221a918c4050e4e102c66c87630eb948be3918173079148b6404922b917e22f2914c6ad07ee1ce2913c12f07054896364840f0e9d488e25f85b30e460fa41f983f718862fec66b872d06861d1434283e102e2060456882230b86167c910c84f0ef2217430152178e4e485c62182bb0d321cf490fc18d243316bc37f83e0a42f1c8420592190ee6485a90cc40b0e421c9c4609219243b1d3c90dc6c7192d48662dd85c70b5214b465752178ffa1c9c5a883e9055a0f240b892158a4e16ba909c5af242314cc29a802ea41f184436782790c8d483622a8496a417171425e84850a09482603c807f0665) (ReplayFast.packedGroup 6 0x181c1c2838304820f9430e873510da22a445a539582c6021217bc2f704f54e4e42287a991561ea29c8c87910a94dde0b59376913f22cc44f86f2a5bb16d496e538f8aa227623c0c78100cd4e36170855112991e7e456879ea717019c05493898f121df26d1c4431b454e1608081349cdb39b43949385270f16f42df85c119114e163958729270731fc65385c5191d31fe2e385cb18fd4df6205937ca703012c02683a6a6ff1c1c450c8a911421bca424c8a710911e4e4558792a53f1c342ac929f0c654df62038bba8f1322b43c4537b841e0e8a9bcc16d26ef03dc042537587ee0fac489537381f202129b8c3f507d62f12505c789115a1eaa504ca0b14120212640c5d30bae32029b7c067049a1f143be536d90f21fca3c0c781023a22343d147c7914e1f1a516ca2b145a02129b5c0ef01094da69168444a6cf05bc0425365855a0fc41e45363829e05742ae536187924d4c2d1535f8a5a115c247535d874e0e7c0878163028d4d6e143824aa6b3115c228853ea6af03e4116935581021452972c7290da24b929a9c8051022216290bc7290d9a1d72427d217109d1cfe395873ea6a31c9c39f474f8e4617043a7534f81ee08b241fc8a9107d20e64338838a69b03ec042534b902220129a4c4b50af521e644b8878a53319ec94c8800a68f0c54177474f88161d3a45ec8bd0ff61d2e390874b0dd60f129a2d21f115d4d0e36a831306114d06340867d08561d822d0c725081205cc99b83c70cf2168299fc51b0b7a166a99ec72502e6170c2cf533ba36644b499cc0fb0a2e020c1995337881248ba99ac82b266722cc42f52d18e5a108c36886990b4e134c26892d107c54cc64578831917e20c2951c60925454cbe38486c30e914cb607680d2a5a30d3c968532b8d1e1bec2d752c5890a18ca432c86525894ca6236802ea64f0fdc18a8448a64b12cc04252d78e5a484c1f09219069e0d4496b522387fe1cb491147b591561ed2943d28700cd484e3968697057e0b049094887910e22cc41947f990b61fe2991c51b0ab91de63bc87d8a6171af498553218d7a1d22444c8890cf54c7e29385a8a63b1c7c385874ca5ab1cb437f834f06a24b542d8531b8e5a16ac37f83e28ee71dcc45853198ef222bc39a531785761a6298ac72d08461b443b0531388f213ca985c72310ca4c2c962531183024bca987c6ff0a814c364048448a617213c3a487790dba22bc3995309917e213a962c7230b3e167433892c4a60f1c843a7530587fe1cb43a15303909e1de442e93018446180a97fc6c70e9d4bf622492fb916222cc40548658e3e22f446087790ee622bc42892fa8eeb1dd443252fb8b3e167433586e30e654be62928576a5ef0b040c892c6a5eb0604963c41d0e5a4b1a94bc72d06924a5a979c72d069210741ee52e78d5a4b9c3a4432f8a5214ac017432b865e01ec19552f1828a0e9a977c84f0ef24bb644786d6a5d74aac974c7210e121b0c3a546378c1218da973d2ab0e714b96211875ca5c710a43ae52e18c22185413d52dfa46a1d22442c779110a19ea42bc77510ad1d163968744a5bb175c39092db0e6622bc3bc884f117a48f296dc5d709861b1c39086dd0dc61d24289859aa5b322cc42852d789a64b56268802ea5a7133c265802e8a27144c42852d186a200ba967c6a3117a1de444792cd86421b52965c64b0c694b2695488c2a58f0d241f152c58dd21d22961c6130c2a00ba960c52d0bce16c295fc70b0bba1d22416c89710594af645888b311214aee915888ea57314942bc52b7897e1c8495b474587fe1d1295bc8c10ee6214445e8779115e16dc39986e30b354ad635e92b38e421d2a958c3210dad4a361a4872d083a0aec94652af8c1e1ac431352ad85760c32955d28911791fae37f857c8eef1ddc3f552a9915221da953c2b105d94a96155831705d948ce919867aa547121431b52a182e6408a94fc879112e210294ec0f306614a6e33d88552533225c4445297883a0f6a94ac66d0cf21b5c16e8508a52719e428452918a5a179c0a2857c8e931c843a4528f85620c74176528d83020f8a945c84f251322fc45747e7912e1f9a943c88d0f014a161a6870102260e82941c45109214a0601e82930466096a086c52d0b55042e086810b0e0149fe1a183daa4fb0d041d0527ba4f641ac148907ca4f70a34147908aa4f308cc12c43d9809e0f6293bc60f0c2611ea93ad0a3093e42b222ad275217d0f6622a848e84730bfc1ec8239058549d625190b0a41b483424a84a7095213ca939c28f0516414a938c04d052e0212000c00b00020a24125456d8ada1c02937c4a90a2949b602784ad010943268648757219949ae30892698e521c023e2c8ad0f89499e0b5822ca4cb03cc07a9074a4b742fc38890c0903f22ac40f47fd8ffa22cc3df52498e3e490c2cf83c7109e1b943bc88af0e75490e38f87fb10061de43ba88af10ae16742cf86e30cd61cea0f3c413017a079a2d0c6f10b4148e639386b10e8148c625b8084a43f22fc3fd521da48e17fa90bc8bf10b9144e3b988c08a1b143403e8512a42312f42704ccda42216c2657c6070e0e1aa49214c7586860e1a518c7270e890f565a8923919ae33343bc885d105233641ea8ad1242e32bc5188cc103061c9c29385af0976133463a86af243717fc90ac4dd0afe117429f46258c1e1892518ccd916a2)) (q (ReplayFast.packedGroup 6 0x4e163599384a80b4a2c39b540381de035aa00c83710a94ffe0df8602a7fb1ad43a053fb8eea17fa9ebc6b526a14f4628d85b7275b12fc2cd539b9e1e071c77953998536097a9cbc2a30ccd4e26261859aa70b11e431253778d4a1cea9b2c2b1079920d641a9361907e15629aec0ed01ad4d6e1558882a67f114424952e7a46621d2971c70727a14b460189388a58b1c7c9cb52b785764b42952c72526c14a563659294a53f1c7c973525d8e3e4972944c609253d493638f939aa4834e049ae4ccd8e56333291fc71f247d48f638692c4a4531a7c95b520d809e483290cc72d2431482e2eb923c917f1c9492048b38d8a482a456c72b27ad22ae39492e291531cb49d648a78e4a4932452c0432709228e304939885ef013417b489d85424dda44bc721251122563929364911b1c8c99f488b806a4d6a444c71f245121fe36092a490e703cc19943c98e4a0f2230dc6070c3518ce3048632849b00d4126424f806a093a125c0350495119e01b846688c700dc2314465806e1192056c031015902be01880ae815300c405440ab806202aa058c031016104de0218136826b010c09a413b808604ea09cc043027104ce0218132823f00cc08f40bf808202fa061c0410185030602080c0818f010406340c580820312132c04504c9099e022826684c70114131426b808a09aa091c033024511a601b846884d3011413441218066048208ec0330239122602384888917011c2454487808e121a3a6c7210e9918d630486348fb722cc3ed482b916620aa435c8b310d51e0e45f878290cf22fc43947bd917e1ef23b6c88d0ed9206644688188f9322343e4478d911a1e323ccc88d0f31208e44688228ed7229c3b54817914e21fa408c8a7102d1f4e45387d28f5b229c3d647a1914e1e823fac8110fe91f8640887e09087219c421482f90ce20ba3e0c8670f81220e44b888890db225c44a47f191521fc240ec8a910d9201e403881c9103201c441484d900e2132413c807104d216e42d88808fdb216c3f647d590b61f523e5c85b0f951da64568768902b22b440a47b7915a1eda3b3c8ab0ecd1f3e45587ce8de72294379478591461bca3c1c89d0de519ee445867a80cf1e14033477d8f06019a3bdc77d00cd1dc63bd806680271dc4009476d8eda004a3b7c76f00251dae3b580128ed31da400952cb8d76182496548518bb6105c0b983c70de21c841e486790dd619cc3a888c1116621442d152ff8e424bfa1e2c72507890f3639283cc878f1c941e343cb8e4a0f2a399c71f0e651cee38f873a8e731c7c39c47518e421d422cfc7230b3d168e39185a28b371c8c2cd459d8e46167230ec6070c39187e303861ea65b0124996535f809e4d7a941c04f25054afe36392bea5831cac960410d8e56043293fc72d24fd49e614992788473028411c526581e2499213dc04d04f5124e0278492892f013c24b4491809e1242247c04f091d125602784948ebf1ca43af475d8e521d723adc7290eb51d86394876084b300f412c45ad8e5616b22d5c72b0b550f8e39683e28b631cac2d845a98e5616a22d7c72b0b5d4c7e395931e8e871c9c3a1423f8c2a08fa22dc61308b5035602480d481b3012406c46478c22191a0a3c04b028d035e02480d681a3012406840d38092034a05cc0390171189e30786268c57183c31546458c221912321c6110c85190630886408c7f184431f4257807a095a12fc03d04bd096e01e825a84bb00f412e447b807e11ea1edc72d07b50f7639683dc87bf1cb41ef43e18e5a0f8292fc71f24bd18a630786288c5b183c31647418e4e1d029f2c71f27c94f4e01e93d2a6571cac99552e1809a4b8293bc03f24ed221e443867a9d530b3c1658ea88ecf1d9c00953f981ce421a04fc09f0d314fde9fb831d06422bba9fbcbb7062a2d5a9fac4930c26115c38053f38e0204649f753f18d220b0415f87010a6314bc298802ea7df1a4434780a525854dee9bd839ea7db427c8b9844322654fae0dc81b3012a02e29f4c2bb08360c329f3c6a904920b4a9f2c7230e42332a9f1c04f0af54f8625e8508a7bf466422190caa2173ce4170910aa7ab0ee49ea53dd8b121c6a9edc5cb0b8232329ecc16502c61c6a9ebc5270e014f561db8084a7a701b4010825aa04340847ea81d11e154efe2c68716900b201440893bea6331c7c98c5333a45621a245ec415117922c699988b0917b1b243fdc71f11791de63bc87faa7a3181c43487ef0c3a0d9c32483a90e314f3e38186a50e6b1c7c39a53cd87ee0fac48852eb88224baa9e5c7f30fbf225c3ef53c9a1d63e5c1ad9172a78f00ec01e8c74a78b48b422347378e3e1cda926c2b124994a2628d85d30b3922f639a9289117946768ce91a6906f225c41b519d8c3246729e1c5d30e914c6698c87faa78322ec4078444a5d71c7c9758734a77709249dd53bf91924ba29dec36710df21bc44b87f2a7771c1c30386a9062a0aac1f9861d05a64ee643688a90fb94e9e18a93a6a76f1f9c40053b5807600f49d9c34127651f8e45f87e2a7670ed41c253b1849236b29d7c27f1ba94eb617a82fb07c54e26033938901614eae90f8808a75300ec01f8544a74f0aac17653a58a4e151243bc877115220d29d1c349073d4e86038807506514e7e2c48574a73b225c437539b8b6a170497353998d8618ca3bfc8a70efe019a9cbc7030d4a) (q (ReplayFast.packedGroup 6 0x193604e90a70946428429e8f65007e5514031806509321e843e9811d02460024007835b2abe420c326927104ce4192aacc2cd2ab242b493a84a3214a42840778f030112027485384990a7a55347b281011f9a15aca255559a14a03bc7818089059a017caac807b2ace428485280ef1e0655a4007849b21460b340328499049a185c230956b0c5e18ecaad9064aad701ec33355698112126c85182cd013a429c02f8065093202a43c587870f8e55a4126823120ca18ec2c48494aad3126c851805900aa126430b845f0ece08c4832863b0ccd559eab380891e0603bc8525567859a0274853806300be362c6c6853d0a6e55347b2810101523f343c587a102460d6c8419565871e1c02ab1c39b0e01557e02f80652a9a003caaf55618f961e3aaafc24d2ab31f1c3c580a8aa9b0274853806300be14f47b286398152538c08e409da14a02740778f032a9a429404e80f51d2a03bc78180fb20de01ec25090a1093a428c22884a5215a12646c58d8d09aa139427584910c5e18e431d869920ca5564aad822f046241643118258aab30b3482c86232aab08d412c409daaaa3f3425090a1093a428c228804f214a1294856954500c6019424c8d8b1b1a4c9414c829f0546419482c906f0462144426a84ed09ca13ac74a82cd2ab23c0c24784910a9218bc31c82670d321f5404e87b101a606ec09c555980be019417080892ab2098aaaad5552151553625290ad0942428424e90a308a2126423d862320b2185c852806509221444317863b01ea03ec8328e9520de08c4170954caabb040c08e554d859a0994aa6824caab7017c03282e101120994aacc0ad2aaf1e243e85555893a428c24c84a121421144aaa8573091d55562fb90aaaaa7077caa8c8a50f56553e3cf811caa9b1f3c3e1554b8f961e92aa4c79d0f9e099aa9dc0892a75551e3c48794aa8b01e4aa1c4990a2a4292aa0c11f29de04d2a9fc089018554460ef8101018254443cb553b818254ec3ca553d820a05ec09a87ad0f7154ee3c480aaaa73022c054817b2a6f1ed43c35535812603a4069474ba456487c3a555339016202492a922b0e9554c637e83a2aa5f1c94a968883100223143a5552d8dce1bbca95d2b32a53495c1e255278536096aa92c12f07060e1c14e8258aa4703dc9335521838a0534a8981050f2e1eb409a5325807e4c92a8fcbcb07d22c0aa8ec3f307ce2c52a8dc093017154661fb8b0aaa2f1bac1e25515820a04caa89c08f018154463d68132aa1f14ac380550d8462099aa85ce451ba618c472f55098efa216c32d48a38e124ba496488a2aa0f0464017550585620bba99fc4a7267d540e118824aaa030bec0768328a9ff0fdc1f583f515e51ff620982b103ce1ff41e454fd844653ee9839247a48e180aa7cc47d0abd53de3568738a9871cb4a6154df8692537aa7ac0eb1e5953ce07580d6a9e3047ca77c79f0f5553b63f88368a9d70d241d054e985164a1aa62c349083e5314a6354e787be1a343ae54e58692107c1ee54e38f1a1e8aa70c33707ce0f1aa6fc41b29bb0aec1f154dba50e536a9c9d3930b09536e4258584a9b34fc41ed54d784f20e9aa6ac6ab0e71534e0878146a9a31ba4338859aa99f1034155948ea99b0ed4a5d54cba60e1d3433486dd0e6553260b98409247d531e20f875ca98b1a341f1523f87d648faa61c3490e0153062bf9458a97b0924383861c879b19e41e64419883252f2a5fc3ef114d52f63649306a9770d041c154b987520e82455c6d1115552de1a5827aa96b0ed438d5499a9320f2aa59c341076a0e02a58c0e3016152be1248366a93b1aaca4e54ad8d4a1ab45a554ab87f649faa4dc3fb293552a61a193f124fd529e85783d1204d529625f933ca9471c14a0454a1a7e20f8233ac6750b35527e3568732a83b1aaca0e549d8d5a2c8aa4dc34307b9526633c859ea6b71b2c9ad5497825e150aa4ac2c107bd524e3248640a9231c1439b548f817a1b2c177548d8f0622baa45c0bd0d964f82a44c4c3017a1b2c28454878c92189aa42c12f0a81520e33c85a2a3df40542a891eea90311b429f547f80f2145aa3ec343070551ee2f1841125fd51e63808335078d51de0c692d6a8eb0634928547387d20ab41e454718e5e1d92a37c6a50e061ccaa36c2bf28d70b0419754698e1e04bc2a35467899a4c7aa32c65d2709518e98f86830e7d5186366875aa8bf1ab41fb8734a47748ec2cd866b0ce21ccc9558748a8bb495c3a6545ba456166c3388748a8b3192438b54578c9211f431f54558a4e14faa29d2ab0e69514611b8256a89f03bc186544d866e0fbca22544b88a2123aa24c5b928124fee9fd88b8a88f16e48fe5329825e0d149948544a88b1cd4a21d345078d51060d48546a87f1b3425584b90c7d50f6292853ea87706f480440cb857a032c186543988f614faa1bc81108d150d696c859aa867118ca18c80700cd11d635984750c491bce42b86f2a85f1ac4312542d81360342a15c58d0e3550a6152866690f70fec1f048438986146c43a887b25b220e442185a30a1607442af54278ab220fc429542585760f6aa11c337078d508604d80d8a83f2054231541da5161ceaa0dc527283311e429f53138d664c4aa0bc09b01a550563419350a82713342d454118d624d42a07c5b3097e2232a06c6d10eb5502e2d993aca81316e4a03c6ab0e65) (ReplayFast.packedGroup 6 0x4e24ae4c85711721ce2ae3d3ab0889571639495c386821c02ae0c321088956fe35e86a10da556f615683c4ab7719249c2546b8dfe5624a3583e0ab7305c42dd9252ab6f12ec2d4486b90d62242adac16d2b6703e411652298d7a17049148748ab631f8444d4125868e04941c155af8d6613cc27d862501ea19943318084ab5b149ca4255ab8c96186aad4c3b524f9569e09794ccab4b1c141f78734ab474aec3a455a1831a498aacfc5b90bfd567623c8544ab3714b492854a98e5a52a2accc42b028d565e0e8953aab0f018c03283af2b0e047aacac2e904c5564e38a83950c81564608981110e01563e3678308ab1b05942b58146ab17040408f44fd8c8e199a27ac4fd0d0613d2ac4c34f057e0f82ac3c7f90f49561624d844f023a551423142658c620992ac1c0270171560600180aaaaff1ea43e7813304c606ec16c80d0aafb038c018804302021e02ab7c4b70a2d4f7e41387b2a5831b343b04ee18efa1fb419340ada58202b486582231dc2459418e83210876477445593de9dc33b84041807d11560cc2770c0ad240202b477091652adb03ec28a536f808a00d4118936f04ca1f3c3e187710caa0932770d2c1015a432c1138223063a0c84770479188c6201c3c840ad815a55b418e88ab0ebe10acab785cd2af93b8628a8ee10a1955f6ab785c514cd55ee215875eaaf303ec28b5577a31a10fc8db557581ea1452ab6d5712ad955ce0078262aae322ac195556da582556e83f85f922c55036aa2811ca58302b4a3092c1281a1d7caad807d01ee03ac24a956caadf2e342e48a64aadb48047a2915923da0c742818b8d0b92155c53281f52021556e3ad868b0ebe503496080ad2ab605b411681ef240216b45cc831d22b20cc4150956985461c62aadd2c12ab5557e8db843d2319556eaad955eaacf149c0c185aaaabf4b04900555ba3f217dc8fe554d8cfa1a2c27c553983aa164ca9c5545900e1e9a9a4c1572ab94b063af842b26ad2e665cc85bd0b8a2e3a5cccb990b7e2e32056c75f015a4b049ab80f903ea14542549348a58302b4aa68321063a1d6c345875f281a480410e8ae32a8a16fc5248ae703de4b02aa9d21f1012111a9b7c0350ca2192c9b740ad815a5534190831d0ebe5034860822327bf10ac52440adaa9a0c84192831d0a1a13549ef90cb2aa6145407780f51e1e3a7c04480ad0f0e1e4c05f85cd2a7d554e25b84b50e2d11860418460a7bf553422182230a1a0c84192831d0ebe3b8428a84a9096a15ec1c993df0bf6463a770c0f52ab6554c0448ee0aab703bc7a685f91e95554e07a84d5017e1e543c480b11dc33b8c2fc8ee0aa9b1d7ca0685492ab61434aa684d522ca554c8af84b50a2a036c07c80ef01ea41fc7908ebb0446089404480ab0f161e1c3d687930182140c8a7856b02723fc2aadd40d2ab30cac8ac5557893e1dfaaa9c57f0bf641fc9ab80f903ea1454254857aaa9b03ec28a954b81060cc2aa2c1bb0b9a432c9ab9200aa871a7c38283f50e69546e1a0839e8fd705143f592f0aa231b3c13c86408897112c36a927590da2032851c4e709de1a62850c04d02be09bc042506580b60174445c7f9075d193629b87008c73052ca88405580aa41bcaa180fb2149158e01480b880ab0154852424b81d2546a02ac0551d2a03d424c8514813b03d4276850e80b30454380405580b2015482c84990496429404e846180f6145222fc1010239027693a90ad09464284852804f1eca00f4aa28499010a03bc781944b013a429c03185490ace15ac8558fcd0202554a125c05520b20a7c04e90a71b16363422f90a30936428429b86230e0208dc125825a88bf015482c809d214e12646c58d8d08c218e4850845f0ac619343804563809e1bfc2b1865d27e9117e02a9059053e551401e926d214a03bc781845f04b1193602a905904970dd41b8824a8c730a7c04e90a71b16363429b86230e0208dc12c446180aa416414f809d214e362c6c68461214214dc3118701046e096a230c05520b20a7caa2803d24da42940778f0304ae117e044805520b20274853805f00ca12646c58d8d005a08bc119823720ca1c0417085632152124c26d862f0156555c132424ba11e10f4841405980aa416401e809d214e551402f8065093214f485090a90946126c26d90ad2146429414f926d01de3c0c04480ab0f161f4c40880590c5e18ec83282e104d10166ab5861708ce11342c4849280ab18e4850849b21461934166955904963d94230829920ca08c41529083013a429c02f805900aa019424c90a909b602c43c587c70fa6222c126835708be423c0d1901d01161dac0828fcd0ad6099c31784948c73092c7b2809d0a7a429a230c03b013a429caa2926d2146126c29e90a084971934aac82cd2a8a092c31c84612146126c8509325009601247e68f0302020224aa6463980c6017c005800f0c711186aac864d2a8a013c166824b264a428424c8085002e006c04e90a700c6017c032954b0f46047409180090202040c1ad80a91f9a4074841878b0ad61f1c0a38493072a09340ff862f20ca1184aad8f02aa97017c032878d0f9202c4230824c8497018c0328299054a4194841823106b6048caa5824a8c9b5564166809d214e018c02f8065093242b493a84a32142114429e8f650c9a1e2c05480b10012002c26a811d08f61e8c30b87c90499)))) (q (q (ReplayFast.packedGroup 6 0x5d2e26d953aae9306fcb3c5747807e03d42768085004611ea918c2a32461028e05180a10d315c4e07a9712ae8b0d140174099813202e2ba1c02d04b15d0635584bf0b6e13729b9c16126e55cfe368842d0eb906160c4818525855cf625e84dcae770c84a2f92bda57a1b5ab9cc31d0da90c3e2548490860f0c3c346830685df1b0417757378c121aec44257358cba5442b99c6b114615cc64649306ae5f16b42d7852d0be95c9e0b09727028e14d42d4572d916e5cae9ce861eae530d24a1255ab8d3a56aab93c1612d0a55842d7560d8dfe57fcb0657258d3e5692944c4850c964a22b91c5af03e216a2b90c85d24564afab8fc24921a15c762f4875eacdb0404b36571b8296117ab8cd6850e015c5e3c496f2ae2b01fc03d822caa9f553c243571389da02e2aa7d54f10415b9e3cb9678822f0ebcb73813280b3045c02c570f81125c3ab88c0dd1d5d49863599260adff0ba4b7f570f81ba02aab86c34d02315c2e1188262ae1317f48965707889e126c231570589560212b81c20d2a695c0607780d2adff18c413456fd8f2e0302b7dd3df09155be60b6969eadef1614aa78846aa1f12a42474ddf9bbe37741a6950eadeb03ac06956f3811602aab78c2a501095bbe29385aeaddb05b4b75c0eb04595ba60b6822cadcf1fe43d8566d829659b2b72c4b50a29534e0f594d2adc703ac0f69416adc307c411656df8112037406056dd82da03e4b6dc1bb04595b6625a96d781de1452b6ad591028d5b4e1cc8700acdb04743ce87a92cd95b46255848ead9f07fcb5156cd820e082c0a356cb87161c02936c29f24d95b163c488152d895b2629385aa9203240c4808084ad8f14e4ab256c589b6118c00680aaaaaf011caab56c3802e007c04256b1802a0074042479184065ac2008c0110012136c3c880aaad83136c05556bf896a5af607c850ead77114c23d56b9896a159c24756b7808e113ca1956b586e2096ab59c1532ab9026604b80990d315ac62b496a2ad5f188c23d56ad85d202fab55c2932c355aa60e882e1017d5a9e0e895128f0300cc3c056a5889e18c42444205840a50b2b51c16529a55a86292857cad3f00e40788084ad3b03ec199569b896a145ab4cd53d02f6016c3dd878d01555a5e40a8820ad2b0f9cb49c407114d5a4620582ad0e950bf617a82fd0d315a3e0819584aac3080ca6953558aa204d2057c0af2ac2540a03cc07926a95a360b28569028d5a2e022849f0c621df4b44c7d504cd5a1e01a815100861294a7456858ade044c0a35683892a125c03e802901a95a0613f8231049d59fe152829d0c4d59f629285890a85512e253944aa46303ec918567b85f209ec01380d4acf3023c05f4df9acf237742218df8acf310fc2208dd8acef026c961552181be5482b3ac3b52c4d59ce025804d2a6134ee69d8da91bf20d7c69b567181be347ab37c14b2cdb0404099566b82824fbab2fc6fd03f207cc1d353afacbe4ebc6df566986be540ab33c7a30239599604580a8aa4f183c30a9526acc7038468f566183f60c4269dd6611a760d5c698566186b20d6c6d6565f85160a146d2565bacb61deab2ec0e319f1596e3cf8122acb30df4b135657812603526e1cdc31bde0a046ea4dc3851e0a146e1563b895658ea727cd931c9e17ec72b56558f5e04d2b29c88310020f2ab28c0dd250d589e30786152c4d593e30c8d8eac9b053409a564b90321ebab24c04700863572b23cd810bfa3812b22c6fb0c22184c2488578ac871bf4308861504f610a41d056419b2658fe72985fd1c9d58f62de851b0b39382e307861128524e5c705563b8c22184c2b38492ac4b00ecb1256398dfa184430a83a10746109c13d56379b7e35241ad8e06ac6b019c4038468ac6705c492a94e0813b12bc04e5631918249541e3562f8c1e1844037806d0ccd58b60f983a0ac57381c2218dee9b33366470284431bd558a607a850eac4f0a7412d4e0b9b42382c2218df2ac4b042404a92c2ac47183c308808100fe199ab10c4b72ad9587e0c58187005d58769d58448ab27171c612542ba72604da31ec0430c7a3bca694c67d0d0a0c3231ec047008a3cfc78c8d290c7618f438b95930e3134a60228f19008e3cfc0258d2b1a520e6c1ca8571008e3cfc695942b27e9212e40c884a8ae315c4380561b8466095ab0cc7050e062d9ab0bc34f057e0f6ab0ac62d053e189227bc0f301f613dab09c0f109f1584602580490435583e0c992d52c1b064c16083e2a5ab1bfc96a42c18d2e0afc1608cccac17146c2d15609883e1d82b03c29d04bd58162928700a4771c2c28d923aa83b168c42b88c7257d4f469e885b72839580ea298748abfb146cafe523b8b6a48ea91ec609247958060b08146abff1bfc2d2921307c557f62da928b8e664a2c9c455fba8be4af496653ff89861afc34f85b50e6622dc45788b9106e4c243ba850927fe167a9b7c28b26dd57e62f28760abef1d8c9eb55f5a0ea429421b9086abe7219c45755f1916e21b436952d58b62134c96a55ef8a5a15d29e1c70b278557b63b98734abd712f428255e9a5564bfaaf3c27b073d579632595e38d764b32af0d2b30ce60f12aefc32105a54b3635192ccabbb220c3c255db853e097aaecc5290e2e12cc23d55d78d7a102ca9755d588160ab4a9555d38cba1c72ae8c485257e1774ae7c8c52b9b20dc28255cb8b6a) (q (ReplayFast.packedGroup 6 0x1d7aaa5c07d2a9562162f5875eb10706042f75881831a484ac3fc42b0eb961f68e18f3103be400abe2c5e9084a064cbe2587b88120f12c3cc5e930ef060cbb643b386860fec1d958759e6a401c0e290a8a54b130c0b984090bb24a92c39c42b0ec161c635f9114b0df084c3ab8214b03304040a59818a84b0ffcb9443b388465092095c34102560ecc1c1586d8d9a18fac35c31d2fa160562009814b0b71b44c2d586990da218ac12c4071122223c44d92550fc6203cc1258678d6218b2c32c31d30c9616e2f5985ab0cb1b0436b5863807e00f43165861884a6132c2fc5bb2fe56176368985b885a1d8210cc42b028a17ac10c4a738812101c5395859899a13e2c2bc18d057621eac2ac82d09b9524e356945f062a0aaca4988b6b0a7046c1b458518c121b142618882b09f1fd445d41918692107496381912702063c961584d8302526ac25cb27062a2e2ac24d21f3085611e3478700a7e30d0c9f8887ab08b109c9a158438cee1bbc1e2478f875e1e3c05558418ece1e1ac1fc13104c20e9ac1ed279070960ee1da871cb07300e401d81b090f70d0c43d58378556577ac1ac64908ba18923c7c7f90f1d108615d83df88420f7ac19cb4f0c962d52c18d7f3174960be25e8882b05b1f4c133582b8d96220ac14c6492a21609e026804f0c8d609618e86c1302254140df8448b047296c18a8a6eb0432dac18a8b00b03f2d0c18a8ba4b03b1034a4755c1881a5702c0dc23307455706a2f92fb2b816066a7881328c531acc31458178692107cbe255c187ee5702be3c41f2f8d5fee30497fa8edf1f543b7579f86965e7a9a9d35329c160561a08380b027109ca6b5811880e0ac41e4580f90f248f2c06c52d0e01602e3628884b01300b423797b2b00f0d3401758058d7e1b4ac01c2790745600635a977aafff0e4418657fd887a110c84e54938fbe0b5243fc6c10fce21b443f949325995fee38688a0a9270984a4957f99002487c3f3880905da111413083a9073d5fde366864090871214421923cafeb0c8422457f38da210a43b057f18d421a7463857ebafd62a542038a70805700ac0cc57ef80b20662bf6ca9507d22972bf5c409081a2df2bf4c0f301715f9e3578882afcb2b5c18e8a70afc73c2c7ea81df21855f8635f86d6a5ab108c15d83de85830b0496a83e0af8b5f141f154dd89d213c434c51698846537288ac86d0dad420e8b491150882420abefc67d0d1613cabe8c6c10da9400632e86409e5f3cbc84c81c520015ca620d9728af9b5f44be68b58afbb013c246802eae3f0c841f9971eafb71a2c2d857d9a4f20c24188829b2f715f5e34e864b2bca21aca5e486790ce223abeac165028d563e13c958eafa70a8c19957d186420c545dc57cf8096012410c531ba6361a5c2d657cd863a2bc2be5c309265a0c42be4c18107bd5f1e92797c58d1a1d82be1d12b086a41dabe0c6a305a95efe27a84f9007e4b4abdec6c5090a210c31b57bb88723d7abdcc0ed06655edeb04868d25e95ed616092d507c55ece316961504ad5ec643c8636a63b10442f0931caf5f0aec21083e2af5b10442ed9306a86b4f0c28d85d3286a2302bd5d2cd2f53221444757a7a73a21b430e82cb0da95e960b18146af47192436a57a1820e051abcfc2b904e608fab9cc6c12e715e76bcb961f0b5616b429a979b89a600babccc277047d5e5e29984d10b51594e3929652af2b0f9c34e97930ef25e12bbac3f3062a0aac9f354c7a98e1a34bba579384920ab4aef53438d9e544413c864926855dbe45786732edd5e462ed8173260e1d3433986710dd24a92bc7d20f2a225e36256848eaf170d241f057898d920c74925d24b260d5e1e9f387e11175514ea2992b2a97f56949a294beaf0b0cdc1f695bcaf07184438054a18e5a5282a6cc72d29b148d63909234adef055cb7b56b789365ada08bc14f022d02be13f80aead170a14b4555d98a6e5762ae5c5bf2b95210e2ec8842a7e31cb49f853f5809e4fd2ae3c3e72b8d212e24e884aaea71294ba9574b81ba5d2ab9dc69f2e755ce634f9738ad230fa4b4856ff850a5bfab62c0e32d895aa604796a8ab271704ac9559781ba565aabec14d2af9574636395d0a7ff17349ff552d895e143a337c66f2a59428601d90a0ae9b0554ba65747895e5d1a9b9c04b26e55a9625196a4af03183cae1535582a24d52b34c27f2cd159ee076967aaeff054c08e553b81ba54ea132c28504c9522e2e6948aaefb03ccbb3575b895a5d6abaac29f2ea95dee2008a30ad6b0a74b5a56cd82be5b32b57c4b32d5d540e13f9502aa370ed4a8d523d8d8a48f2a9fc0dd2a7d5de614d8258a93b1a7ca4e54ad8d3e52b2452c14b11490bde14a82f6aeef0a84439463d808218f2b2bc0e92cad4a0e2539282a4f300f493c52358c1248d49745775883e493aba2c3472e89571e20395c72d2952262ec9488aee74d2c45d8736aee308ac1148084aedf487c1e2576d899a16b2bb5c6690cda54aabb4c5eb258115ce36692c10ae6191a9b3c2a126cd158e2b1847aaecf0a6c199484b82a2113c2a8846510961612bb2c4a909295d8e29d8700aec307fca0b5403841a500abafc04302a21dfabaec2850c320936118824c860b0af4182809eaeb718ec248575981de5d5e1039416aeab188c12d575385225d460ae877eae9f00dc408877f000e118aba6c35b0245) (ReplayFast.packedGroup 6 0x117430f88710fea2de461985270a82654c08d833506da656445684b324ed49164d58b791866498c4d4818703164b0c293872b248a2f1c9948700a48b11e461d86a507ea4f3c45b939d248956deca3853ea8e31ad491b8545035a13ea90dc8b90eea22dc41685272d9216bc2dd84bb243551a645c8775116e20b429385410a8a15fc22e85ff09ba16ecadb53ff8e0a4ffa5bccc4316f2303c58885b318522a442e182230642180c431886d321e3072925c5890bdd311e05197ee96f330a454885c304462de42da8c4527ae48dc1f28b110ec6311c621841124952de65bc94710ec62de46148a910446170c622946932eb22e43ba8602a48b4914588597381ee0ccaa38cc291522311c2088b790446170ca388c45246e0f945888c4324971af4190924ab2b7601c3804b79a7ae31145bc8c4732b6310a5bccc291522088c86388ab16f165c6a71971a96f330746148a9116f202f4a798f4ab2df1dcc92f8bc6b2db043cca6c09b033151a6a378c3b270a11e4ca6870528d22f1acb5c5e325fd491622e8479248a30eab78c4b72de165a67a681c52031656e6148a910d7a5eb446288c110da1dccaa18bc7025e65a461d995b270965a6aa18bc7279e0f94a66593f8c92656294fc6c7286930a660e993f253e654461485c532d230cca0785b310aa215c984886d118e217495f85ff188e15fc3b187170c92310c3509804b2d364fcca88c292ace17a462392bf118a21b4588996798866596190990eb27f65446148c0f327e48ac6219963188e57dc94f59638b8e65863859320b2b719249668b10af13103cbc4595987521c72c9fd29f181e4f5cc9f8763188d64fe62186bd111e4ac4588529f988a6564c9f8c4732a230a438585c718862c4435e83f7253d65662dc85b5181e30ccca2c18324c564fe6228c4332b21a7ccad9945085a2de4c9f995f916e65764369864b2b316e42da9959181d651634f875f0ec21b445bc9865328a224460787730b7264facadd951185217a460e8c330a36572c1fb8b10b2b361e4619595796220fe45e3595582360db2ca9c541023652145888bc704920daaca8c5250b1205142bc994fa50614faca6c7330d3e310aca5c5b528dd652618e8448b28f15fc30259458ec63114c3288910ee664fc2da94671865650e29285890aed65063718732b27f2224588593d811202fac9dc4b1007e01240769366b273162429f5937887645ea379c723281e146c3795881b1024862c9ac76d0f7605e21efc2bb03020f7aa3ec3fb025e51f2c99c51b0ba24e22ba0c4a12e8164c622e811b0a8964be0808780b25b12fc441592ba55e5aac320592988021d0abc8c4172f21622e391988aac1f1094b0759278e4e570ac92d8a92f1d60263599808ad530384b54523b8b8248eac72c70b31c918de384863683231a440c857f18d3e5fc2bccc34b2f3152f635494bcad6b08dcb5a521987fe0634c849218a8570544a155921897a6482c91c4bf0b6613829dec6a9297a09249de59218d7e594ac8fc6b130c564763bc83c4b23721b4c0253358bfe4cd4b9e591990be17fac8bc6bb0da5645641c87e8b207023cc81591388ba1924a17554182025502c88c2b10789643e35097e0b21b15ec254852ea8870faca218736b2174c7cc84c6831461641e1f38366b20b114423d43cda4aa4b641e6566183fa5982c81c1d12a796406376940ab1ff1a8436b58fd8d7a1b4ac7dc6a1164963e62da85b9163960d6369983509bd0f361e685a2b05f1aacc1758f78d1613eac7ac6a917e963ce2588544b1e312943bf579190a2495cbc858ef8b82502ac76c6c7165963ae0be802eb1d3172c2ff58e78d8e2f7aa0ad4150b59639636385dd0ea1638e35e86c7155d638623e8504b1bf02d40bf81b4b16314c496998b1005d637605a84cf09f11a5634a830ca8a75daca2958db878a4d1439d58d98d3e1ccac6bc4af0a295236303948d28dd06561a8819507b963560258049042553b6a7688b4b1a712f4a2bc6d328ae141233ac8b5115e22849848674af635ec442058d1856262dac67c3ff2f915f9e25e97e6ac1f17a4b074897912e144e28993c2b19b1af49e158cba4f20e8a9dcd3b927cd632619b836ab18f21bc1b558c5882e5e12c61c5bb042d54ae20a86c9056254aac60c52d298562fe05d8310b17b487c43458bb857a0c42c5cd2552f0962de36584bd110960ae261982ab16b17bc3af5361a6c2230ac59c273073d62c6bee846f88de116abcdd7972f3616a2af0d22b243e5782c57c2732f95602e304980a8c6f1b0c31b48bd87e20ab435688bca97304c4a5c5897b12e0e12706c3ef1c1962b619b948d2b4962ae0d981b9012a0662b3dc2952cf562a62f297f2b14f08dc38058078696601a086c1830219494e2059252b14b5a443ec410d8bce0432c4dc6af3135628e1ba8700b1434954c219232a78b4f14974589f8fce6072c4ec03d00760e1ac4dc6c7097a54bac4cc5e92fe557e636895f8af43057cbd05893881e624aa67c315299d625e12a825304f552fe35594beb12b0ffc98852b18d464ac2c49c6c9256562460c694deb11f0cd451883e50789623605a81b08cef1ffc46195e08cdf19dc33757738d525772706d773114d368e6d18e0c8a5f15dc2bd852f0921622e30484c330154c5e39486d1262d065e0cb81952585526e0c6949ab11317a4c3958878bca))) (q (ReplayFast.packedGroup 6 0x646e4ce85b50ab215fc2ff84c3009e012c42f92d92712223428c857d134164662df9202a6eb1494ce052038b6a4084c8c45598ab22672810d2d90ee6502c37199b68c87088c81045598c8616ec2bf99cd136e4dd437186dd0b122684c8d85ff10c2217441f922b0ab24afc2429202b23716e4c8d8998b39b190c027804d0d6216244d093510e1e1d8c9c28645137626644d4997f897a57429bac6430b7615fca24899926ea646e359806900de16d44d184cd08f2145427953758b7615fc9fd93750e6d480e4dd99cb1351190e034806f0a2a269c32189b70d4a1c7c30385bb009e013402489af0d7e480c4dd991b1352191432386490e1e1b3cc028f4523da44444a2889109fe0b94919591b8d4a4cbc325991b1189480e4d78643136e269c352806d00de672c4d486670c96601490188910eae1c4c3b991cf32fe462a321c9a700da01bc32189bb339626a43b189af0cce192c9014643934e190cce688db00d601a4027804d0e1e19144d7822d1352088c32590beb39b310c2f399cc9887013c02689a1257e1c3c4628645135e21b44d4869d188567363a385890bd9190e3a3804f009a01b4037858927ae26842f689990e7e12f433e84fd0c8657444d459cb8d9a609ace4c1c521755f6e18e97db30c9671ec27836ab2a71ab4ca9526d807a49b2ce2ceab1da60e44761400f823e003c12759c38b8e1704651534785564d1ace0c04b009e15f2be2c9e513c600ba9b2c34b0e01064e0c997c50dfe4d92cdfc441087646a2b82c04f2e0966f62e2850d23ed62fe13098beb3772304cdcd255313f102cbc24779ad2a1de4bba42f18e46572c376982a85d70bc433982eaa54b05c4c0b41e7881217640f384c3056205cc95285a30882627c42a52358d860ab43579234b36f16dca034201873e08041d15697ad2e122acdac4c3326650042854f37837e3cdacd9c4a90925611e3728734a5471c3495145b18e56611c2d859b18e121d42cd7d32b0e5616bc26884d332b566b6bd098cab1cb5e1492b98e4b357101c8a059a9816a13eac24c7250e6a22dc4579849328d4c6698c83caaadf03d4ab759a7a73a52f2a94c2ad07e2102c3fdc7fb334e1b94a9459a7a5661b743fd59a5a42e09eacd1c69f0e69668642b88c710b24d2ccb7599f853e09621a7c34f057e0f8acced003038a3cc2ccdc4710a894a8e36292a2a90f1cf4a4386d4b3330a641d25997812a00bac06c72b3019665643b850aaedf1bc437486e307d6514e205976b28a65dbc39a5993807a00ec1c2599186422922cc7c5f908915f6e93a8448a6cb5f6c3b053278a3605cc2d1489587e222549a293ce8827104c2e6822303cd1efe37885a283cf05cc26181e70f7e4b6492a85a30de24d9297dd45f25f64c9acc6c8af279d662e1f29728a6b7181c9ad58d18e4a6342c01d803085d662634b84f2b30f452430c90dc89ef01f41ec84f6b30b1734647598388fa61b2cc0c5cb183165fe21893ceb2fb0b5c07282d285ab180c07380e305a9516e984945aa6b71aa49ad597b8d8e1b245b8524184c24902967c6bd259d65e68ec81cb1e9165de915996f8816545acb3c6c9081e4c1acacc5cf0831655e9559306858f19e41635953855648caa8bd3070e9a19cca8b583fb07e157aca3c2b13055603e03e808104595ec646284188f1f038c112878ea33b467487254f18202052ca78572b8bae4bfaadbd34b11924bfa3fbc7c90fed5326bd8855ea8d31af4983529f862e0bba93bc64b2479210e3868842a48b657ca03521b8c96645a622d80f10a9310e3259804987762242f497da986722e4a644637808e011431b4c298b9e2afa60ed47307d20c54b0e4c0f89864a7a5e3c6bf0d822e5a271c8b710da5ce2163c2c709c52de60e58f4a962312ac2494a918446173430149ab863a643a4d4cb791866149c4d489ab188a1c143818bc7187604bc2a28b1108f21ab41fb8c0f0b7251a439c49ab93522de46198527135616bc60e857f1522303cc009471178e11e43838c3a983b2de461985272b5a15045e381a30e0e5ccc61d4a91983a310c5888c291522088ccb349ab98862c446148a9104462de461985270d0613345188c1d1356303a621cc2918862a424d4cc29152226a4621c5cd183926a690d8c4516f230cc29389a9178e5dec33f99269353486c6229245181e2c446148a9104462de46198527135216bc3418a31183a26ae6219959328e15024d4d21b188a2c441f99245181e30a4548822316f230cc29389a90a8a066c0d19953212126a690d8c45248a2de461985271352150493b8c3b03465cca4d4c45d243631149228c0f16221abc6148a91044615fc4d486051876218c124972a93532de461985270e5626a44d5818703164b0c3808471300d49165bc8c330a4e1cac4d489ab24c613340c3818b28e24b0c236995aa43726a44d58b791866486c6079263030e062c96194670b7630a454882230a4e1cac92295b70e02217c994996f1621486e6148a9104461aac2dc940928d2486c0cd81a3213204bccab521b96f2486c619546996f251a46194c4387ca2c446078c291522088c5bc8c330a4e068c0d485af09a63074621850d0642659480f907511364cb44078f0903ae1122cb3c60532b3218c4369966b2a7149c51886830b5e066c0d0909909b63a4abf7d6c9263e068cc84527796220fcc1248c0f0d5e) (q (ReplayFast.packedGroup 6 0x4fba71ac5b3199518d638686349c1716d42dc8c6a9bf31a3c33f99a89bdf12e427e4d6b8c2a184cc8e4991841a5a32438c6bb0d7e326a1dcc0e901090d9e19b83ef06cd07a60f488710e221c4c6b586870d22185430983b900e201a46fc8def13220cac076842706220e54109817f31d537e6034807100fa227407c8e0a9bdf590407d8df92c5658b24c8cd6b2c7237e21dccd6b03d221c43b28711076e0ccc6f783b9076a0ea430786110c2a184cc4a8e4f145a5b0cb5889912a0e00bc71a864b147537be9338def064258b6b168a5f044636726f7cdef306635f2b1cce352c5658b271acdef1b3a5f3421d84271c6958ae1908d7d2bcf17f46f54df99cbe37e46f455e38cfe06ac51849918c1e184451695072ee2264449f97d71475541e4dc893d131a0fa419093ca9c9f07a443887110e2635ac37d8e0b095e14fa705ce591bca37e6190962c90e307a4307861110e250a425b8e5c90e307a46b58e6f076e58b41908df3066603ec72e41e98dfa21c4b1199f703d21c6ccf184b9073e0e8c6d48e0a9bdb37046f982cd1a051ef614c92e083d321c438799f72c4659cc37d81e92a620a643de41e990e21c3ccfb96232ce61bec09881e90f7b4c9429f41e9aa0e21c4cf887650cfe28c46fc95e31136203c44787bd07ca1c3cb118d6b0dfa0a641cf84052bce677405d8ded0642645c52f8e4f2c7e16ec0f455e7aa0e1d9433f8a3107fe10baa83c87133e21d94308860f2bc6226c407867f14620f9438796230dfa541c3338299073e109cbe68decaa0f59cc37e86110c2a01dc041963902824b0ca83820b019e579aa83c0832c7221c425b99f10eca19fc5188df92bc6226c40783e50e1e588c34386911bda393cbe6820f061937e6cfb96230c1e1844656822d035206ac0cf8df90cce541cb154df9ace61bec37e86f500ea0a646fc93f2b3ef183c308956b80fa55aac8bc8710c1e184425b84610ccd37b637e8de91bd617dc2fe8ded1afa11246f280f9045a10140fb83a0abc719246b599170c1e18445a795e319a1645e308869d322e2d5419086dab22f1a74c8b59f58d7657ea3fbc3af0fee540acf8c6110c1e21c4151939700fa0cca438c8710e316476b0f932ab067183c30898330c96088c56a583384462b3ab16c60f0c2260cab15c6fd0c22185403e8083045a58e413d8df983ea0e7a656c6fd045a07e4b1648718e3a163465688711cb2145407d80f91bc358ac6ce4cad8dfa1c742c486f50c2216349fa8d6b0c1e2d3c6688cad0642378464a84851c853786308860f19a2325428a848501f63782438cd6b1bf2679cb3986110c9628e45aa832110e2117430c8da706566784cf6991d33df068c09381ad27dd67b637d854490e31a7430899ed17fe1c1c1f982490c3e36b443887e12f260ffc4d459ed8dfa67c26fcc60f0c2a37e412e59e78eca1c626fcc60f0c2a5de46fc59e18dfa0bec17c839eb23b19fc51887649bf3183c30a82590dfa6474095807b05260e7c1d18da91b0b37e46c28d81087a35f2c8ecd6b0c1e1844cf996271cde37cc1909832ac4f183c30a9778aa0f1a1c34884272c7207cc1864dbd873a0c326b5cd6b189636f460195072c4e647433f876507fa28c2c8ec60f0c221c6414f99e0ac4f541c6de8c031ad6312c37e83fb0701541e6de83b5180536f61a98dbd2c4e541c3078cd516b209246e0550786a636f4b13860f19aa35ac6258b5907e609246d683ff0ec936f66b58c4b1b7a1d941a9860f19aa18545ac825d07e609241ff8dac9b7b35ac625860f19aa1bf438c864933c60e7c20d8bb927762d626d4c1f5045935aecf6950706a6679c3078cd50d1e1bec30a8b5904ba09246d48dad1b7664746bc81a9033e34c42d78d6b1992164c0b98dbd15b259b40fb8d52b23b0ab419b8443087264749f359edaa0e300ccf699ef0e3267ce2008764b3df300ca8386fd33de67c60978384b3df183c30a999eb3db541c37e9226aa0f541c18983a933ce183c66a83b518062d649e5c3370e0e0ab412493e727960d9acf5cdbb0c3238eacf4c6fb33cb12c42a0567580125dfaa83d9e50752679c3078cd51486290434386fb0d221bf430a8613076a59d46018707066e2d643bc82ad04922ee46d383670fde487cbc283cb080a102421d817106120c3456c8d79072a033c0d49506b3cb0ed4cf259e787d22d62cf2c60f19aa589c60183e727622d62b3bc10f2ced678e30786110532678638d99df8972199aceec6870d2209bc18559db8c1e67329b5c4b526d567662e5932eb3af0c748a0591bb2360644ce659d581b602aace9d15921ee0b3476f59d18bd65edace6c5252985646e01d803f2cf963a618a832112ad5c862928540a8c70fac39c4c43916621dc91e49a79e8a140c8f649998ab201a40379721136e26644dd99cd1346267428a85bf0ec648024ccd721136e15642bf991b1342171c4d389991886171c027804b203247cca3185551346502c2d9930910ba63a2621c55900d2013c026806f0e1e145c32289a923d612144ce49a7b2365c844db93d70e1e4e144d38c431339646e2ac9374b1d363a44ce57218ab2013c025991b13465c84ce7c52d0af95c86c8d89a3339a26ec2ac857f1342519c4cc85b9133a5c84c7459cd8ab201a4027806f339626a44ce8515336e2684ce0c5c5090a47aacdbc52d3381646ec8d85bf1339) (ReplayFast.packedGroup 6 0x37fc6a1803f0dfa1844b138db7070a0d6c5ee896b1cde0a5438e84b126f10bde6a186fd0c2218543de82f728de34ec6ff96271b6e0e141ad8bdc9a7718444f0803f33d222723dece59008202ec6f29663051e1ef43cd83931abd1ef672c828f0d1e183c33f86130e3a12c40b6847b09f21e6c0788da91abd030e37d860f0c2612bc07c847b09aa030ca9d81bb0f7a5ba42a047bd8186183c30984af08f61354a9d81bb018b03e40b3822c818713b40208d01093e031467680e1051e030c3de816103d656ca3dec4ed19c6066c670879b829664ba061c0e1095e13b401f8ce50186338c0e896a70f2e1e843d68d3a81873394047828f01c2127c07c80410176012c9b9816127de03fc0838ce10f0205546779271053a33ac67482e10462030c13283e18faa1e6a062c4ed1a0212bc05d803f018a339404783e10f7a016c06087970f421eb469d8ce300964fbc44e810719de055467047bd89da33f407c803f0f7a0b64c758ceb0c620ba4679983319ca0f8404780bb0df61bf437a861119c631fc67f81fd11de4d3c0b393f298ff164c2ab953c818b13b4343868f0df60314b9181eb03e207bc67f876118fd1ef627680bb007e33941f0808f018e1e5c3d087ad1a76338c02593ef01fe041c08e8ce087c303e40eb81d119e660cc67140c581f254c2004c4b30012037407083e109da580c67640098c1e184c259847b09aa00243c587972e1e0f8407c84ed2c0633b43de80c3018a023c0dd8ce52a631bec116819b1c8305b42a047bd85b20b843de8cea8013183c30984b308f613540208009037654ecaa34d3bae36041467093551c8100263d0860f0df61854a9880090112023c1f084ed19ca066c0cf854119c21c54090999f1a7554c6a98860f0c2612cc23d84d50082030c3ca87890156551e1f084ed0f42183c25986110cce50a413e829f19de33a401a974d2a8e3384720c53d19f50f8667c86910dfa183c30a819d2bc606ac0d3999f07c20e1c70d8d431c8236daa98c60f0c2612cc23d82d90f7a54c46e882e11bca0a8c347867f09f203c419456038c1e18449cb556181f2499aaa3c49d2ea154c607c96230459362e30786110c26364c25784ed08f6339c26a803101120374055878b0f0e1e4c06182d91b161ef46bd82e1272e35f26c5c7a10082367424f94d31b2e14f4697971b1aa2362c6c0815505221dfa6c5c3951af60ba41c98d8aa9a7127c3e980410df615fcba985411b0259646bc828b2ebe35441c983951b165bfc6bd4e4f87e21cea720c35f177e2f841f88af69c7f1bec307861333ca11ea71dc68f0c1e19fc30984f908f601bccf48e39824e393a71bc7570be538b62b485ee9c2b1b0cb0144ed8c1e184c25784ec9bf710540f44c7f83d21bec30892830afa4e1c63f4dcb82c2534a6d8c04b021e665a6c7c6fb0a81356e2818e429a7b551c0544d1998d2304c0b98aa2821304242ac4cf5820a04d2084c5890211057ec7c8b24821336c4d068d3d0dfa0424bd08cf5074e34640af9a0b0be134666d885592c7638dc67a8dcb341a34f408497a12a62184438a8e3f0c62356c024806911de34640e292671b1d35be50785b5146d33d60848db1009a057c2f745598df614fa0afda0d1a7a00ec6b541099b62683469e803b0d1e1a44084804b02be041c0fb9561041e08349618d8f1c5a02940d684351c2904266ad81090ab235ba084cdb1341a34f401d86fd021205fc1049381258515666d89a0d1a7a00ec37d86910dfa05c467a81a7035207ec0fe8e1507c238b41df81270a7e15649f74cf5b41a34f46c78cf5035a385471d85fd087e38e472087131bf533d60dd8d8f1c7605340828cf50116038c09987ab0f121edc05585b302f5687e08392c29323041c4c84e3d8df617cc2f6820d0af136c671e8e3b341a34f433f8db1146206a4d0f4db18d1e19fcd1184fb19ea38f471d9a211ade164c37d85a9341a34f43078615025e09746d885f91b1e06a470a82d131f22d12d11ce3d1c76683469e81a7343d6886d068d3d1c7638f40cd9a1f8bf2363acfdc04933f566ce3088613336568763c49664b32f18543098039332d686e14a82f925c168661669a14b42f183c30a825cb42b022c07280a8b4271e7cb8d5557851e555ad08c0890151081617d8204b41f1e7cb595a0d823667b2d05c7571c8168260f9822cb40f07fca165a058096041c72781f3269d680e347867f09e6092aa81c2d12a05098e1418262b40305fc96159ff8e0e1c145a64dbd8d0e1a446de87bc9a23037c0738d109c9f00ec72759ef807667bacfed9fd037a06fc68359fd9aa2074468559fb80761854309809b021200bac6dc2ad31b567e66aa8d650c623572b96c3211bb951be7378e429cbf127c24e8e5e9cdf39643188dd09baf375c7374e4d8d4a1c0cb96946e9baf375c3188e4cb3ef136c96859f185425a72cf1ce6f1c8218646e05507aa0e3672ceec311065558b634886fd2c5966a60fc9266b17b52f4c5e97849ad3339c6be82cd1af134266a78d09038a35a2c8ec29904f5645ea5e881d116a497ac75c29525c160ce0b08da89a2f0a241468da69a27342c689843f1a2d5b0e13782a689db13b423d549387ee524ab27c6110c2615ac24956418d5616e439c53c1a7824f3ab1cc7b902f558b60c283e0ac571bf4308861507420bdca985507ac9e35e2727c1a70336))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc29e84ed1a86002408484ed1a0e59c40a98d21034a18543079779017e12c47298db71a3e35cc2fc80411cae58ecb018e431cb20a2c24f8cac9a0f00240a98d21034a03cc08484ed017e12c429e803f0df61bf4024809334364b0c07f811902ca593c0428d071c8609f41518d2f0f02127c72c4d2181e618543079779021213b405f84b1007e3484691993b26ce013c025800902a6042405f853d0dfa0e1c3088e431b6e386c68f8d5f06be0714aa0897b090a25aa691c009021213b46914d3b893e4a1a697c2270011348e6ff843f1c35348608480bf0a7a13b46a14d178c1e185412c8da69a274894b37420581da0812685d7170ef5339eb3a80aa995b040c3c04849854a4c9237ac6870d22184430a829704f649c41c880fb289d032e0259a1e817f02fc08484b30012580c06595e71bd1032e00480bf0212212437a80ca909312cc307861128511bd610e84432c8d032e06584431c05032e3888e60817f0024084803f0df61bf43088ce7095e13b42a0812d017e012c06586f501b6039c071808519be33b49419a1b05420e7ccf096cd280615d237ac109007e339c27686fb095e150409380bf0c261854025802f010e183c23d84d50012184437a806102b632b467d9659072a4a0c0558db91ba6542c3c5823130591bd6084803f19ce1bec2a0812d024e02fc065804b1ad6521400486f51a16184c30a8109007e012c01780870c1e12bc23d84d50df6150427680090d0e1a4437e861127de03bc94180851a4609f442497a10aea500c850839f05420c22424c60f041a345c94088491a26011c72285fd1c8d345e37e839f2cb221246838d138ef61e240558cfb0bf633fa37ac04b0212049c2768009043a00fc37d861107261bd49f792832d9a15d4a0184291c791bd6cfd81a31a25032e0848ce7095e1bec2a081270c26185401f80bf009600bc043860f08f61354096948509da0024308825d01961bd49418d228deb212406f80411a5e5c3c3c587870efe1e4c0ad8cad07260e547198dd303965ab2065c04b0d0e09f49d786f5010a0e7407d80ca817f339c37d8541024e04b4a42860f0c2a34ec12e80090c2204242579645267e348c690964909da34bc08484ed1092002406f860f0c2612bc23d84d5007e1a1c30a80892e1e1e2c3c3877f0f2609f49d786f5009a0b640178085017e03ec06581c51a2e0e446ab4d3b99ce1bec2a08127025a34ea685d9fb1a1534ee004810909da12bc3089645267e348c6978d0b0012038c0188611021212bcb22933f2c92183c309847b09aa13b401f8615009203bc0178085010e09f469d4d5b81ce038c6764d3b9a421dec3c480ab1a5f33ec2fe8cfc9a47397c72284a51c9534860ad814d1ac1342e69085fd1a45341e02380451b99339eb1f8008995b056c0ac8e02909300d40188ce88deb09f497093ae8187110c6ff40098212342c4248009195a012437a8ce702ce06a437e96591a5e030c683808334365404d0283a69a5f00fc0b380eb095e49c4b2f822c9a0f00fcb16812f1a0e53fc70d4d078cfe28c430786111cb2341c6008bfd0c962fda683cd2f1a0e2d5c62483e72761341e308864b1352341c5a94d2f8c1e30fc5a68cd31a0f0fb4b964cad81d6339c0b38cac99cf363c37ac0eb02da1bd411647bd9aca127c6ae46f5807e03ac258853d1c7e1a3c33f8d6f0a2a13e2004c8491a16002408487bd0dea1bec72046f599ce341411681bb0dea012cb368d068deb339c116803f0df61bf437a8d2f1a7606acb3593f29a7706dc2768d1e99cf183c309807d1af11ef601f867f0f7a06a40cd932b034e12bc5188e391a76339a424cd0b1ab62124b178e38909321243878d8e9ab70424259860f0c2611ec685803f0d1e19fc0758d911b2e356c0b684f91ade08b26adc1091a1636446ad4d97896614f40614d919a1603ac08484b30a29342e08480091a16364c6c5c4af2dad35ee20589a88773012401f868f0c1e19fc30984b102de11ec1dc84f8909321246d04d7988f61a3c33f80f92c2535be30a86130092024c01786fb0dfa07cc0f681189ab712cc061484990923972061c68f0df6183c33f861308f6030c2a04ce78c2201240268d1b1a4e348c68786311add030e0d384f88013042400480c3021202ec42487bd0df6150430892831ab6395c01f868f0c1e19fc30984b108f613e40ce86fb0dfa1a3c2d78ce7023219fc27c80f10c2a184cc6e802f2dd21bf40fe93809a5f05f41164ce783ee38b2424c109095e0bde07c8514818718449418d910a06364c6cd860f0c2612bc23d84d509da339cb87878b0f421bec0618d2f0a8206c4b8d87911aa1030e42484ed095e14f46cb849d018635442a881510b09030e09787d319ce037401880bb0c1e185412e94d31af23674b018dbd1afa35ec14382e12e15002608486110012030c9418d90818704243078613018612bc276847b09aa0bdc67b953b037603e46c58d5d02c208b26c5d70f0f161e84acb971b1ae2066c69f42f7895e13b407c80bb007e0bdc69dc04f0df61bf437a93ef024e1504b2793f285ef013ca98817d82fa6802061c1090c224a0c7214009817604246c5800901860bdc3dec1a71c750bde00480c31cb2127c23e868701761a443088d4305ee38c43de8d3b28de374418882e9172134ee1ca8d5f03ba59b23dece311bfe1ef421b8de48f7b) (ReplayFast.packedGroup 6 0x58442e589d90ba6060c4ee45598ab223942ee88e08ab317842f189d889db013c026804b0b7615f437f852d074e109c187c30f0bb6178c4ee430f91c2175c4744265809e012c2dd85d90bbe287cce78a06828703bc0a14221894e64120a1c4a90a21047e01880412ca10426208840916fd034629c87008197478428191de8187002422e855880bf002422e99ec8027017c06d800901c6037c06181092cba337c2769a1b1a0233ac1878cf7089e18c40098ce30196339408281bd01a2122c9ef964c81a30c3c67b85512dca33ea065c009061e33dc22799fb2eb2338467f81c90aae5bec452401381c60424061965d09da340406f8cdf343633ac1878cf70c62032c02496770025032e004860f0c2200f4510861919d1004e009803b0196042407180c301be337cd0d8ceb2cba13b4680830f19ee18c4004860f0c22589c674861901a2082c1108ac881a3339434386910dfa183c3088cf307c607044d48ac9041a033c3b08dfb1755004e071810919ca030c06f8cdf343633acb2e84ed1a020c3c67b86310092036c004860f0c22589c67486190026288406892c319e607040a08ac88027042407180c301be337cd0d8ceb19d208c4004965d09da340430c8ce102060c3c67b8631089e014402f80370c1e1844043811f19e60704009876d1592209c3dd820d2d4a122c0bd85d119fd047e00484ed1a0233a430c8ce10dfa183c17d820b28060e4c67f8cef070a070c1ad8a7c82130424b38800908ba680a084c109018613b4cf8871c8213037c084830f1a36002406184ed1a4e185430797791a1a186401c80db0c2212d413281431a1e18c4511811e84cb12d400480df02120c3c68d844f018613b469386150c1e5de468686190072017c06d804b02ca021414a8d0f0c62099440d846484cb08c402e96888287013408fd3672c550426084800908ba0124b1299ec8213012401c80932586030cd0d84ed0c2a183cbbc805101b61bf43088109265a035416c82fb1152047c18782652e06050cc2e8da51b6636bc0f486311af5099607f80090d1e1bec3088d4f1aa635546ae99f90462113c13289a90b5e1ef43e8430f8c22184c18741438012047c30c809301b60354061932d009200e49619a1b0df61bf4307861101965c0c0a185b130ba66cc0f48cfd1a8e34cc69f8c810c6232e267ec0090c32012401c8093258603fc02d805f01b602e426a940d08d2002208fc0c30126036c06a82d90212012401c92c301fe686c27686150c1e5de402d805d1aca37546df80cb1a9233f408f879d0f9e5c2a67ec6150c1e5de4bbb963681a3082c17d80d08f7b002401b860f0c2208c430c876902ee32e2276c4b72c05042608483b9837654d2084c09301b6042406a425b889e121a084c093009200e496186fb0dfa04c408c810901fe087e02d81328213030c17d82d9035a686c30a860f2ef201743d887d5021210d46d7970b1b9104266e3970b1b59030e6ad8d11009200e404992c30012117405fc6fb024e1512004c1090012341c05f8d5b09da341205fc0091a0e02fc10e80c31b321c4c73240c38012042405f853d018638fc10f81531a0e135430786150bf233f43de827d077234846768d030f161e84091971b06a6349412d870f275e58dc1ca8d6499db09f4147828b1a2d0ee605f8d0719da0a3c1dc4cfd8186087c08480bf0a7a38fc26a800919fa348467f963b19ed33f60048109017e14f40618cfd0f5619fc71f868f09f2087c26a86111a4634b4080971b038a1e8cb26878d0a925c3c99f8cf69a5b042405f84b11a5a3924b278d629a5b58ec6ae87911ae11ef600485f9021202fc29e80c319fa38fc10f815300661354023847d0ef6127c1dc8d211a061e2c3d0971b1a4a1c3c6ba8e670f221ef2692ce6b1ace1e446bb4d038012042405f853d1c7e135410f867f0d1e13e41dc8d210bf2341c30786152e1e52c4681870f333e37b2681cd751a4e5d6473343b99a061c3c68040c38012087c6838109017e12c427683b92c9e36c47218d73008e5acc3d18de5018639721dcc10909da394c08484ed1a4a1e8c0048d07017e17e46f28d5f1cae3974021963b1c86030e0618009043e054c01987111cb20ee469d4d25843e5c6c6af4cfd821202fc10f80090f3e5acc29e8e3f09aa339cb8d8cfd09da35cc6d88d5e99fb02fc0048cfd19ca338c2fc879119fd339e3c4879f19cd0ee668380bf02121a1c34886110c2a09f46e183b92ffe09ea682cd070012039c6f2421f821202fc10f80090a7a3514b1d85f91a8d087e08480bf0a7a34fc6a180091a0e042405f853d1a6a087c6a48715088634da10fc109017e14f42768ce1006200240238d071a6a039c71f84d5096200fc147849f1a5a34dc0b786f51a4a34cc0778d052e1e0b843c587870efe1e4c10f993c9a5b341c08480bf0a7a34d422180089a4b127c6838109017e14f469a828f09da3384004804701ce38fc26a821d007e05bc6928d0500924dac14e8d31059a4b440d8814d2cee34b2692c109017e14f4258816f007e49c4699863119c2341c69a8e3f09aa1a1c348861101765c3c170830b0f1625543e9808504ca0a741188d309a4702fc08486111a4a4a0c6918d709a4b346cb1d8d249a47184494197591c91348607196b31a3f538cb794d078cfe042405f853d1c7e1a3c68384f901f612c428a4d078212)) (q (ReplayFast.packedGroup 6 0x1c403a8331007a5dd412487d90fbe48ac40690d9331e51a21fec26500e201d41988953323e24843648721007200f401f8a2512f226b41fe897f12620fcc15586a927760924c7499871d424354868852f0e7a135c25d84fb139525e64a9991f144a24849da897f0ef224c24a9c97904ca01c401e8075133e0cc44a990dc933f16dc51e831d124125e62db8a3d12420c742db93b5130a24dc4a985b7147a2484364872104ca01c401c803f00ea0aac3518249065a289c8a48ebb1be2267c4bc8891139e135c919499f807a00fcc31862b0d365e8a4a9c7470ec9253e19b952a9243248427685b704ca2574200892184ca255c13289410b6e2574c8f895312420924482492184ca01c403a833104ca24141328c81129e00f4190892121b216cc4a34629807a00fc31445b7933e00ec01f85470afe16dcb3e85450a4e274c4e09961240627ba4e0c8c70eea567a4cfc5b70d3e00ec01f89212cfa15144e086ff0a4e658c4e288c1247616d43b987050e72259c1f2989c917b1c2c4f945b784ca255c36488bd007600fcb3e89fb0b6e320450948bd9262099401d803d13ea255c4e59261144a1c0c45e89ad18ea0d0c1f29993062a103c4cf47fb87e21fea4fac265007a255c4e5897f055649841fa925f062a5e1c51249f38b8e1d224edd2ab31b1272690f922b0b9e105ca8b49bd918a21b4c7e4929926e647c494499f87524f024bcc03d007e1acc3164971a6d24c1a36ac6bd0da924b691587ee92371924444c6bd25990996444803b007e246cb3e892d14021c2c4b88979126e4ed44c2807500e601c403b826511121d1c01e99bb049226cca6f841b0302063447d85f1082243ba4bcc92d111200fc01d967d14021c2c4b888c510da00f45138a3d0c5618b435e86490d361b54190893692e301d4039807100ee099444487490d7a28f2496c03f00764e9401f803b2cfa25e4498869f125a4ed44cf87350e721c142da8970933f0f94b9494fe932b544490782790e2a0e8c1cf84272b1924b603a807300e201dc1328889115e48ac997892d00365e3a4bcc03f007659f403a807300e201dc1328889132a25e499789f532c228ba4bcc03f007659f44ca93b5111200f446288c110da1dcc92f89790d86267c4ba862b0c924b344bf499f8d5a4ed438193cf331626f24cac6ad276a01d4039807100ee099444497352a2219244ca88c511821dcc92f897f12ea1af438197a7279d26564ca991712fe65844b64995944a65844f9491b9392181c9da8889007600fcb3e8c811242246c4e08967138a1c1c4ca99631395265628d88890e164ed44b387211186228419b94251329246e4908c81007e00ecb3e93b500e200f403b899f13de25b42d9851721e6092448d499f91121c2c3538c8100ea01cc038807704ca276c5028749118a21b450986d30c92192c4cf4a0591121af450949db9112005c00a8019003612fc2d994350d7a1b1cbe249c9b23e22240398071007600fc03a80772cfa320449089f31412272425f85b3286a1af4512479b80861e6a4ebc7032811274e2e385c113dd25961ff8964937b497c39a83f112c9267ea888a0c8b6f12fc2db943493371ba49904889807600fc9d28889007e00ecb3e8a0500e601c403a8077143a4ed44c6892113a6503c42b88b9133628b4c8f94a31489266e444892113a6287401f803b2cfa2814a078855273a4ed44c68a39297a24f2490c071007200fc03b851509e9238e303937e91131b446408889085a5cfcc2e876311c5239e910940e91c701c403b8515007e00ecb3e88e3140228644f38a3d11ce273ca07885510da659449b48e7807200fc27a48e391c6276c50988e7276a25c2473c6bf0e0a5cec49048e393ae16ec01f803b2cfa239c4cd899f137a238a4ebc69b0d4a1a7cc318a2491c7238c67d49bd857601c403a83432f5e0ccc103830c91c71c144de89d711c6572a4dec07100ee145401c803f27a226f267dc96912da338628d95ca933f0f941ef499b933626b44cf869f0a364f34ae548e780e201dc28a8039007e0fac47389bd89ea26f44e089cb0a361a7cae548e78d5616dc25f9463115e4c242cd88e38a324ea2444d7f30b76320467088e7007e00ecb3e88e300e601c4116888911f633de3b188aa911333842da8cf71112233267bc5b50a3622bc984859d02e260e2679c69f0e7133be0ec81d11fad33ae78681d51dd133a620181b899cb1bfc2a24ce3833260e2670c03f007659f464081bb19bf17bcbf94c81807e00ec9d24bab8516128cabe4a398c92544451c43fd87fa4f1a4d2c9a5323e26ca564c6a50d5a24a24f5c6ad31b5201604480dd1a7a64f2297c607110a1f649f3426584ca02144f58bab0b760994042801b100a109c64081450a5e4a445648490990327ac13280850b96171c4eb49eb84ca02142dd97f313d632042e28a049903099404285bb2fe627ac40285bf021a28725d5c5c10b96276a564d51104f21c541d2452f828a15dc29786ff302528e6520864b14712886a5e83ed2771237e1998306900b099404285bb2fe6201448085cb11bd22a61a0980c900b099404285bb2fe6173c2e689ea8f7b100427645b1900a5e12276c341313909962dd97f309da27b402785bb2fe613b402682651202109c3f585c5140d15f6026804b0dfe0e9a2acc04d00921a5c345831089db16ec2768559084e) (q (ReplayFast.packedGroup 6 0xc3e2f9830f12d925e6035806904590c3e187806b00d225e411691fb217a25fc4c2c04900963d0c0e2900e92ff23a42da88fe92f30c3c0358069045a25e44ba88e892f30c3c00f801d0092012c4bc88e104463c348618cef0b66408c4df9223033125e6024804b23f616cc85e8f43201e071446e98010d6a130c3638721004201b451883e507fe095c930897511b2234446d88ed0816627c156866f0d524a624bac223217925b62f9806b00d2007c00e8903143e27b42df91fb0b6616d44ea8a47246e0ffc11681991376088c950496994b229442428a5292cf503ca0088b292cb023c06f81c30f3a1e4c3da95130b7e05ea4b0c1632d0a55924aed7f3041a0e9a4abc8391131254e27d8d8b09f125261a09604928f1b1c2e584c30a0925061679a14927b172c2df8ac6926f0054b7849318502010c0a884a526de3b82494c49f00ed24860188d0a890f06f409a40c18f32208c060800d090d2446227849b08c9242e0fb9718920b00c406e8770876f0edc1cf48fb8a4a4e7a2bac5750af205142f948778c6621dc28248f3874a52dc1d048cd8b9e088c92394688e6712d4abc40af85a202ba314c0e32de514be01980311cf514461da83492b52546cbd0983c89c71afc436883731a50ff625e86bf0a090d8e3519836865b0fb4156833704921c1c35488b7116a22bc9ce87df0fe2487c65782d332fa0d9c1b583cb09460a340aa8cac85cf1c1c1f682ad14424ef421b98bc85b70ab41f4987a84cb09948578437211909962219936818f12842314077806a53a203ac151026901ce335873880e34c2490f85a0807b06840d3901a8077005404293672ad100e600a80fb24624d9c38c401b8352068c109400b85d2565400580c6802f00540259394802b4ed4039826500e2005400d803d00ea01dc46680d507fa00e4198803b0c92005c4ae8a3d13ce273c314831d144e24dc32582490ef228d478889b330da02f424799d111f5005e01c8017139609944a3869f05b6233200bc03b0c92099446686291592005c498890505b7657caa14017919a1c14132801712ae252401fc6bf2e75005e38f803b0c9218a456488cd07f2005c36080198e0a5cea00bc2ab00761924314826500e201d419883fd002a035446680170032006c01e97c5144a1b2cc7482490a5e3c4426180bd142661e4479403b8072233401e803b007e272c49893bb24c2289201fc03b00722334039803d007e273c49b93bb24c2289a01fc4e32a8500ee13288cd00e625744ab89490e0a1afcafd89048073099401c894913c61b0403989e70d562334aa1831d257900e601c826512ae1afc466807312ba1c14b9d890480730b6c038826500ea0cb403b84d50a22005406a88cd007200ec18b803f059a0b9c73b403b8d5e0aac038826500ea0cb436584bd00ee135428888cd00e600ec01e8de71ef6435c6f1836306be48ccbf38891116e1b5c39a8a3c85b701cc49882db126d0b9e01d8039007a39fc7538eb706b60b8c17099c4807f01cc51e86ab119a1c1438f86cb00e201dc26a851107fa005413280d5007200f401f8db521e23c4c75380bd09b623cca0388b7115e60bcc6882e7135a109487645078d420b8c173990f316e223a16dc6a100e201dc26a8511119a00ec01e803f0e3e1c1416d87350e66141c26d90f106be3e7a283c03b007200f473f835f1d4d0b6e35086cb097a01c403b84d50a220ff400a826501aa233400c8075116e22bc41b886d0dae1b4c324890b0a0e347423e98b730da0b6c13d8f1692171a8401d803d05c60b7417098b71b9e38bc6a08db507220d6c6fe48eb8e0a63621fec3fd148201cc522826512c22334aa188b710da5ce4324803d007e23ac3158a2a91d70ff4132896100e62914aa188b70fbe5dd449e48cd92fe09944a0831d00e201d419886c100e6261434f871f07fa263401d8015003600fc03b80d512d21454c328f1d22b2378c448967d12da123c2e2914b22aa13fc3ab923305ce44e23dec41f2745135ebc28249243e4b8a039c26500e201d419882650f7a63a426b8073007200f4406d1331d760b4486e47bd926201cc01e8265120a135c01d831d22663e0c86e835f3252242a26bc76309ad01ce1ff84d70ec601cc21585b78eba19f49a8407380e601c41168017002a320467144ed8e0e52ba26bc3fd323e28ac49e84ed09ae09243de898c89db0ff449e991f145609944b0840107fe26343bc89b889af0ff41328961127a0c549d0803d21a20fcc276898c8197032c79d444b8d5214ba1fec92108960ff42db93b509ae24a4485869d0e7b5a54cae880089af248422583fd0d921a8cb48888f30c9112e9da84d712420ff418e840f04ca01c403a833112a61b242db89291216244439e83ff0d3a00ec01e803f224643447ba9125083a0d6c30c88cd0446112a39ec071007600f403b83e5246e145c7bd835f21ad135e49083fd063a254c132807100ea0cc426b83e5246e01c401c803d00ee145c75b82d121ad135e1fe86a312420aac18e826500e201d419889530d921c8401c803d007e1cf48688eaf224a376c40682490c325eac25d84d712ce1ad427d480d92a609940388075066224841fe831d0e7a00ec7ba803d21a2103c891991f0d9216dc4d2897506b625c420e85cf11d51cf64a985b7101a1cf41ff89a4901b25944a9473d87fa248418e840f04ca) (ReplayFast.packedGroup 6 0xfacc2441e98b7616f42e185bf03d21ca4bf98a1d0c221b34a3092c130e658242028aa714ca2a243b18ab10b6a28044a48a78943b16ec0f485bf0b8616f4bf98c8317222ab4c8d957b1352325c45387631931229e2da859987d636c2177c145328507a60f485c10b7e326a0f4cb970b8216fc2dd93870b862acc1778c9f063a0b6450e8db50e4e646c6118407028a27b40f488a70b321f944058891254e11242228261043a0ea410a86d7074601640bf869d0d420d2c64a8d6118b5229ec8d8c2307d22cc2177c0bb0b8216fc9c385c3156636d4393991b1846101c15881e9193e0c7417787e524aa5a544a48be28b33495416c8a1d080e0ac42df85c1114e610c5f198110b7e17043918599246660043508c5a9b6b646c6118ca10b6a0fac6d88c9e9a7b5b7c0448d3c9b6711249d588a6972f16fc2e08c9b0b7e170c2e09387156627b45cb8427028a483c13c86cf29ae12346af80cf31751dbe022876f144936c634f82ebb2be1ce2105c0bb088a0bac1d482610746082c1cf4317862e5f426d7c723325936b607d962108ea1452487c705121d36a615682d69b4f0fac20592b3118249543b98da58e6e3676372925c89bf00c401b84bd0d42137a6cdd23d25924afa493c47d11f5243e01a803307de6322484c03500662424493890f0e0e0cdcc63861e9b2f631c657461f806a00dc383861e9b230fd41f58bbc9b1f1ac49a88711285d35ee08281d302f120d6b34835f0f921e8c513421f83a204143c987a9043e59e237ac70d090a1b142e884c30a3620d42824015802a1bd20bec01502f935e600a936a830b00540c24d77802a58b26b5c0151ad535d600a97709ae70054b824d71802a656a6b7c0152f69359e00a99ae9acb0054a3b4d63802a62026b0c01531610b0600a82c09abf0054c034d5d802a5e6a6adc0152c1d355600a93f0832300540c84d53802a5f726a7c0152f39351e00a93729a8b0054ba24d43802a58326a0c0152c3d34fe00a92309a6f0054aff4d35802a51b2699c01528d534c600a95ae9a5f0054a504d2d802a5362298c0150a61349e00a93289a4b00549f54d23802a4fba68ec01527a9346e00a9378913b005444e4d17802a484a688c015256d343e00a92d69a1b0054969432f802a0cba685c0152585333600a8ccc9a0f0054938402f802a00ba042c0150109341675b915309b64512681cb83062a2c6a680ced1059a43aa67fc70326ed33f6cab99a299f722accd24ce7802a12d49a64ce3a73607740e58fda9903053c0994c7589aa66f260ec5bd2bf92f1e35592449593038c6734a478ba266d2522c71f32a50b1e33682c69483101c60e4a3d8e46651a506c703141928263548a089253011c4944a3987da4f2a1b3c70506cd28d63568e4e945f012ccf74a2d81d666a2515c61526c9210e3628842944f052cac5495d8da2257212dc49b04b5289613f970a9443037cba44193884a064a50ec6bd178d286606e993c94271794cdb4a0d8e3e523233ac7230ce928261f39792940b0cdcc834a018e0a38324fdc723305527d635195de93e712dc28a49ef806e5ada4f3c6a12e79277e00a84b905464de24e9c63b27e903060ef814b0202155c0609654939f5fb41f583f71499272e4e590af2196078c78749cb939647740e58f4c9397073c0e68f38938b427c21c917293731dcc92a83372b4a19b41e249a58e16514a4c6c1450b1217ac97c495d869610ac15c827312ba0c42481c01503224bdc0c094c3069e0cba476c69107c523761d3839f02265e92092c015076a0fecc26812b024a56a4a54814691b31174c9c4197802a065c99548d187fe5cca44ac5250b121502187c04f0096162495c40cb819627b448185cd1395032e4d2830f112a172c4e289b90a4e032c468898d23f5234647688dd00de008c23d8069003a008403684db04b202e446885451d4e092409788d881970c3c4d289b900de008c23d88950a4e013c024898d019527164e788949383072c0ee8fd293730c3c2939413131b26342fa49ad8202052cac24895934a0c3c034801d004601bc47089df0b9e270446288c7273a1dd444a89e9135a26fc23d80b913be008403689b90a4e15140978259123225ac1248caf09b63a9a4dcc8e10092012c8068f41038a180a4d6c30f099a1ad4b979859034a48da44ac9c111821dcc4eb89bf0a4e498c0b89475133a246420b8894934b26e44d289ad11c225ac4e088c10ee6497c48c49c18b9e013ccac932f13c2483c4a549ad939e26b44e9830e935b172c4d289b9061e012402585b923f640347a085f5135a236438294490afe27024d6c06b00d226b24d2c9b90c1e0c3c4d285b913ce23842e589c523f5279e4dc89a50b7201ac0348049009640347a089ad845a67224d2c30f135a26944df49ad861e26b44e9c9a511b926b62e5830f00d601a44d6860f1151261603580691309271645485f493730c3c0358069009e01344dc85cb13a623fca08822d138a17d447291fb217a47ac2fe848523ee23bc387864493c715448f549c1809e012c4e049d39372273e2e589cb861e01ac034822d044642f42fa89c58a5a26324e0c52d0af126e647089e90b9e5ccc1f289e50822088ca3488c9101e11244d9c321123126b62fa8985930a08b485e49a5899a4c4a4cfc6b12ef52636027804b0b1215e24bfd4110e1e50ba4b6c55123ed)))) (q (q (ReplayFast.packedGroup 6 0x51a459f894911825bbcb198afc9c1b08f434c4d5b81ae2d3c0978895166a392492b8e3085d705f452b40d781ae1d8c17543b3961e24ac6b142eb9c9e2c3c17583b315fa0d0ca5582bf87f60afca9243b3969a0fd41d98ae91ab6295c2068223169a67fc7224d5b9ab62cfc5a68e0d1c9e2c3c0c0986115fa0fd4cff8737115e4c2471685eb166a64cc5954e2d9c9e605c5874d5b969a0bac1d98ae91c9e2c3c4958d5b14ae1034706949b15fa0fd4cff8b2b10a2217c54842eb81ae1d5c1754e0d9c9e2c3c7708b3f1c1a2d342dc8e2c9c1b393c587892b1dc2358c59f43b39c9e2c3c1d99891167d0ece7278b0f284a393c58782bb29be05c41a48ee11d4216ec3948b4d07664bd457e8a5733fe088c70688af11724c243ba859d0c0214642bf8e3a9dc316d42d98b4d24462c7a750ce4f262a2c3a737d55329c1393e06b892b05d61d8c2dd8b4d295a0fac7278b3f0bd2295c11184090a4e39ac2dc8b1f24c6062c0c38d6b02e222b419a8d27288a1c1457e4e6bb2ea518a727ce6b166a035c3b18b4d07d6393a735c0d70ec62d341f594ad05d616ec2f285eb167e295c59581730b6a1024261924883cf146c0f34e4590a2202c7224e678b6a149c59f4851a4aa1dcc724873681af2d2c4558ae9063a0cac428841f08562c3c52b80d7169a0faca569133304a61ac20186491c970ed438c40d7883e2c3c455842b01ae2caa5cbc19f0e85035e5748a570562607405e87e51e42495406c80d72d2a009c03d8afd04b20ed4c0a485191562ba4725875d0d1a22ac574840d080e295c97a8b0e82fb398459f817d1cc2214459f417d88161c9c59a8525028a28ac2e0895302fa0f941f38b9715f9254ea348b4a82fb149420587271256230492a895302e205f4a3c495391824954205892b0b12149439385410a7e38ec2bc8127066a4a0c1108d531a1a0f1435a80b50552254c0524e619cbe1a3c26884d31256357c4564e5f83065bba723c5e92acd38fe2e3870b08221d3446092550ee6391c5a68e3f1c9316e42da8b1f167e498cad08171247e2c3a71fce47169a1c2c2e384110e9a23043b98e3f161e518c3348da69c8f10447238e3f161e2d242008afc9c8f10440dd85491c7e2c3c5a48afd06820ed4a5999ad299938fe38585c708221d34464880f118e1f04462886d0446391c5748e4907ca38fc5a68b4b14621a6cc324e59a46e2c7a724c5c708221c2c3a688c70f82232440782231c8e2ba4bc48b4a9c7f0fd471f4e4786925ca420d94df07ca05c422394b903c92d2638585c70e9a230492a892b10a2538459f81710a4e359a428c40b0e16171c3a688c10ee6495496c940f163e391c2da8b4d246e60041f28afd10a25a5419b8a5715d25dac1e282a90ce62d2c38585c70e9a2314436842726862d244a38b2a9c8f503c58f888d0cf219aca318b4d30022bf46d8c33707ce0f12175cb4b015a1d8c5a682eb07d60fd471f8b0e85d72d2c6d88b0f262a2ba40568763169a52b47238b3f0b6a0baa723c19328ce295c58f840d0446391a6d8cb4b015a1d8c5a68db12fe62ba2458c60311621ce26d8c8a71b62392459f4e4fa95a146cae58b2a9c970b645a5832b33ad39262dc9467163d391e35097da9c8b65245a54e418b8616cc981940a9c7f2bf471ec3b528f938ee380853f1c6711740044419a456106452b991b166a38c695f8b2a9c5b568458f4e0dae52537c1f287370b6a063459f44198b9e06ec20c932f15d237545a44e038ec64ff2173c33705cd0f7632594bc831f0d440c783dc9bff09041d483809bfb1a8436d4dfb8d7a0c846f4d69125d9379645794629bab1b3c15d841b04f2537cbe5809b0621374e040947e9ba30a7c15283849b9f1aacae4940e920710744814dcd894211924edc9db32c5372619b88e29b8f63cc2a04d6f88164acc92b94e09aab022c0bc4d2f81ba59925cdc03101ca4a1a55bc1d7100926e61f789b894ff04140e8817a8dcf06346b7424386420c545c3420b8c1e1c020c2c70b0e120614c8d820b312a32c2105c7090e160614c8d841d0486371c1a486dd166e517c45b88af11761f9c915880f0dce537c5cd86c925f60c54983821d0416630a373c1810309090e1fb8b36830b0d24385870911de2adc0c2824307ca34ba121c7091b922b4c0c294df14da1b243858ab711de371c37386dd0e42355452c8a7f0d5a517c15592fb062a524c45b88af110a038c04687df0fce48ac16993a7268e4c1c122824304ce14043e996fc9b931c240c2870b156e23bc1a483ff1a5d06163858709156e23bc0c299cc9b8f1c2c3848dc73236103c9468b9a9b8f1c242078a6d29be5ca43858709156e2f960d1889494ff2f9453f4dc38b8222fc3a6930710ae53425f2d91b17c936fe2b48dbd83ee5e826dcc1fd269d251e45f8839090a251a45fc5c1118e1d342e088c7260e1c2c2e088c728d236e46b0874707aa200c33986c71b7a22fc2d98611193a321462b8727284a1ad42928c1f311e1c0245fcdbd0d8e19cc38586eb0b82231ca348d610e8e0f544018591190a544413c8dbf155e17cc45f91d90836307a6dfc145084e0e9438891da9b7b170446394690d8e1b245c94db9918e22e42e085b5299536de5e48b13297a30f26dac6f1078d358636199b099070ab435e8321314a5f025cbd9270cfe28c2500c4071401287637299a29403) (q (ReplayFast.packedGroup 6 0x3d7691386ff1a913a2e02f87650e3a163c44a87292da9352609781b9013a1512445cd491d161004445908b233610ec8bc87650eae464c6cfc5f9232d222e6a4812f06a60a346cf814f0886222c7b64d9f9d1610046a483131bc210dc22190ad1fb2367c86687650e3a163c7acc5891dab5644acc4e8b9a923a2c845844122e13a2e6a497fc9d03013c09781b903661bfc09780950a8a11446a24d49825e0d4c6a48f8f1a9606ac0cf8ec9206e464c0728103011604843d1878d2de65b0426a917f231603e4a964d4b8682489a6a4c12f06a60a346a48341244e10040d5819f06420c946a58e098202561c3cd4d4b9a963a047ae8fab1f62381c7d687570ec9381e08295389a9710dc7cd4d499a9204bc1a98341070a489c11982930356067c12c8d4b02aa048c21b87a306421e34704839d1c0d382676a9a15208d352e097805f009a352c7ac89491c9e35d423b8547096a3e9a703ce8b342a3efa445c88b2e3535266a4813106820e8a6a4c12f1c0e3d646a58d490682495c1cf4e07862643ec1a9924b1c0e0554091888b91161e92703ce071c1245e47fc925783ea2524727524b86a610dc1908433064a45c40d5819f1d9240dcb3281030f161e840904cad9a1a34c2003c1532d6632b43d180071032118a452c8a529de5c6a924c0372865491e39387290ec9440e2e19984a1ff1ca439585f0a1f743fc87d828f0502440a87dd0ff21f60a1488f50ff85060a4414690fea0c30a141489060a0d341a4141908aa48b048c7d9d54512213bc6a4a802e99df33ac67781bd03863bc2675cfb319de33aa7d9cef51f66077c8115231a4ce08b40b6871aa45f5bbc9254ea9b2e202a23c0c1550f0134067c48f93087a3dea060c50301812e5e3b18727172e34040b5935128221d0c33e867f0d061a140d5875d1d5228b411680a5325201ec034838b04be1c041c8823f065d478e8f18edf09b647f2754c75b03fa1d72680c763172e4d4433e86830eb61d74b7793dd03fa17ba5cbc763172d20364068ea91a014896aaf9158a443201490852138b6652928efc72505621b04bd49864a2771174b9e513788da00ba376c6ad05561c7c26186cb0dda220c42a88b727121b8ca4f46ed8dda1b8494551358d7e1a7c2da95cb271210cc97750ef8d7e130c2da85052662636286cc89330094286238862aa003037c7964fd78a36509cc994fbd87e20ab4356984707893cee0b99309243e520c9174f178d4221b441684dd32261b4a789c6112b853c460b580f9126d1fee15687fa9dd310dc9f34ee18b665c3a752c723097e1b5c44892d9320248ca6bcc0491af1030606e80c09d4308d412b4e678dfe14fa050c09b01420c32007c15506b6003a730ce61093e128c89b913522721144b5c913b0bf244f2730c14d0086038c018957d0ef63ddc29e913b2d8a44d272cc6232e865aba727d5912c013926a6f8349057610a436883a706120c4407697609c8b1c7cc564e3f88124cf40b99352934b0cdc1f38705134936ce20383e71b6538ee36790009c5b4d8c223814d02b61572677c1bf19dd369e0aa81591ea1356e8768ed3059a44e25a7cb4f1a1f17042e38b32969f2d1c2de8b3c969b1cfc34196ee969703b40424b3f8b1e5b5259ac6232bb52cae35e98e6963f012c02683a4961f495ca344ae9809a0a640424a57a43a51a24a9c23704b9135e19b83ed09ad24ae36086bf0d762e42437c4ed10de32ba46cc8d90b9e17242e18ca691b3236456385bd157923662e385c1156921967a28a191dbd214601b803500623a92398c65d325510662e785cb0b8e2a9a1d9d38727050afe2e585c10b9e2aa20becfbd038a3bea092c66b0dc61cc42cd40d788320ecc5a682bf167e05f45878125080a035c5a7892b031a5684b648d0f163e16ec1f286ab165657a439c441987662d340be8419161d0ece15f83b3167d0afe0be8b0f024a101406b8b4f1dc222fc42b882f057e2d341ff8a31246e1a6c58f98ef097e503c28c8b3511b2137215fc0d7169e049420288bf10ae17040be8b0f1dc221940b8885115fa0d0c15f887a90a305f45878ee1024a101406b8b4f1b86230438283f510a10ece1d9817d92a6295c06b8b4f02fa254c52b8b4d1cc22cfc1f580d7169e0494202842715d21b24158874b115e2d2c36e85b50e6d2d2e06b8b4f024a101415883eb0d921d2c457894f1b4e356c57e495381ae2d3c71f8b35044604942028b4b1692232440788c124aa2314436895315fa0cdc1f383c5088e19b41d498fd0b123676324871c92a7035c5a78e3f166a14944a98b4d0e4e0d042c48e3a92a7035c5a78125080a2d2c5a488c10ee6495472489529693173ca3442ebaa3649e49d9412585d62d3406b8b4f024a2c3c4a983eb081616e42da8b1f167e519cadc9262824b0bac5a68125083316e473385b5163e51d459f412585d62d3406b8b4f1256049457e83f533fe1cdc20c88ae92a7035c5a783eb0816254c46092550ee63674428495381ae2d3c4a985cb16550bae71683ff161e035c5a783e516922cfcbc882ea9693035c5a78e2d07fe2c3c205840115fa2d2459a83e50e4e24ac6b5852d021a295c59582230b9e272497f88091182111c92a83a929c205c4b978a2b250a38c626884d3005d38b672c872701ae2d3c518867f0d061a149278b4b161e05f42058a57119a38fc2e785b3166a) (ReplayFast.packedGroup 6 0x222c2a286f70dfe14a4295852727ea0e1412988ab0db623642f891991f5e47cc8f2815524891b6e0dd8b3f005e1b6c0424b3f809601a41998f8330323fc2445c12f0c464eca36dc0b320511b6609794850dfe0e142a386230966374433392790e36188420088950eca1b34a2586468c4304bc1c492270dfe0d142a28623333d12468b185fd22bd0dd636d86690db10c16890907f08724502000c3b5000108d6190831d15cd033607a888a813f12cc22882210cba1242000c375325200040978e330972368c37b86ff0df614a429585250a4e14dc1c292271ba2163c06681ab013e380404280f923c613d4121409f862608d4918806901f203ac31086d1060a0c2c04f95548c4323642f89200846b0c4c115973f1aea2ba40248307064207f449f8d0f127624942da9206819b38cc2c78da30dfe00040978dd1070a149425c8375325219240668e01010a3e2c32e8253312e0cbc05981b102fe5a8c1d140cd9c66163c6d186ff244e00040978dd1070a14dc29385250a561bec37b84b928fa0c4c0668b3f0c4206c411a8ae9074532b62da88b08c4306940cc809b004e0074b5880fd333e32b428640cd9b461bfc09783851c66000418980cd0362188411ac069016603a411a46218b1e374425c8ae9010a012c1d140cd86ea38cc6d186ff000204bc1c284b9062605fc3108069019a08d6197823504a608cc18586cf2ad5188628a86209b4738cc0008375025e352c6d18545035640dc918807b01f20d0427cc3851f623964340869309f140de7198001025e368c2a2816d04560d0425c8ae9070a37447d8862324da1a2427e4ae386420c74571424384860c74570502982fe06c26d1c12f000238cc1ba8da306823ec625c8dd12f06082c3334fad80d235127d1cf8d04953e6e1898f9a9f431b3cc134f9fa0a243040de90109f374fb47c8c441087a4232719c3750e3518868c6844321810dd6000871100021c3c6a58401000219240978f9106ea18847c586230a8d18866a58f9106ea3e6c3948001025e3e7c719409f8c42094c04f802e860b1b44394804d046649e40178621057a0c14214830c9f3f1b44292829f0a8e12cc3119279289613f204fc2bd013e0c2a7cdd9f31a953e46097834107093e361a386ff016a349a7c5d3f7258a3d7204cc6b7013138cea4b8e330e013e1638994849edf07147dd4ed58e523b521c3c29d070d3dae86091f90bfa47f27b3c207329902c616680b09ebb0c8406b4f05859a035a738c0e101ca39c2765c101026d00061da80009d8f0b8c4024ec5a896123c75ec4570a893a7ec2e80d49d0312943cd4e0186420c744834d9581f205ac0978d95096a145c04e93850a8a1bfc1c39525053a0084b7c4d95825e52142a386ff095e0e1c14e888bad625c4a1d8c3b1002d02a6220916c80030004097835300be36548c38e011f121c744458d4b0356067c761903501ca040c04581210f461e3405496c1059a45f47b590e0911704bc44580011b2a3e24019918d230e0a3c1a9908727f2054c09187a31a76460c74084010eca3a3621d85f922ea1d5c8c44e819d02489a69dc0471a7536567b3800111160a3c09783531eba36548468f91232a039c0a981230f461e342fe918f096a0c847468ecb296202a426a80890a2e03bc7944e8d813a03d40d291810a2e40e425184d5000d36567ae8401025e0004445828f0e3a1d9425a95750362365474f8ebd06823a3275ec32106a6054c21d81230f461e3475e94b109aa143275ecec51d7a17e43ab8ec69d3f3e2c7b0843b1f0a1d5c2fc8f8c9d1b017c3b2872900b219341008e7ba10a3e3c7e44d9581ce039474840019b2a39ec0aa835302461e8c3e4878d0f3a1e4c0978f050e3a05b4190831d064a10dc21e8f6f1f3610040cf800120a2599476f400180be0d4c9238765112a3a340589a150152413400084db20523dac8254e8d9da63b6474687572d923a7c76d4f9b836e467c76781ef015208b404494f49edf06ac0ce80f1233e40f411681f9037659e47964f059b2a03e4b728d951cff03e409798d70a8d365673d815506a6048c3d187c90f1a110c097805f1cfe42ec6ca871d1e0a06e474d80e5064202a4058800109b6416c8588f6b8a6e628a782d0bb218204bc7a88401034a1d9480f889506420c7421b90a50eae42f4b648e9f8b262b9c599985d0b92295273fce7b0886222c0978f5d08023dac0d8832506a6055409187a30e3a1e347b786ff0a5614dc7828e9f218e42d426d8e7e9e0b0d4c0aa81230f461c743c6828f04020c847cd80a90162000c04484d517365a6c25180ef1e093e6e7428e971f1f128c3cd4f6f82aa0d4c09187a30f1a15147c78e9f064202a4058808909aa3c3c077952c9ed704bc04e80f52dca151a7a8c43d212939fe19080b09cf70c9473d812f00be222c7a884010356067c7b58fa31f5239fc7ad876501161c742c688952b8a14a429b8f9f0946136cb60878b1022118c227848f1f413dae73d8f6781f25b9438e4f519cf604bc6e3843d1f25371e91386ff025e371c17b4e7b864a04bc221888b1ede3da47ae84010e3a16347b5828f1f361bfc29585371ece128caba8e7b0362136c1008f510086053c7d5c32125a1080644a87650e3a163c74582032b32617410092c1312e0baa7d3c06d04b13e6e09784431ede3da47ae84011f1f1d947b6c05f2b89))) (q (ReplayFast.packedGroup 6 0x45641a3c7131d15048e2008001025e45641a987130eca3db429b8d051e3a5c3c3c587a102463dea028c46100a20d041c3425585360a841c4412182460484c0c8eea82431e8c01880dd0241048eb8d812302aa3f82028c05109f20eec38e41219fd2052c7304051800201446a4915880a3001c0cf84010166000409787650e2622540288f7b00be0d4c816810302421e8c3c68eb704aa341429b95c484ab5c3c78e405180fe01ec003822d037609f40368083016613e4097835306560a6c14a8da305b2617436881f72cc23b1415e8d45089a01447ad8f57020a045c7c4405180a2095408181210f3a1e4c3d496790db50956c0c8fbf1f6e3ed47dc815512510146019805b00a2048c3ce87a904aa040c36d808f01ba1d9c75382311d55095612a98191d05095606e8ef88167001c0d584f9016636546e340b3800e02cccb984f90002456407881ab025e0954a4285470e3a1bfc0b5834708ee11ccac19524868f0214b58802101724e14a92425581e205b4389858d2d3e0e24b58802101724e1412c40b3800e03c40ce81ab000204bc1a9808300da0e1c37f8f8d0a8a158c30b825507120a5c1508f8520a23e0c08181210f461f244454007816611840034201a0ea038c75b400789f202cc09780070372100410081b101360d1c72c800122b204bc02f83411f590d1e036812f00be0cac14d8da30df21bfc1a38d271a8a151485084530d6e0bf2100c0071cb208040598f55025e06e40d88001076e3f92100c0b308c208021d8cb3f1dfe03747474201825e001c00083b110c9046608c8200876304bc00381b90802396400083530eca1c4c7aa8f7b20ea3ddc3ab8f1e84a3382478442019d360374784411981c6037c73b4007816601ec0368083025e001c0498e7302320804b898545065e0ec412883848403046409780b3000e39cc6d1800122b20edc1004119825e02cc0038e730496024c10081a500da04641288385052e08fc15c965682330cbc2a28119226d3eb6097806d0e26491c1c2870104a20cba003c0b3010608047aa80072aea00048ac83b7880201fc097805f0eca2254ae28ed50dfe4ecc14983b6800f00040598201034a3d547d691590776001a7d6c0b3010655d40008f550166080420087651f6240da7aac0b31a9304bc1a08da29a4b409c78781d11fb5080603d806d025e0e1c7c68d24816739640978001016606c41008d491eaa5ee48ac4f55ad3a5d647d64d49809204bc0dc840100021c4c3b2858f0b1a35e404280ed20ea04bc00084f9036222542c696cf0b1e35e4024808501da35243ab90289cc3455c69d914a9a933d546a48e61223121968ac8fa921820cac16c835306f2054c091879d0f262192100c20109f2392a7f2c7911f5b41fc4cad1630c7317e48b24201825e02cc0dc84010362396427c805f00020d4c38987650e52016410086391f5a26547bd8f1f20e926561a98757132a3ddc83a4fad825e13e405981b10372100472c871300be1d94394805904020cac7d897f29c13270485246dbacde3bb231cc12f09f202cc0d881b908023964389889500be1d9439480590402163400083532d3a1b6c70487570a2a036c78f8eff1d1e41ec7e380890c72140c76290729e3f3f947d681c503923c7a7f2c15302461e743d4966f1f5b3fac2fc8fec9c13145406d8f771f8e49ec704906a9eef088c0a981230f3a1ea4b378d489cc30a4421c8e611d613d5688f8439227d35267f084391fc91b6e3b28f7d1ebe3dcc36d87570bf23dfa36dc4391eed08061a0820086f33d140e29010868b05640a68f54816713e41a280011cb202cc439915901d25b921a2c00109f239640598873025e0d4c1a2816f0db60de48ac80f51ae641fc7c191671e4243748a7815301be24a236dce59068a05bc00084f9016621cc8ac8d4901ea12d437f86db01090d1600084f91cb202cc4398345034a4564003ce5909f20004097809d01ea12d42a285170dfe13549c2838524f241fc7c19167229240c479090fb0946037c00340b390e63eb420087650b1a55d40599037a0ea40a68a985f922a902ce097805f112a02cc7d8c7572b5102ce394858d0b1e04bc02595911daa571404285290166546c9d98233005d3eb638983449f471ca40a38ed525090d1609781b3012a0d127c5c0df1e8939ce0248fa2868b04bc1c492270dfe0d142a28259270a11c47d68d249cb313e4c1d4e33a2a217f48a9488b911643726d1c29b05420e121c3c12f070e489a687c5fd22c5033625780cc9253048c49487a2967f038c06f8e72932b3dccbdd8f768db704bc01080692a4a1b669c28d2489f30ed427c462189aa5c3a27cc3410c4213e40cf81ab0db2163c387812f00be00041a98dd132e637d48908f8322c63aec818864d02aa022c8a4812309b65a3c3d1914f0f1a67546b944f9825e13e41a08dd089f31b6c36c870f097204bc00083530cce18bc27c85450dfe0e14ccf9279045e2654195912120fe3e0c880815902460a0caa449958db212e436d812f09f2151437f852b132a199a27cc6d9025e017c000853706821c3c38083851bea5df4b4e84f88db71b64387812f112a000432e86db0656185c25c83531bea44847c1815502461e8c40c8b3f0a8a452437f891127ea453a59fcdf50a6e5e02445d68122011b6e332865d0c2e1b642c7870f097204bc44a800106a6) (q (ReplayFast.packedGroup 6 0x1c4c3b1811706ba14e429e8127035a11a422187c295fb254c12e86150e011f0e387858d0e261d8c08b835d0a7214f409381ad08d200043e18729087e25de6ee91290e0258a49c2895290a309f4b0d90fa8f870004315811910a2222c0ac86d9044e1f0c26a9629087e44a2445c2890522436a428c43f21a11f0e30c82f5008625dc1ab8fe28db310fc89244698e52000493d8469210e41ac84590851b02420407a87010a2e4e144a990550c32158e16580d688d31ca400085631ea203d428b84d5270a02d423493d312a6342c380446988d210f484e44698db20c94234843d20ad11a62518037087a18647e584690086053ca1846d9887a42422b1c729000241f46be907120da1c0483a92650a2e4e144a990530c320d5c57e83f717ed0d7608b87130b1a1c3c2b186d906ba1f0caba8f888f87110caba8f7a8db7089c17a435d86ba1b6c07395750f851fde220916a8f8745f47fa918b09460a3c3cd46dbaaea44621aec4432aea0d747f481a51b4659b236cc563022e1c4c2c6870f0db255d47b446d98db249ec19295750f851b66aba90748ac7045c3b187130e52117404e80090c9a158c88c90871d1a461a2b1c09d0002158c1ae8403079e10e422191388ac741d47e98f692e361e743d48f51034a407c201888b079e42921aec43f088644a208cd7fd087e44c208bc7630b1e1c4c2c6870f0002045c131811906ba1b6429e86db0ac63fd48b6918b22fa438476191870086053416884a30516038ccfb46db834655b47fa918b22fa43847619187206a010c0a684a30516038c26d89208db30d74387858d0b1e1d8c13187130db255b47fa8f89231645f48708bab1d851b66394845d09e300240dc8e6103610d762c6858f0e2603cc278423f81e639cc2a281b30dfe0254439806d047d098e394977d0536114c73b8539037239640d84119822e1d8c2c787130b1a162438781190a7a098c1ae856381f613c6739832b09d310a41d2435d90a218ac0ac835d1fbe43cc75390f121ea010c07184a305220f66b62877a86bb13d4000835d052a590c22983d909d210fc8da43d9809a068cc37832b08061adc98a8d110bdd0d760ac83d909d246d476e82d106b913a61448159087e3ffc02191b31d9e46ac07184e887b313d400081a307b113a626d82f487b30cac20186b722d2108c37e931707b210e48e7815922123b4c8e3823101c65a2a131c70f023214f431581170ec6163c389858d035a3bfc131843f21cd098e0798e7304c50d7614491b5221e0d5c3fb426381e61ca419586d1087e3ffc70d91b501321354021828902b2098c17a843f23550bd601a8619094658d2131c0df04c60bec1d241198ec6162408c82f50a8a149c0d881b900020cac20181810bde4c5217ac05f0e5204640d881b90ec6000473041198ec6163c2c6800101e639cc08c81b3012a21cc03682f50a8a1bfc11fc32f047e0ae419542f58e1e03cc000876302321b642c6858f00be39cc389856309d213c419586d105e5046617a8e08822f1c4c2c6870f0e52000436d85391cee3a3c73f86db022e163c2c681191fa603ec739835c823314f400087290e1e14e473b88510b1e1634021814f02320d72482c9050f2654fa1aec0010e521c3c29c853d1cee18ac3b1858d06ba55b482d4119809a0a542298ce702323c2485d90b108aa3a6c3bf80890f165b021aed7f72ada42fc85d90b108aa3a6c27a90670c32136c2348bd518da31c440d835d0d761f2cb9d975c8db7000408b87630b1e16340dc81b10db60a6c2298e588db7163478f870f1cfe1b6a78fc7131d1f55b484346db80be1d8c2c787130b1a1c3c36d85450dfe0e8c02682951ce6339c06d8f690f8711543cd8fd28db71ca473041178b1e1c4c2c6870f01e65df436d8e731d1e14f40d081ad1dfe3f4c85f905b21621864843901f020a419c1189095022e053c1ab80932afe1f0c1274eff81e61452179c7290d320bcc1d24117a03e4254784810506ae074408b4e8f8b1a163c0798e730e1e1c4c36d85891d1e151437f83a29d1f512c04e90b71fa63da484390bf20b6127cb8d879b06b641943d24e838d764a2273fc2890522417273bd5270536629c12b4e73809a0a5404242f580be1ca40d2832b0496100c36882f522d253746724e618c9a0f4c2014e598536095c19584032d560ae436883d106211b6e13e83b70db53826195887308061b4414a82bb08460c426e3c0eb02c268226d1d075205a06f47f44d959e4240c40e88ff09a9750dc3c54d49a0fe3c840e28ff099c7338c79c90af038a4022693c4b3044213f25a5c0dd1e892cfe019965a9117074cb37486585d2201237cc15502a6052c7e446dba0c241a227cc43f1d5d0e1e7bd9157228a44641c38fe888ef3b7cd088f4488e710fc7ba445380922d2a08cc0db0232012404243bbad6202e21dbc04d01090e268ab84a322890e1e1488f8e84c710fc79641238462098a003d07f226610fc89040019cb2001c0b6800101d608b40fc81f32b5104860ea8c7e8003001c0008e7f016703e4b72400181660004a4286ff076a489a028c0dd1e390006000800700a265cc8ac87131a9602ce00380b300a265cc72c800102da048c0dd822b1d6e0e1c090858d009602121c3c00122b104866b984f9000204bc1a987130b1a021402690fb02423dea091c40109f200040978eb70246) (ReplayFast.packedGroup 6 0x11c4348845d0012012c394817f1abe193216ec0a9000214dc3948afc858b0b1416e880486b30d6427c8f9306b6439a348c1b10496085a064c0c91ed10d6627c835906ae3dc22d4c69f0d4663ea11fc69f2be22b22064d08706b6416a05fc45d001205943948f588153000c0b2804b0e5215fc000870f0b1216343b186910c5602fc96087610cfa1a2c35c86870da212547d1890317fa5fc4054853901a2116c2d4839b1abe05fc10b8093019206d404283e5054e0c4c36b889124aa1dcc11f8ac917d22cfa11fc23f17564f3c5e288a717d902a62c687610cfa1a2c5fe8165009602a25fec4fb09e602dc28a40a9920616342c492c1092a02a45b34be9ad2a24a25d5cbe117fa2fc437a8be896cf00046744b3f972a2e7c5da86f5174d08fe5b393cf16d902a628680e9042e069411f80a8817f1a442c4800302ca3b5405f95988d231d8c2c4870f0006059402587290002117429e853700120d1c3808ed529861a446744ac98e0a668a494c9a9185a308437a8c368d234b04941809d01d2085c0d280951abe11b404b80a9815257d227cd0e11f120d7c8b640a9815227048708f892306462c8b6815306be24a21ecc38d0e021a441ec4201840213e24e0c439087e467a445c1c7038a3cca439d0870512416a428c4612d391fde2f585e5033102c626d80b08f8714e4b6546f9a14a421c21890948db744a421f911885eb136c17a46d9880606d230cc04500863f12100c0e7040113e610080e51d3500ae014802a89e30f5c3804473afee0e5c9354469aa0e35a406b44558002100a1ecc30d25c10e26295852731550e1e2d985b915890d76342998881d303a40498e9f2a690d163669872851707347734287863a664208cce730749045e77689c12009025e439832b2fd20a543688097062102a606f9001087e3c9203bd4ff2a3d0036a7f93f68007000438785890b1a1c4c3b1811701520d740018077050e0464006844305160d142519193087645e43ab8d9e868b4e1426a8729070e0e247fc8ff71aae02c417a8fdd02a60d1429c89530e010e26021814d1f550e1e01b8e8900860534a1989ef089a123c760428ba70a13548bf8ebf1fe60e1c0a6804325a224843cd82cf20663e1c0d1916a801b4e1426a80770e5200348428d811d22422c73d8f610a721c04058895320a902c625186191a9602c2006d38509aa01dc394828b001a128c7ec8e9d218a0c8421b97fd00aa100c86483d11c0e4092006c00d1aa23a147ea82f51b4e14e4380838910221e2c05889531f850e26231844d089e123c7e842f5ae9e1fdc17a400d806e010c0a789ef28665d3c226800d0f1602ac2478e98851713547e790b305160e1e32a8f5c8517053c0218fab1d2d0466000870f0e26045c1ae8003050e1634054807705160462143c28f050e0a3442890e285171c4c38783870516128c1ec969b01de110c7648ff907123c9a1ecc44323150a2e14584431fe50a2e145969b01de110c75f8f2307130714190831d10090e1e1c383890a1a110c7fa43898a1a0534021838905ea110c8c3438988863b0a1c3c50d0517110c8be411986ba1c3c08c850d08a90466387871301520d74001858d00ee045c08c828b070e14347e94387a4f60e1c0a7850d210d0e1e02182f50a1a42ea17ac0370efe1e2c26d96c1001a50ca145c50d1d35046628690b080ef036c07380e50a2a3a6a001c35d0152045c389858d0b121c3c00080770a720e241c3828b09ea4e1426a87630e52000423482f500061f0ccd9870112a611cc2518fef07b2068c08c43d99d7206d481783d9080511ce7598fe7228e435432a80d705a244940d1840320560f661de808b020a06f4314953702f1000e39482f502b20f6401b974f13de1e2c00184732865000e021800301563a1a239c44d001a02ac2478eb487b300247598fe70e02010c1ec92d1034644944a982d121a90bd68388fc720fa35f4021814f05ea1c044a9905287130d7405481170e261634387800109e20e24145cead20d6445c7f0911f223600c4021814d09465b14145877a8713163408b80a909e201dc1ae87130e1e0004234850d1a0a41d40ac83890db611cc0d186d9006e5d3ca19878b001a02ac27c46db80863fa2239c1591a0a0f6401b974f28661e2c00680ab1d6d0f667598921205501de1ae80a9022e1c4c2c685890e1e000403b84d5070e0f647b98fe1223e1be4145c28b08e50f6623486db02b2222c7c08f531efa39f47bc80430062128c1ec488b80661be47438fef1fce2b24251974f0ef61fde3c595808df31e6c76287c2870f13d406d851480ef0d7405481170e261634387800109e20e1c7b991171fc2447c37c971b0946010c3d1879b00ee11ce42890ce870f163408b80a909e20d743b187130e1e000423481b1070e5a6c07787f70db611cc0ac888b1fde3f9c7758fe3094601041ac8b3e91171e6c21f8119094644923fbc40307a60f441d047c38f86451c24d914c8f87128c24f91428db73d7c8388fc71f1e41f21e7c3cf080513c606d8517040111a6428888a86bb02a43b187290002117429e84f08153045c3b187130b1a1c3c394800106ba14e429e8127035a11a43e186db015258a49c287f71b0a0c84220870101ae45c44a9861921bd1b6e0008fe1222e447c6ec8043029a1c0488c962909aa4e144a990cf05161b6a3e1c70f0b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c2f74d7d93a216cc50d4d698b662d126abcb890b6a2e1204bc58f0b1a0f3c001973f012e07f40da8d5701e703cc94e806d0075355e286800306bb43048db844122b1025e001850d23fa000c3ae8687079e1434b9f85e90e52355c0da81b32cae084cb63809704860d726abc58f0b1a08ac6ab803b00da0cc26abc50d1aa346dc8e8843322b1352e7a2905103a2404217dc2fb26b9001e7cd80069a4b082c3158371053a5142688cd11204e3f6c0e990ae9a4722ac4794d119a2241240e38fc09a230704a1d4d01884a100a674c1bf1e710f3e00195710a1a0f3c29e8ce92f42000c0d481ad1f3e456419091e3149d33a6001850d0bd247f4001850d2e7e3396121915898db34946368efd038a3f0263fd159063a5f942dc8a6298e30a7ca284c6d837e06f47794387870e2a8c2da8a9c848708d42d9824297fb03b401d4b699fa63c240e8901e879f000c5b485ef169a0004917805f0d1622b41e7875c97d340447d48ea91dbd13f638096cb072e357c38c806d09f92eae0e98f3296d310ac00180010eba19f49a894c508052d96330808496c716d46e74b3f9faa077478549c1a14a3f4c0e9901e93234fdc2da823492ef0634c414929899e0292481c67f0d1e13ca453c43720d921c633f868f09f5026668691370131098e02f8262831f585c0c78ef08c4b189431394510c991be60b696e080575e5c01544538546114a37ac22513dd1b6e34886f880a30cbc02845ad89561252131c64d09e9046608c8437088642aa08cd13d087241ea088c2ad2ca503a6303860919a102a635e887080071c4c2c4800280ef0c1c186804d0d2e0ae415e809880a3666c017400d8742357c2368ce48007000c0b6870f001a014429c819b0d9a02a4116806901d21d846b385ee80a31c3c006986d0b1a3b12006c00301522e5c387811104c601dc0b6822d01f203c4075806900f64d3c3948001023214e40cd8e390e025144a728d670bde5fcc058800d00a104660b6822d01e201ec2a281b719ca14ac29385ef068a0e8cbf98199004e09ea03bc0a9000605b4394845d001208b40008263022203c429e81b700b21ca429b845d00121c045cb94c3069605b4116807b28a214dc29e80eb01f201a410e857f00ee10143ab84291aba0d64453811880ef0d6403b823b9ffe3cb48cf81dd047511ce5ec85b517a50d1620f94ea82231c3c088421b86420c7456e4111800605b4054822d04c600042c4807b00fa067c5cb8111080661b4a6f841f11e5046608c8bab0d3e5f6c5b48b6516c21bd45b1411982325f6c05f869f1251046659f8ac911721dd45cc86048153000c38780a9287e672cbfb82711ae904460d48ec48153000c05485eb0e1e17a43ab81f104c616345cb81110232086a11dcf932cda3ffa10dc22b0a2a06ec2bf8001074a2c7c97996ab1aea5b0c10d853d034e02c4a7f93f7125240b41df9138843734041ac966d175653fc7ff41198006098c054875702da16341158118822300042018b1f120503a629c847281530d14001858d0456145427c985d172e162438781bb04c6000424a85ad0152069c0ce80e92d92086c21286db205a3c740478f7b22a640b48a58fe9223245540aa8c7e81531254115851530ba06ec08881f9084a07bc00096c9036e14f436d80a882231d8434697c9045614543b0868730ba1ca42bf8001250a0e941d08b1f04765aac37f8d5d022206dc29e80b129fe4fdc5d590d706ae4462088c001033604422d6c003172e00040cf9817080513e6c2e832a80a33fa48a99129205a455475b90d700a20b4470340b19d9e46d487391ab236644a407280b088c3410c8e681d91e650d1e52683ef14b9098e13180030e1e16245cb97a11d15098e387800303ee07d496081f303d6012c39485890b1a2e5c3b08d7530ba1a343458687092a240c13185390a7a069c068845b014a357a131c4610d0e1a2c33e857f0b5a0cac22a81b704c602d45fe864d08da357a131c1b700020444149839f0dfe0004131831d167e0c8411a8ae11732480a131c977227210c488c411186b22eaca7f916d233e10dc89440bf863a36ca054d14522a6452c78e915501523ada001c713000502a6281974a813300bc197845a8007000c00080a90eae0264b5580bf2d1a04441cf40bf8002000c054856901320594387879109f21d5cb5580bf04ae16343b1826308c20d1c3128685258e100c36cc6912be90d1e000825c81331c3c04c42a7b0d21b5a04cc001000602a43c887530ad213e43ab816500961ca43158347024e2644bd0858d0ec6240c04c86d901a20e6c15346d9945e3612153c5e90eae0a9c04289c1016e1b624e0c3070a1a03f40d6835d0db708d49fb94ff0b6a46ca1aec6db20e902662b497a102ca26443c8804b0e5202640b2804b073639cc06880f31a4502669bd86fd0132021407986d88133118404c835d33b9026603d80990db11a464e09175086a45b21a3c00301521d8c1a3804b12061e4434848a7a9fe2eaa348c00105b913e60b2804b08ba14f400481b31f461d8c4818402817f08dc1cf40a98006059405480bf024e1624acc40bf8b12000c05480bf02ca5664295854485bb100c0d940a980061c3c16e85892f420004054870f05ba14f4b55934109f10b76054800105ba5aac3b0867d09f318944a9839e85bb000c16e87631d150b7600182dd08f2) (ReplayFast.packedGroup 6 0x10444664cfd8d7a33f246ec6ff11b933be0b88cee99cb1c8cc2843178d460c5a63fc6a11bf500f60d6803c890f05342434c478d3e60125f4c70d2f792da613f950c96cf07fccb64b0f82963b2a126c27f049911be265846e832717a40c94a7f8d4260d2498c035126100e625a803890ef1b1443b492181c624824d3d1412062076c8b249919dc60b3487c4693882e1a4a4b4c1c9039a3bba479d9792185219643291408f870afc881426d84da0e8a084c40d02111a4e58783c68d031a0434984fa8f0317ac3ad43058412099613283048d6f023c53f4661a7ae100a1ebc3d723f5169e207840b16dd046608c911d22ee10ec84444f1a56a4aec36a445b9d86136c8be43d79db6136c8f043d3863a0c8457243b19c625bba1bbd5a30dad0dbe34e86a301ad03ce07991e886bb07340e48ef285e7269c90042c39fb6432c0ef8f0e847b1e6c3c08ffa847332642618cc2832f1a7c95e99a281fb35441d840f38a063d02051c5031e39025e9db950480b3016400180ac80b3025c02c81a1014502c625a84f48147028c02c853d012e000c5b4875d04121ca443885390e020f5c0d184f503365d642c6845b0f2255b4058871506dd02c602c80a30a7a000c5b4875d0e5221c43e187188147025c02c81a1012e028c103800301e5028e3948003012e016422d835d0d6e0ddc3ac820901621c542c6853902d21e4428685ef07a6169c30899cb0cc249ac0518699010a065c0cd8239047a03f417982c288b7068c3a143d380b214f404b8377041217bc2d385390b5a116c058835d0b1a199c03687590e521adc6b58d411c1a1c020cbc19709e10d760588059012e000c0d187150b1a066c1e9957906b918b6cce909e87a7016404b819b06ee1ca429c820b07ae02c400194110346082438a83d286ef02c438a858d00b214e429e809700061ca490b875d0cfa1a1c38081a306ee4e5c286922486ef1994316837728a102c6058805900061c64394850d1cba1f0a36cc37d2c0d02c6001809700b21c640d187430e5214f429c8d250eba1a1c36887012d6a0dcc4bb832b0a1a02c4a7f93f722b11896455827a81e722aca10405981e612d4aba805889fb037c0718e7887a71e441b743cf8b7216cc5d3438989b63aea11dc2631fe10166079805904764d5c0dc423b847603cc001809707a2000420193d70a19098eb368f82847701640798003012e12d439498b50eba169434387010a1a14545b4834b00d211b46a0405981e6000c04b84b50e5208242868515242e1d7403497650d0e016411d834b02fe026211dc6870c9a2da2079c729012e08ec13183d3079e06943ac819d012a1c5425c87910006017c3a1805901e606641c485a70a8a54d476284fd2fd20dba27ed31308da13f2079c23b012e000c13181a50b1e1c5425c92e501e648921e9c09704761c54131820903e2000cb9f858f097203cc0d286d886df4fb44e78f911a91098e04b823b079e098c3c8875906de12e4001805f11e622b476283970c8e0f4c6f7956b272e22ac14f942d33a6080431243d3879e025c13183d3000206e40019411080523ce1b785ee87a70f440dc4263879e0dbc39483d31b3e098c989809704761d6425c86f92ad60e5c762864687a708ec1e986610cba025c1e7805f0eb223cc2d288ad0a8a0e5c69348f3812e08ec1e9865d079e017c5cb875906de1ca420f86b7188d0f4e11d809706de17bc394805f00b222b437c80692ad6062c1a58050879f08ec38a8003012e1e4490b99991a450dbe11d80970006082490b973f0e2a1e441b78097047608242c7820703e21c5425c879101fa2ba41d2436f854623ca11dc0030e32025c1b7896904761ca402f83cf034a107c1c496ca879f025c02f80030b1e0f3c9df836f012a25a4c5a875d1a0222b4368846d01e6357c7009158879f000c04b896906de069411d872900be0f4c20f8389079d0f4e04b800312d20dbc0d287430b1e4efc11d87910eba1b44a9a80f323fa338c63f437986f243021b7c0030e320dbc4b480970e52017c2f785a52d950dbe11d81b900061c6404b8969316a1d7434388ad0cfa4d441e9836f080525a64b480032e7e17a49eb832b23fa26448ac496992d2000cb9f85e9277e163c0798ce523f925a6001809704121d7433e823b26a206045b346259e8a3b7c0448be8847708ec04b800303e2397439483cf0b4a17ba11dc003242e025c0f898b50b5a5b8c3ae86d10b4a2e5c3c887290e32548c4bb819f0002189457e89691e8a08eca7f93f7227207747f446258d0e19f4b3f86249b3f13342f74d819506292c1f88a7489e736048b34097812e498c27985ee9a1367f46844d5181ce39c2680d7df0eb913ce04b80030b1a00042798d010a2a354429e97df30fd35462c68097000600042798d010a2a5cfc2c781b3036e07f40798d509b034404318914e9a0302dc11581b489e716346c0851509e614f40d684f489e74f5c02f8d010e521d7433e868b2a9a13ccc6e81ab0c9a11b4c6a8d5e9b0302dc11581b10a7a61fc5b4c67d31ed1dbe118876e837f2da46c081bf1edd360677c81bd1dd92eae5d58fbb1df207748214bab9b022eac7764d8183ae074480243cfad961c621aed5772181025e6c096ef09a6000c1e7809706ba06d24b4d1b722b247b487b82cb12d10d76bf4850d06b9025e6c080970a4e5ba40348d669b03)) (q (ReplayFast.packedGroup 6 0x361210bc0131b263682009c00908ba017c234805f0186162400982170e660dfc4388763076617b472b48718186004c02f82170b1206b43998e5319f235aa10bc01301861ccc33f93510026017c06181690b121a1c438871903464cac2c68bfd145e34247328387042e61fc2f64871818619fc9a8801300be06b40b484b908a6399467c81a333de4cac6be85b5138d1bd63868e148027030c009800908ba017c2348ceb0a2e67ba234c1ad10e10dfe0d1932a802737cc009800908ba184430980c30b122c4430786151cba1c4c6cc8de100be3e5467c8ced0dea11a41bf825c8deb002437a8e429ad71d9402c8c79139a16d46b58c669f2b06b402f4df381861c3c72e4ded801211743078dec9b2737cc2208e288027004c6c94f93a9fe5474a8f43d987220f627c8c77b102a244228bc06f00d2145a7c7c4a52ebd37b6cf18ded01ad3e3610797a08b4f169c5c5840718293e26ae1856f24f93e1e2fe9184850f0a1cc114e8b865e15020e5ce8b0396070477e4f858be6566c2fa487781f249ba240c48110ed3e069eb941128713df62c480589ef31494b508d730aed34ee1428d3a9eef083c1324cef99de450488082e91e413dd62bc82210a7d18ee31d991c9ee74b649c44f71a25a10dc8b74f6fa1721284858465f8cbe19025b2cb050b822bea32fc65f16c93db67b68f6302ae425a7b6c15b02a63e52753ce931d4e41b27b4c5bf21dd3d8610d98208d53092435482d69ddb17b477648e78b7a239a153c3210d460a9c3014f5da55219ac86c4f278dfe1464242870d107e4aa47934f5b855a1c94c054f59a3d215448064e718e0e39c27abc50d1ed53d5620a8e0d32213d4e3248c468ceb146c2de86748cc71c8436482ab25bd11d633184748a27146c2894f51862a2ce220ec34908393d2618a82ab05a5142e3628485106e21e428598bf2545291e2e887230d8a291a79bc6490c7f1b3c31f4f23865e530a3dfc5d709861efa20ed20f083a535a523c4850c12146c9c48a471e46215405d82a910f23c2c18847bfb3421efc7824f35900233fa51ec607147934d63598d349e4f60fc9514f258c161474450486790ce1b4a791c4c3253664ca6a1c529290134d623c97b2883b04c4a7c4191883a0d240c893811a69156626984d10ab115f620e8191298615f46a145598ab200ba271c6a109c53c7e24288769e1709849514f098262157a722c7051c890ca615d83289e0b102cb1893069a6311e46984217842e0e4c10a4eed8766470a476cd350dfa23b2482c04112093b2e77691229d7b2c4499f8ebc9ad335a42fb8eca9e070a0c14691009dff13f406e8f0e9a6b530c1a48d3507c53bee69b85ae9df3374cad94ef1853a0e92777c29d04ad2706b4e99f105461c721f6c3ed13813bb68ce90e51e0a3b32775c57d1a393606045808f1cf10d1e1a38d8092530af4494430bad560c2a765cecb22c109b637f826c9dcf3b9c0e08f369dcf41140e58efa9d17409c78781d7215d229e745908f114e420276ec1632da90fe6cdf9133086a45021f6c3ed038206f480243eda086071c7dd4347868e0fb41fc8a949c630cbca40802e967f38c459f98749db70dac76ad84f0e693b4e1af98189d9f146c261941c9d9745742fe907a9ad345848ad85fb20f1057ec7c8d6902bd3ab6c8496ee9d0f3a1c7564e8f9d1e476a719ce3320e936b66d6850c9d93149c2a049bd937a51a2761cb1307f22f22105c34b04153b0613c83a486173a841854e879d0e17ec2fb90a89d0f474c2fc90a68a271af428985a29d0b3a147434ebf8a9e5bda75cc5b3097e50d475ac6bd0d8e307a6e4c7251b913ace35e88969d2f3a5c8d94e89952e0fa452f4e7f9cfe3a22756d0ab23aa17f48ec4ea7859a415a74fc341076a632ca594e9d88162a4a74dc69f0d7a54a273dce7b23813a6692a87731f793a268dc90990bf646fa743d0bb23f617ec8fa4e859d123a1a73fce851cfd3a5e84a85fd23613a4629385f50b553a3e8eb85fd215d3a36ab2871c9d173a2c219843120d53a2e841843d20dd3a1e74390bc9d1317dc2fc90b89d0f17f48fb4e858bee17e484b4e7fa13617f48dd4e7d8bda481a73dd1bd0bfa427a73bc6b32f6533e600484db19f139863ff87f11cc22002739c427074939c646187f1118a39869ce82491aaf32bcc98836a879f0f3c6ab4e598d5a0ab498c4e319c62071c0e28f349c63401c0e58eee816312c40584e0da6965cc2704c223082242aa703c4bf246937eeb0e82da9bdf104411189c9261901ce2da80729bbb37742e185cd1915377656185bf155d376621298849baf10242038a6e9b9f10a4ad442198176087410c4da78d5616e44584da38816103c53041258e72049439b4d9f8b6a367a039d76f081617046e199a11182166c3b9807299ff101cc884a3d99fe1a9451e88b69b3f4b6c39b88af261248ac9054d519182370a26bc6a909ad0cb645b832d334d288e6eb8a2297fb01245fe4d4982da4d3a693c69f261525a6bf18969202a07147a44d258d3e4af46794d01a7f61ce20ecc1d91e0533be88582df05c63c620e9ccef1a02074c0eb8ef29a033bf40ee8fc099df3ce480481d1209109c613883a499d703bcb4d428b889e126c245417d99de33ac0be81c90515121e3c4862886bb041424342c385860d74cb4493da3b6405c0ee8f4a857f24f415f8ab2919b) (q (ReplayFast.packedGroup 6 0x21fc62f82b70d0a0ffc75981712f15317e3a282b690ff0adc01f894714c6317438592b5118a21b41ff88d10e8a318c33e8b1d2bca319443f97291709317690c86850e89251e15b8a63007e1c2c4e68d6318ce174c3a688c50fbe251c71e8bd6928f23446378b232eea50945c342b798ba0adc48ac4012b4d0ade15b803f14c62f5c38592b5118a21b457a851d8d7a4ac215bc3e714c600fc385894f0a3a4ad415b88c133722b8228ec70b1646627c2e3945c856f00fc38582b70a3a0f9c19b95e1111e5dac35e92b51ade23040b892552f0a36c433c8915163a2c642e3870b256a231441b86bd300a251c3248505164211f431f49158a4e16bc3458b190e625744590451d98de035ccdd92b4856f0cdc1f3803f0e1619dc6e485190a36147459182b71639147638383e7066e3984c4f42b7807e1c2c19b83e70cee372428d851d0a3e5dac40e861f0e8e1af495a97951ade230448a817124aa5b246d882b5056e17d43b581bb2c713176531803f0e16171c3a688c510da304435e92b1160d298e01f840f0822298c2058c1108162c1ccb18c4f8d7a30263518321222a2312531c3ff262250945314bd1840656a258dc5b50b41030e1f48e08807f38545e880c318be1c1458d8c4f007e31724e1c40d25f5030e5e889c30186318462e8b1b06420fcc5c18c0907fe358cc4a94251bd323642f8832b225d2e0e35e8a9b86421a8c6f440c381862e0c7108c0916360cdc1f38e291536088c20482db243e202471c4e2187fe0f7c2118e21153538a63b18e289c735fd462e4d03969248b470440c38186317c6818e1517a1340e62e86c1063a0fd4382819681872e5c16c87631c52030c54d8c09081a088c20f90ae81870ef40618b8318ba0c746818c610ec60164a5a871b17a20ea4ae34d039c72340c3518b1a9a07101c18e86c105621d2c97640c398be30245c18d031c86030c1d483b52b8e2f42721c3eb0c923174b9c8891143b49543b98a1d19fd030e38e8e4301863182721c05918b938a6b9f8b8318ba143418e95589c4338545e88e211c5206ec111908f1df2467a71cc3e9163538a6204840d18125ca45c14e2187e62c6a70dc341115938560008c5c81871b2420a80c31635384699783d49c13088cbfa4dff8a4a1c02169c8bb101e22dc3ef82d31bfe1112702c5b507d650142cd4df98ec662d26f9c69f183937b619b870507de53b4b924deb8e0a0fbcb928337338d379635687349bc310149274dc18e164f0c2e9851b26c1221635f88849b7760a44d44da193ea0904a4344eb87ee517c19092fc89cb13ac27286989b3305440809550842f121410b4d9387d63b0a6c2c235303d35f635086af16b135de4558a489ae32e9c18e8cc69ad7327418e8b949ad31c3478f4d4d81de505a004c0091f1134f600495629a4700247914d0b80123b72684c0092b8533e600496d499db00247274961801225824a4c009129133ae0049564999b0024934490b8012242a068c00901a122a600488a899070024b634c45801235c25fec00930192fde00498c097470024bb142fd80120bf2588c0092d9515c60048570945f0024ae2464d80121932511c009214522b600488ac82170024085456d801215b234cc0090d311c06004870093d71a7cc7e49d3801267324e3c6ad0d562c9a481c44f091501c61f5807091cf0024a6148718dba6362014c029005a134466647fb988a64ca1f6d23d17450bee382870317a901c60388de4837f06fc17d83ec83b3002474641cd839a07640ed81cf03c63bd20ecc1cd1dce408c0eb8f0c839b1fec0e681d9203907360e181cd1ded1fee77390aa8edf0024b694741895a4d7a0e5c40503951cce2d988e68a27174c28946fd8d923d5237dc57f1ad11a3e77d931a8d0f173c704467f814e3bfa30ac0dd1a79184e1f5925280e70fac039405f829e017a00ac6c1002918461f48c8287b30a5c1ec460f8b7e44d22d3c6a11d49158e38694c886ff12b44e94289a42e348a10bc5d11fad030e35687fa80bf0a0c1d7400f8512003a00ac407251d004e01a876e8013002422e868f0df6183c33f86150026085c03680c30b4e1c3c02f80151462158c27d873312f20964b91861106fd017e33f80151462017a308cd7d0b6a16e44e345a7842e169c28ac06900de14522d3c67f26a2017e10b801300121174481856300be066c9958e531afa16d467c89c68ac71844009446987e227aa1c0c06900da0cca10bc0c3002602cc23496270026030c0b6846913be085c9a7800908ba240c00a867f146235dc34386fd0c2a184c1c0856300be38e409381a703f607e40178cf90ec2033c7c985a71c21158e37e8381001211743078e211c0a398c6dd99eb06ae4dc45fb42178186004c10b8469802a19fc51885631aee1bf42349227342d18460d3805e88d31bf41c084688ac7030c38a87130026017cb2c81a71bd9085e2c6889c802b004c0d4805e80270054b39805f025e030c02f82170012117400987331bf2049c6854013802619fc5188d7708d33e4c70d4015842e030c389816f0e2a0a8423496590ac612d407d8015007235cc004845d0c1e1844cf18a228ac7030c3898e5c88d30ed410b80c30e2a1c4c009952706565ca433f8741001211743078e291a9a3704cf1937106be2fda1bfc00908ba183c7108deb1cc636eccf58562842f030c10b80130e26) (ReplayFast.packedGroup 6 0x15448af89ef2292372429e879d1f061e4c11e847f2a25081e0a183a92ab60c148b2413982863fc40a7914f0376081c790823b206207c48b285570a0604e43d787992dbe385211dc2071e423fc48b184d5229e050c0dd8105011e08ec0fe914119021eac3c487b72e1e33347148eba84773c8404781431fe2053c4d3420782863fc40a7916309aa453c0dd81fb03f207b48b290310aae041409c87ab0f6e45640eb8ebb013a4524b4781a71f05075e818808b03ad050e8ac8143010655d20c7d159013a45220a1d121031e41fc03d808300fe341c8808045054a459c75d8143040e08ec8b2820920621f4c25284a3093e457c8a4914f0ace512a3e9c27d00f6020c490915909aa143a11dd121031e556a103d07f029a0e4c7f84143831e41fc75d80e3053a437401a807b010601fc683910104620a948b3827d037645043e98f21040e3fc410681ff22ca40c404585fb22be08ec0a181531f0614f48a48be90f0e1ed48b1801103ad08ee251849f2292453c228856b2da1050e3e98f2101c64404022877112421f3c26a826722b2050c2794207837609f403d808300fe341c152829d21ba4404118818f20fe3aec8a087d31e42038c8b3814d0476457cb4387af027254542a79031040e459211dc14d02623aec07182a522ce01ec041807f1a0e440414e827d0476437401a80450a7a452425192870ef61ebc3e295152eba40c40d1880c97d33aec04580e32d82458a3e9c0e322020224b5687970fa65652432c15b31e1063e03d808300fe341c880829d0376063c0f6819d03de067c7908ebb101a21920c7c64300163fc403d808300fe341c88081bb2062063c0d481ab1f063aec8b1814b01162fa48b2859302f61ee43d6951497d3002c7f881fb03fa3c848a080dd18c9063e0058ff1053a43740dd9133031e3b4c7c1418fa26640c4321829d21ba00d403d808300fe341c8808231008a01b40dd81a71d7620340458743025e3e4c1de8d55326a1eec226878d031e34bc0fc8f20934f04848b2464380163fc408281011c4240c2218cf83093212d425784a922be45248a78157089e140c2a6954e83af40c48b289a70b2605ea005c161001607d455b400b9b8e3c848a086431f0602ec5f481bb03d607dc0a2903122ca040c0478e5322660efc21881d702f2448402e87b90f760e543e9879922020c1c00582e925e617145b94e53a062023c08181bb045606ac75d91630b2645640bd87b90f761e843c693492e1e457c26a969a83af075c1df843102f244843dd83950f325ab488046438c8607d45f4c161156f56cc8ac4643a282190c89081a9086244ca321cdf5156e190c8af91630bee25848b24ab783e63c841c99141033640c41ca910105d2069c0d48ebb22664bcc55b8be91019393e1749101072a0992721c4b715d138e6041827d091e11349244e29835644ca710c19b1f0538560ce8eba9bd707540cd90309b9314f4b8d8f8296973e0c111966c8f8737d40ad8159029a054c8af91211fe23e0c321d7a1071e15943804477969611da09fc13f0b1615da15fc7c3057d0f4632183d11e5d36d60c683b09b431034ca44d7b8b121c726b1c6d10eb9344e9af85aa999b0efc6bd4c6583ba344cb564c6194aa0b9c55f48d7806600d447c8deb11ad317e9ec8cf897d30df436c97331f25155602593e28a9715542a5901296431bfc39487630ebe2c449ee4a638a4a333204bc407012e33fa51ac509106e5ec2500c56100b1251e7c2976c90ff487c0b984091b6a3cea2cac3eb0562280437086e513f63cd21e1c3c30b4511be23c943c88970f9c39282ad0642112a184c6a306420ade3ef886d1b410446362860909861c9435682ad02223d6caee88af0b2a28d20c9c5252b3a11e435993852c2a04b4a1e84b9010a159c05b846f0d0213ec2678c4481370c8418e8ae1056e2c9c04d830902e2064c583985b007e2c6443f8b250b520fac67098991639064ec2d803f085a064c15d92d5163a2c641f2851b319e2c942d495ca86130c8418e8ae1056e2c9c04d985b007e10b4368831306122c1c0c992ad163a02ec58c851b0d7e174426185a310aa20dc2844309861221fe190831d15c20adc67b8b2686130c8418e8ae1056e2c9c04d985b007e1b4459285a907d6622458c8ce11639026e1908a4f063a2b8415b8b270da20c4c1848b0727d23924a6f8dd501360984590887f007e251c0c68b1c928f2fa458c487f9c9209cc48b853111cd0c261908a4f14c6102419082b7164e0c7457097f30b7610a445586d1062621fca708db102e60aa43398679163a563c18683092bf22c8405d8261007e2c642429995254521fe19082b7164e4d2c45d95430ec62c9215bc3210d7a21fc01f8947160e000457a83e7066e0adc5278c5f02e23c142f18b1898bf0f9cbc88b1d0a5a1cac48b85af09a6134462242b78642251c583840b10fe0c745708427163214342e582b72399251e190831d15c250944a34a6380022bd24a3c87f007e0c8418e8ae1164a16a40008af50e0a0fd4c8d8dd5149e4bac590487f8a920c84cb188c10ee6090c0008b252a862bd215bc32116320c74570803f30b61afc2928b190bce2c742618b270b96162415b847d0a0a20dc462874f11ce2c1a15bc5e70ae9090e43f803f128e1c2c53192b518be0adc62e869b118a21b435e942504861b5a43fc03f128e)))) (q (q (ReplayFast.packedGroup 6 0x13c79f806b00d201b44b783a50a4a15e47bc853d1e7a3d2c24d81791cf20bd4072867f1b72002a0bcc1a7035a05e47874139804201b41a9813903af095c78a418f887a002a0bcc43f1e6104e602f804b1de6053c1ad83571dca3cc40d481ad03463c3c73c8efd18da3d2c6c0835d2a7a1eac2d9848680bf017c7a2412383fa25e202fc04b1de6013c79f85511e8e0ea438c80692d36013c79f804b1de615447a3804d1e32008426a81391e52053c14181791e7a126c22789ef08c6206c3ea87f900be0d4c69a804d1e3201bc9e98f1502462da418d862f272e002a0bcc04d1e32012c779853d08f23b94b8d87a50ff2017c1a9835b27a63c520b7c3310015050ea788b0e8273154438a8f468103185c488405d87e60fd452e400b827241fc005814302de3654075805d045a0204b6b915882df04e483f800b1fe2050c0b7916503be3c846f58f83020207848a08a2d2242053c08e879d0f521724587416f82de04e483f800b1fe201740cd819d1f063aec0a5811d0f461e340bc8f212e1e456426a8ef882f35d648ac416f8272190c83f41438286457c0bc816f22b105e60bc8f83027241fc0a1915f001636647f84179827241fc02e8167156d05be09c907f01f2002c7f8855124de453a0a1c13920fe05b402e8ab68273343c8af807b2062088c8b185f922ca1e447f8826300f640c4687915f043a37d40d183f9000e14e458841358732034203dc07b01be456409c8f2080f7343c8af807b0a7a45248b1822300ba17e48ac813522ca12d42fa814300b24f5cb1483891541050e687915f00f605c429e91490a72458c0a18f21011e088c02e85f922b2459409a97a10bea3fc402c816f0d6e1eec2f7878d24a25b04b148eba82df16d456b4135a2c617e48b28d0f22be01ec29e914902863c84047805d0f86088c2a485690ace3fc48a78105026a54f4227849b0f5616cca0f4143a2b204e668796d922bd01ee7c181032d661e743d487b522c6343c8af822300ba45642fc84b522ca5b5c790808f02f616442f785690451017603d915f00ba343c83f407ba2b2017409c8f2100f635e40b7826502723c8402e907f0422265209cc05d20fe050c81881390412265209cc05d20fe050c81881391fe2080c4ca4139828640c402e907f02720fe20a1c05d20fe083c0a18ff102e202ec10a8179037610ac103813a82f305c405d805d028608542f58ff1020a023c0dd907f0a920d743d587b702f2083c0c7814d3206179c0eb8df50476448421f912105623fc42a4952109861b2c2dd814d080a037c6f88525047a0cd41cb83c51e06200441b89fb04b614f42b39149229e458c26c89ee84b763842ba423d9bea1c0211dc38b1bfd050e0a1820f831e05c405d805d2282393c10941d7831e023c02e907f03763e0c081823b1fe2075c3ce89650f6a45940bc820f335508ee7c1805d20fe08ecd0787aa8477017483f81bb027508a609d8ff0843f109c18341d780ba075c83f418f80ba41fc51081bb0f2e1eb409d8ff10f42063c202826503ae017483f8df5190612420c7c1bb00ba41fc51087970f5a04ec7f891410287083c8b2805d2ab504ee0a6951480bb06ec0058ff1031e45940f881fb03fa40c47909141011e01743cb87950f5a1edcb378f83199a06a4899405d8376002c7f8818f22ca07ec0f8903103fa450409d8143220201748af8f2105d259e406d96e522b1017679082e90a9205442a89515229e1ec43d787d50f3259e402e826922b218bcbb241438286457c026807b047635d20a1c13b0a92002c7f88551229e05440c7916503e240c40fd8f2100f6050c2549158828704140fe81bb028633ec09982078f561edc2f685910d6d050e0168277092504ee8ac81bb00163fc40c7916503e240c4082813b22be01d43d788230f321eac3cf81fb1e42023c021807b0286126425b84af095245248a78037089e240c3b6862f09e608bc13d82d91432081c75d4143831e459407c81bb00163fc40f89031020a04ec8af80750f56143c26a81428277002c7f8818f22ca07c4818810503fa45040fd8f21043a01ec0dd8df50afe05b411d915901f202141db9101060e0ba44a6821f027618142b0879d163e4bc4c8d8d090f6221841d483351332250c3ea87f1077e5c6c5128364831f01ec114915f02da063c7908d7922b1063e114915f00163fc403d818f0aae453c02784ab1ae9063e114915f031e08ee25a9158831f01ec6ba823b00163fc481881050376013c8a78503031e1ebc09d418f8f32208cb6f825b031e3aea11dd15903de45040f68f210452457c0b685bb00163fc403d80f9096a35cc1db8085229e4404183855705d21fac4a64229847a40c40cd8229047508f60058ff10a9e05440dd810500ea1eac3cf82071d76022ca9e859322c508ee0f7914103da3c840058ff10a9e15fc2dd807b1f0604048ac80f9086202141db855522020c1c174894c8273068c5a5407b827201ec937915882871e243cf87b7040e3aecb878f2103f607e40a14207834e4d247c141d7ad663e0a0a1c64302e2075c8b14139827201ec041850f22b104e609c800b20fe050c8b183a90bf23ddc8b24139a2c6453c09c907f0c7206ec0a183a909aa3fc40a7907f040e40c411d8f210422099211dcff104fa037c11d835d0f5645643c489ef0c52452404e8eba84773fc4082804704fa) (q (ReplayFast.packedGroup 6 0x27fa079c0a30aaa15d402780490146012c2bf857b140616d40794575809e012c80785490aea01644b691ea8aeb15d42da8a3e8aeb013c02480f28ae310acb08455581461d9210ac41732d5028e10a80a30ec627b2051c04f009a1d8c0518fa1147615c488691eb090a18c450391ff0e1e15522b8c06b00d201b403785c50b7e17345038a1f021a2402051ca4300d2013c024806d12c60cc418e914b014645522b0c9ff1426285a10ac561009e012cb508571009e01240798747019606ec0258575257e1774460900f25b259b47d2812f2fde25cc261960b0b6605c41218215035248da2bac04b12de10044cf8e9e8ae3013c36387470196012c2ba85710e165a8448e8b8313fd15d63a380cb312a013c02589990b9615ec8fb900f13c626822b8c04d0092012c20583e7066e253c6b792b32bc205c44608809042a495410e989f088e241c1d48e728ac324643a380cb037601a4025806d13ca0ccc1878001064240a44ec896b0b8e0fcc83d8fed2cda44bc0d48f7e82df01a403682d9063a05ba28bc18d2d91143e623895707f913f62f294670a5a1cac2c4994311f6076404f945489e747d476494552f42512c7ac44d98d3e4084670873311221104bf044ab93820efa249c4c30dca1bc42df8e04892316fc9c444878ec61c6a23dc7630e2d03ce07991fa863702f418d447786565f3400544619ea22e72218cde32f510efe37d915b22ba17e483b43bb80b2350a1d7cdb1075d0ede6a28700871316043b843818b6a19d21bec8670c650dee350873c86e3173ca7e4365906e138c45989a886bb30b461085cd0446149c76494552f4204b4a25835d06ca403c7e98757045a066c0758baa86cb30b44db8551216e066c6b3435da02215448f6432983363b2218dc9ab12ae0c1635f93e085eb178c36380bd14690a9e6c88bd884ff1afc15342698b9e184a132c4852391098e35d988b25d9096e40088c52a2d09662e08855118a266c2cd425182e6170c92185a110ae30ca0a1c4110812305208bc2511116045a09fc5250e4e083cca18ceb1bfe274c1cc813f129223ec2c481d90c9211f40a1825904b62a3453d840b11462b04ae98c6084b71a1c2088dc72b66118212cc5250e4e083cca18dff13a62c841cc88fb0b1207642568143158e30e42048895287a3a1c9ac81a904af48dcb99847a847b495416d423ba14a1d5c8604231a15e33a4824420f8286083c2f942298ec61d0a108c0f10459083e53181df0eae4f5ca0885890732075a0efc7630b6d075e2928f74828714942d784d10e4e134c93196c90bca311428b80ca82732154462920a823b1d8c3af40b58a4e28ba057c0b5125102062b883a680bf017c04081bb12f1020602f80811e62012c77981a92cda3b9202fc0811e62017c794804f1e7e013478c804b1de618f4787814d015e089c08e8ee506f606b40d18e791dfa077c09d803102861ebc78a827f250d0476025966d1de502be1118f0e810304e41f5813907ee04740408f0f015e0674034806d122621ec19482bb00163804499413981023c3c057811d32520674034806d027226dc43d8329057605e69fb800a82730fa408e9929127504760408f0f015e069c772804d1e32012c779802100da047441a81d6823b020478780af034e3b941f2805f1e5201ac034802100da01bc77783bb1e2a4ff41af83f7131102be0408f0f009e3cfc0268f1900963bcc010806d0c7a39e4018811d03363bf47a58d81020a04e479e849b089e136c057846310261d9c11881d6815f39e40408f0f023a3d2c09c8f3d09b6066c77e8d8100be3ca40268f1906a60df40578f148273012c77980811e1e04740cd8efd020a013c79f81df0a7a3d1c2a8942a823b39e41f2804f1e7e013478c804b1de6008477281391e2a04740bc93d32eaa48e47a786310c8a25ec1fa8a3682f3012c779804d1e323b9409c8f15004201b412c8ee500963bcc1a98a270f46013478c81391e2a052c0408f0f009e3cfc036863d0c463d3c142849f173665cc005411d9cf20204787806900da04741a98179059e0ccc005411d80963bcc0268f1902723c5408e93d282f3013c79f8f3d0936012c779814b1cf2289c3d187a70f1a213423b81791e8e081e2a8858482f3013c79f804b1de6052c080958509aa5afa09cc2d11069047679e804b1de6052c080804f1e7e185c7d9811c8103008403680810272075a0a1c06d0042095a09cc06b00da04e479e8143019a3d120a1c1391e7a013478c804b1de639e416888351dca14f47a585fd1e8d04e60268f1904fe012c779814d009e3cfc31e849b027239e427e82d125a2136c7a54139809a3c6413f806b00d201b403783bb0096013c79f8ef3029a13544f780e70702002a040c04f1e7e012c779806b00d201b4037812f1dca020427e8f8b019a0eec26a89ad1e7902061a9804b1de604bc7728a270f4620643cf8033029a017c794804f1e7e013478c80210c7a34ec7a781391e2a0dc40a1877b0502002c0bc8f3d010200847d341798c465de20a1c04f1e7e34ac24d849d1e7a19347a3413986a6012c779812f1dca289c3d187c9006605340278f3f009a3c64035806d0c7a09fc1189503049e4a1c73c86171e8a126cba38f3c80bf012c779805f027205e40a18ee483bf126c24e8f3d0a7a3d1a0bcc12f0272017c026804b1e320a0c779814f0752) (ReplayFast.packedGroup 6 0x6c014457180363c422b0c01b1d15155600d865e8a63006c6914515803634c227fc01b11d910c600d868e87bf006c71843b180360ec21bcc01b2f7d003600d800c80a3006c0284099803602621bbc01b0dcd0cce00d88488663006c673432f8036277a01dc01b007500e600d8038861f006c49b42e5803635d2164c01b18890b0e00d8d668583006c6b2420980360b020ccc01b1abd064600d8d5c82fb006c6a7416f80365a7a09bc01b1a81048e00d8d3e822f006c69b40cb803634ca05cc01b1a59028e00d8530810b006c68e406d8036346a035c01b113901a600d8d1680bf006c686404f80360cba017c01b005d013600d808480971af41bb40498b8e1d1ccb18e1080471a7490d4021841e17d200fd21d0e910076c5c889080371454025801b003e008c00d804b003e012400e869f00d201b4199802100160c8496e8924803b007400d804b003e01a4036806a8093012c065801d8036012c00f816f0092017c034804f009a007403683330172002c7008321060e24641798edf0246045c402406b8666002c19093d71275008e034806d066624fc190800a804301a403683331366002a00fc01f147e01ac0108a1727ae27342d991fc8043060c5a6401f9486007c00e802100465f1403580a3142e511cca289cc8147367c1fb893280d701ac034819911ed01ee0c081908097006c03d817d014627940568209009604da104c5eb11c1012e0358069045a17ac02c804f0096048c80491c9271e475a051c0a300d601a400f801d0092012c0dd822d13ca0b0c63687f7026f01647b5407b803605f403d804f0092045c179812323a101ee00d817d23a20b94024804f05e6048c86082c9026e01ec0b788ab11a901ee02791ed0092017c034806d041217ac216905100b20cc403d938d23f10b9621588f68147107c051417d82fa1014051417d861e0b94202837907be05f420488d482fb252c3af85bb33962554c42971d129a05f44a843df85ca0c3c2038379880a672c4a289a90ebe16ec4ce840d11b617a4c4289a302fa2682187c2e5061e25140b789ae861f0b94187840712bd0c3e20285b685cb1014034804d009201b446f42c9809640420ccc22d022d04de0269110822f0124025837880df1ea43e79573026d006e00d872f00de1d92065d9450195028e1a4938080df028cce5875700de16442f485e5033201640358069045a013c08b88ef11c2239424291e7216e17f4279419980d601a411699cb009e007c00e80210046012451997c511ee15841118485214a06640ee8f0680df028c037830f0bdd01be051801b0eae17ac58f99cb00d2012c03782c913ca27744f089d90d3e56a477588e70c121c3428d896b1c8a2672164c0a30b76006c3ab85eb163e0ea40dd99cb00d2013c025806f0592285c50789f12b523bac473848512e6268c805966d1bd90b26ce5804b059228cc4fb8df32b521c144bd42c980961b140be89ff2b5225bc382973b123905f624286c5098616d4c9995cd10a9006e05185bb003e0074010802302fa1d8c00d8a432f8a0b2452180230042007400f97c50d8e032c0dd8069009201b44e684bd066624cc05c86af05ca285c62e89af08160ab41f4952e85cb1b1c39085b3027239447a091531db20b14bf342c98d6a60043a28981135e24ccc4f840b2b6d006e3b1801a843f223cc7f401b8196087c00d89ed137e246463f98951339006e10f80a3019601a400e806d08620b2419980b905ca12f435086bf0376028c2dd804d0816006c97f89bd118a20dc43695eb27c263fcc328e01100a3e847558631125d0b9635f809b122e1a8cb48888f2fc10b262dd8555097a01a400e806d066602e435f804d0092006c48983ff18ba0f7c4928e01120e169c78e82e521f9006e35087210d7e0134024804b32ca0c84448888f1bc63fa478e90fd1d6e48ac91980dd011251a41648c65080a44a400d8f7a88631afc034801d00da275435084bd066602e449f843132ca0c844dd88911bce378c75b83ff24660b2489444318e4a12f435086bf00d201b4199893f32ca0ab41908430843f028c06585bb00d2013c024806d0d6a600491b874507ca0ccc2b886bf0aea1c9410f893f06421a8c156914b1bc63c74bf084ff2f5115d6034806d066606ec027804b1332244c1908e33229645447f481a90aa222947bd421f809a01245c1890d066e1bf410f89068ae327b44ce8b8312311556187824282fb028c2dd8a3f0eca672c3ab8a370aaa286c08b88ff0bd627a450184c312ce1c3478f817d13a1045e03580690092012c0dd822d022d155603580690092012c2f4822d022e23fa0ccc04b1fa505f632595bb145103ceb48888f1111028e2aa80a30092012c07989e90ae223844bc817d033226740c689dd0b6a25a20ccc04b009223840be801f003a0ef40cc8a1313b217244ba457181e6028c4f4855526ea27642bd97b7133a15d4027804b0b6a15c40b8963d10b2215c984934b117221742cd97cf043a47bc300459b880a48fa2bdc5bd0aeb391c4ee40f38aaa013c02580f30aea166c2e285a10af6391c4f845a18b8a000c2b0459b8aaa03cc2ba859b1efa013c8f580491e86012c807857b23ee05442a889f13206060c827459b9c8e285a2bad9cb009e15d447488ef1426670447245758b9a2612079c5bf0aaa028c2ba80f323ee000c027804b2d42))) (q (ReplayFast.packedGroup 6 0x33c404596c11746384a012c0251ab2052c69c805b00ae014c306860b0336069c70f8d6d19e2041404587670f0e5b0429e8e1280c7066c6b6402580b601843068609004a06ec0f581f503e635b47078d15011e018c6e2826707c25ab2031ccdd1045009602b805300c218343058609004a345403180ff021e041c6b68d39011e05543b48df70fa20e54075c2671b89018e031806119ba183430586092c0256342a48e17091620943ea826710690096031806119ba182c30480eb004a5804ac685491c2e122c41287d5103220d66e28823872a0e6c6fb80d102aa34e2012c02501a52066306860904cd1fde4b093dc80130ed400447ebabe637923e9c5c50986146c70247cf8d7a1afc6504583b05237f226fc34d0e0111fe23c897e803f1a842ee870b00964afc462886d13d60a3c25e86bf106e1424070850508fe011c41684df11821dcc2dc801f13ae279c2c18f908f9322dc462887126411f0ea0880d68f6f50f494192b88bcf14b4af785790bce2582162c4bd0d7e1a84416883710da220c27093e1058a5f823dac64b1e3d1ec63b18b971efa3daa3d6c3ad044a111a3d2c6cf04f2483c3478311091a033c0cc479d8822340a22bcf132a22483c34784572f1906de2d981b68edb14d4017473f88160ab41f4989a8e7702f418e86bf2fc2173444787e310624a4cc0e46b7afc2223c39184c31109183e40480c288ef1d9423b45e38d3a1cec45b87df1411175626384c90ecd169e3b696668b3f68743bd44d98baa4c9a1b2c4bf0f390d7635b825886531704614427fb18a105c7064139afe622ac09c827f0ec6312213fc32911561d8c2dd8139186e16cc1ae8c2d30b62a54610822304fe2c521aec1390b661a8445587570b761b44a0788551842138c52389a88273617c26a850d027216e48fd413986ca04e46158c1f30b617941ae8a92827316e409c985b0bca167c1ae930109b230622cfca89151a1afc81088912562293209cc365182e1afc09c8a8b31323094810889125622c2a09cc36502711366810885e86cb0d942dc86ab065213642cf8a8d07ea088c2e488b089b31cbc5b189cf04461cca1b2c6d1085a62643b085bb06ca307c60c8b6307ea00045df436589b216e45b194d5186a0d9445b44d987ea0fdc2cf84d91625167e61a8001178515162a095d90a8d0d762dc82231522369c42f83f720422c32194ccf709aa0ca4bf985e51c8e2a5411185270a1a312400080591f260d742a091b1035242e2194c6ab0a4e391c39485b9065215145448d09044617243978f931161151619485c50b721aac39785451f261ce468088b70afe20b489d94548a8b149c09795ad0a8a15fc22e93348653391cc548a8b182e173409cc5b90d56088ca8c88b0824b16d409240ad96f60ca42cf8b73015a04345ba40ad815a2dfc2d38adf06421a8c5b898710271169e2cf8b73065202b45bf810d16ea17042da85b316fa2dbc3939801246e149444a8dff0b122b7c1958b5d07ca06a419a8e670642506422e8b7715fa0924738886f20a610e4a34459f815a2dfc5bd9963118a21b456f83210d465f845b8450f8642188a194ca61015a2dfc2cf8b7132f6178c97f88c510da2dec9588ade815b02b45b8423b8a4a169a056c23b16ea2dec7be80ad14c20ca45be8763172e121c23d93d70c921434111925a86534ffc0008b5c815b2dec35f823b16ea16fc26183290bd623ec056847d16fa14142da8f6910661b8c7b9432996f63df411d8b7516e6146c0008b5d06522df43b18b9706fb4f5c7ab43298d3e0fd4ae5423b9c8e2dec27e80590a1e08ec3ab88ad07161c6a11dc50f14c20df45bd8329044608ec428906f06422b7a194cb7b09fa0164530872929e633b49ab83291755143e53084fd16e60df42878b710bbe088c8e693572155143e27e8b7b00b229845b988ad0a4e519c1cc8b7116f62dbc2ef8729015a31d42868b7d201e15442878b111b39169e3b79942815b1d8c056437d8b4e13f42d38b7116f61afc02c837d0ec62df4456833506822d747c987052a86065c45a84370fe2614c764437d880a2dec02c8b730b4e2dc435f92170eba26a433e84850e1a1cfc5be87170d3e19241be45a796ea2dc42028b7b0b4e2dcc28d860f0f49169e2028b7b0b4e17ac2928a61145e2d749ff87a583be2df22d3c40516f604745b88b7d0c1e1b8c28d8f69124e2dca2cfc1091b450ace2048446836f170c980884f242503160da80c5036d0abe350986511321dd444892d9063a1b0425f85a7275a167c98082af0566148429199348f3b1a8435e94350b821e723d0d5110e223b023cec8bf14ae53ec4de8857105e056c2528585044e167cc919a1d108d1e561f386928f1b104474e474994de2a04b4a8a9285270a4c77846fbb38633242de8cb68ddf090c63d44eb87ce423a211c1612b650c2618488c4847b102411180c309d6202c372823c822f4c5421181168dcf0fec16040f38d7a03ca35bc5b3097e3c5a347c14530251a1e1118409088e26e4405467f897a02f436582b10e4a0c5435794cf012e1f9437792328ceb1a7c32f889130c9197e1f58a1c81871024061464d8ec65cfa321c6e50dba0fa4aea463993926632311c32b0015180612089f48b5f16242d0c16519f1166e19b83e70df915ee18e800a876f056ca6d401b80360eda0c9c01b032515d600d8db48053) (q (ReplayFast.packedGroup 6 0x1846c1800519e2067402b8d6c800b018c69c8e1900da01846c180f9012a00146ac8101002e010c012860d0c16169c043808901a6345204ac1bb00db00146ac80631a7204040078e1d006601d43d580051ab2018cd098d38801f01b468a800f1c26362c70c406d8c1618340028d5900c634e40808017008601b467880890ed21eacb378e19000a356400b80631a7204040368cf10086182c30680890ed61e2c0308d830c425afa036c00f1c26027470c4063801e384c29e8e1d1c3e01b404a8cf100c600cc00b800f1c26386425780051ab2010c306860b020a022c3b487ab00ea0744b6b8d14812b387c2fe81a71b0500ce2a4800f1c26001404a8d58802f003c7098033006234e467881a71b0614f400b8e1c812b1544a258e1680af00146ac8043004a183408280330c16169c0478d15010e22940dd96f4801f015c70e86070c16003c6e64065a6aa4f7c0664061800a01846ac4057801e182c30380571c4a128c2324061837a07140e48d6d1a2a5d6471140578e1e389a007c037000a356440d88130faa1e4c0078d8300ae126403284a10946126c70e8e191c4a385c0308ddb012a34e406880ef01ea345467881c514320b641708dc52eb600b431d40958f5200146ac80430c1a182c08080950ece06ec0e280872e023452068c60d0c1205a457480ea812b0014b378d5880c3015c2518e251c32128470e88070f4e00146ac8025024605a422f8d3880af003c6c188130f52201c01b80051ab203440768d3900ae025407f4057806e201c0308e1d000a3564021802500ce015c6ed828d051e37dc38a8e2480af00146ac8043004a201c01b806704fa018470e80ed1a7205a402b40ff827635b2076c8070f4e00146ac802508bd03460028d59008600940de81c5038e35b468a8e0f040a376c0738067051a0a046fb83911b8903362a8828a812b038c0d08cf080c3003c6c180178bfa387a007c8070f4e00146ac800f2e3634e2007c813006e00146ac80430c1a182c0d3819b19e235b404581050ecd00160078dc5012a058c0028285050238946ed81231c3100160308e13012a001414e80cd1bb6386425780fb002d033604a8005053a018470983931c1e38642578d470876360a002c60d0c12003c6e282670fa21f140308e13012a058c0028e1d0c0e36ac12680d1094a38647128123054a376c06682cd19e103463068609001e37141338607012a03443eb88810faa34e401980611c26058c02280250efa036c19986591c4903460308e13012a0e3c66e8ba280c302541c98e0f02c6003c6e280051c3a183430586090c0e12840308d39020e03fc14282811c4a376c232881b10261f5440f826b05d2345422984ad1c2e122c2a685491c4608340a34061800a387425080950726383c0078dc5004a183430480611036201c3ea87a704ce09ac14082d905d2376c68a80ed340e04d204ac00f1b8a001470e860d0c1237dc14182670fa2205404a80d11c2502566fb800f1b8a0a0c306860904ce1f443e2810f1a72044c6d594bb000a38743eb8881012a2cd471241138c1a181c1ad824e821f001470e8df70c1a18240078dc50506099c3eb8881012a38943e8878919ba03fc70984b30a761dbc70784391b06066c0d38d6d19e2043c151829f1bb668646d5410f9a8e386207fc60d0c12003c6e282670fa220540028e1d01a3182c3038dcc801f001470e8cdd0c1618243038395073637dc0078ba31c261284232881b1026216c40f80951c4a1c04292837f1c3e385c245854d1c4636f4036c5fd1b05003e1ce8e0f072a37dc1cd80051c3a01b443e800f1c2602547128299096610dc21c8ddb1b06058407b804c812b18243038291094a1962007c005072a52ec69c8df71c3a182c30384a108ca206c40387cb0f4e003cb558daa80db34e46fb8cdd0c0e1e7c3e2800f1b5608cc380804f0a4a34e470e93491ada372c04a81b880c3182c303846480b70a54036400599ba016c6c180050a6e33ac3b780611bed00160688df71c26001402d8d8319ba03fa002c16501a237dc002827d051a376c02bc3311c3100162b281132faa14a402d8d8300ae34e401980250c16181c0878465102a201c3d396b32efe35b400281ff0ef6037c68a410f89363864a878e1681a31c4c713405b80ae533466e80d11c4a0cbc6ed810f100e016c709853719d61dbc6fb84371c1d043e0688e2500ae34e466e86070f4e1f340ab8d6d1b9615940878e13166a33ac6d5800f1bed043e08781eb2b1a385c6e585490c16182402d849b2d2d03460a980571a720554709805b1026201c3d38157103e35b40688dca82af0094aae415599ba1834304853719d637dc14882671a7a37120a9c0571a72009466e86070fa21f5c3cf87c5102a209c02d8e130a6e33ac6fb800f1b562cd471280d11b9604d6aae8d6c81a3182c30485490ad6385c24f848a80b7182c303846508ce126426a96bd1c31015e66e860d0c161824303805700b6360c70f80d1034e14f46e28cf11c26099c26d87d1102a119a02bc0571bee337414180d11b8903fe3b7806081a30e6c06840618872383a02dc0571bee337421c81351c1d015e66e8c82804b33740128d8302a6056c0ac814d1a7238746fb8c831ab1009602d80610c1a18240128e1d02ae05440ae8d391ab237dc0cd838f072a35b46e282670fa21e2466e81a71c3e) (ReplayFast.packedGroup 6 0x10d421d911282c75f84aab980482c316cc25f86bd06b905764548cf882b33394462932e82af2e9c2df8b9482ab1a2434a4153986e16fc610414f89a600ba0a6c4111691052e0b88612828f0f8c0d283da827710cc84b4135839608c2031c0630d1e483c15c82bd069a354a091c69f09861afc2df8c472fc264cc28485050bfe180c14780e1093e0eda090c4bf0b66615412c402180425b2208fc34b316504260848a73152d044e8b091bf087a4642080c1011d7d043e7058e3518f9041e0838c8b0b7a3212083c5c50b7e328a082c03f0bc2174c54e40ffa70a11e4359931309f612dcaba40abb2fa02ac16b40ed83ea448a075c70b0a36516c45787390cd219aca1a40e38be2481a06fc4cd0a2a163ca0d40dd865605e206ac4031f26001a069c6c7090a3702068d25f14a90336323978d0c8102762d98364812b02540709710812b3c6c0728e74812712f439282b129161b2c443408b8e56179a03ac3e70d0d01b61f4867e80d70f4c230406788220dc2032c3eb32dd00a6212802880c7109c3d240618682115a02bc4111b4500e620d841c806f058448540338b1a163c02640298ebe07c4a7340258dee1bfc2928ced0741005e2e09980800f46dc00b80292006001c7cb8025006621dc8d74033801e46f401490030aa212740038f9702025bda00bc00f237a01ac00b91af236e003c8de802920061544bac9041006607eca9a96d71da212bc25b80568067001c7cb80292006427c0de88a4802f46dc25496d6801f46dc0078007036656d48e0800f208200a480180071f2e052c01991a903f207f479891c3011e164c0909903235e152400b4033837612d407c816d009a02140149003000e3e5c8b9981927920a6c019400f806e003c2a480292006001c7cb96dd114900de0078549000e3e5c0149003114a427c01490030c5a0724bac91c2801f003c01b80f90df100debac80292006001c7cb80258c5a59b2007d1c30052400c01291af0aae003a012c007002f12d4762400f800e3e5c0149003114a06ec6a6987c800f001c0318007236e03e40b396db0052400c0828037002e003c8d64017804a00a4801853d237a4d54a2591ae801f001c01b8029200604148db80f9002e46f425a800f0265005e8db8007034e3b448e084db01f200940b380292006010c0a89355094246bc254804d002e38e201bd1b7000e1eac3c48037237a12d429e91ad2382069c768808b00d900de014900302a200e47988061235a12843d9884d236e00dc2548207235d00de014900302a200e47988061235a128401b87af000e46dc07c816700860134032827d250d01960038017012501866c591b68073001c01c80dd012500e60478029200605443d787990f56041400391b701f2059c021967905b200e48998123238a5a1c875829b009a12bc25491ad235e00dc22780651a761da43179107045e09ea01cc029200605443cc8007236e03e40b396a9220e390c8e284a5051e047c0494025800e066c0149003208204140338025235a1524003816700c246bc0d38ed1011601d40dd803880eb47048de8029200601d43d591b70f1212a4036c0172d810186820802900ce00948d6844f200604148de8549000e069c8e08ed100c2136c03a964b018d019e01291ad000e161c8e080670ace46bc0cd81a720823b4404584db002e01b4b604067800e018c8e191c1004a46b42a480070052400c0d38ed109b6022c08281d50b265a62012c53d004a3b448de8549000e019c8db8063095e00a48018151020a01d43d587892dae47047988ee13205019e003806100c7066c82040618376001c0b38029200600e60e896eb1e6100960d38007800e018c8de853d235a46dc07a8025094627cc8e2402580c646f40b48007213e46dc07a84b5009a09f429e91ad006e01840128029200605340218067100e00e426a970708c646bc22696b88073018c8de91b7096a58a4003d09f2382001c2fe91bc800f01840b4853d0a7246b48e091b71da2136c0da909f1c565d64798970f0f162044b8391af0ace5d9401c978307f20e2c0034061812a427a012c0e3004a3b42014c029213e018404ad1c30bf24702049c1a71da1021e19183210b3d00a601491bd00c201ae8e185f7238100a601481452b6a46da014c16100c2470c6e5806b028e06ec0f9957b1e6200a47cb853d235a47040438ed12e96140c8db8eed235e12d4689408780d601846e58161028e07cc01481a71f2d00a6014957b1dda03c4c3b969b236d00a682081031e62023cabd81bb23863b4411593871dda05ecc3b80290f765a6cb68879905e65b7a035c1611c56050467c406180c246dc0fb842280c3427c0358061237901ae0358791036501ae0358e2b1f1a46a464189c480db1e2c408970680d715a473d4063a13e01862fe91c080af46b44258043238a46b42a88151093e015c40f88450b09015e02b9133093e00c4145862f0c62193c88394db2cf603747984057893e00c4072828f29b500ce21b800a801f05240a7814b009a45cc7cb829d001d009606f8f310496037c798809301ce44cc8db80db1c56139c27782fd01a9005e06e91b72dae3cc2007d0eb052e441c15291c5010601ac005803504fa066c0d390411da220340729a150f161f1cbae91ad001e400c29e8f8f2379003e715853b19d5001670c80631a72003c70e803300da))))) (q (q (q (ReplayFast.packedGroup 6 0x21b4c7183e5256229345258337004100765598a5f152e2b6454286bf003a4ac208ed90b14621a0cb9781710d3619f491b973318ba015c2dd85f517fa0cd408e98e3260e2314460886d24aa077c5288a4f14b6035c271802314b1077e9589473152504765598a5f152e3a2456c8aa5055a0014c90405783be04742fa818700ad077e20281de80af015c114811d03ab22a42fa40579d5a015c62e818b06b208a40ea4359823a5ccc2028229146248dc2fa867d0d0a14345fe97d92f960e3436d819b06b1015e62e822900ad0476c8584050e4e04741ff8057263e0dfe34b868b09a61344c5781990ab214d4380410980022c4a02bc05702110086782817100410dc60288c3c86cb3584a3483d483ab0754542840917990d76456834d06960ec2198c72b1152317cad4432999c65084688401782b20f941ff8329065e02b40ac83e5065e1c9c190830f002d0cbe19086a30d7a0ab430880f318fe54ccaeb9795011a195c222878f0891005e1f2879d06421a8ca88864901e61b542788893111e1c2c40e922b151652f4a3485cb002d0ca61ff83e50f3a056419086a3081602b4200832914ea544432486d510d652f2194c727061f1a8ca88806100c6192436a8893111e207491594bd32c62f02161c51d02b20b0c20786bd1122223c3ed922b2d225dd495a94690e16005c3a383b3182e15f420c40178e8e0c3c5df88a9002d0c3ec8d8bf7057d0b0e155840f0c0e1a8c35e872130ca2244447923324561f8ca348501253d05660c2874702b20b641b24159830a05643a38b8305860fdc3b28006858730fcb948bae830b1af454d800102b20614161942518ba4c4419588e70a320c3c1f98a7d1c822fb2187c32902b20c843a3912f13a617c2161c18506421af45e283f30f3a0b0cc7f418582b248dc5ea8243181a0fccc8d879d153d056635e8a9b030a0c3c19783ff06620c843518158865f06141ff83210d462e0c1978c270e160d72197c30f07fe2e0c056832f07ca0c8435e810d18621704cb38971118a0ea4436891b1af50cce32483a91af506163a383650666100c0c283e505764bd43ce8acc865f0ccc0c28411081e0cbc2018acd251a2eba197c40f08160cc419086a3061e0ffc0568159865e0564613835d8b8e012a0acc10d00c630c400b89a902b2306a199c40106ba061419883e506421af43a38333187e03cca998649088a0ea4cf3435d830a102c1fd8c3e86670cccc8d81850d7a313c959870b080232aa199c1850d7a0c3c1fd8a9b187d06161f283210d7a065c0c283331d360d742028411151e1cb44a4851086bb1b7435e835c830b0f943ce872f0e8e06141b2c7650a1d06161f283330e5e1af420194df1baa06340c2924d157d0cce397800100f6100a198c33108aa0aac154837106ca4bd41998a6a86e30cc415492f506662b321b2c2a925ea0fec1f2833314fa2b2445794df1baa48ac0c6818506524c82199c33108aa0cc415583e506421af41fd8333175e58640cb43338d7a1044199835d98124aca199c6dd0e12537c6ea818d199e32e42ed8cfc86630c3c15582ad06421a8c35e83ff015a4ac4447922b065e658c0258c27021a005a197c7090e1626a40318c26861f0f941ff80d70f3a2e0c54742fd85fa488c62042fd866e0b5c0619945159d030e16d93ab01850b5e19082ad0d4606440548cbf192a16fc35f84c304c65f8439e8cd1111e2ec4907883131c102a615683f324c251949c28241015219244fa95b12599074615683212d2a1b040e88800849f0d4c127866127f9093ea08824e843f1aecb9b821e849f093c0c882d700160c8417e42d7849e0cdc1f9831305ae10241118dfa85af093c0c882d705fb3354637873f19210b5e127819105d20b5c5c1935118e61a0c2d98e5f197d0ba654f8c7f159d0b5e99c91fc849f06441f9824f0d460c84a088c0d18821e7435e86d705872a3c448888f25b248accb18c27021a30c460d85b32415093ea088c3c83230644afb824f056e30443b182c2856f1d8c15b42c3836604e418a8622849f1d8c1f9824e83231d8c1a983bd0322198470142b79156143a0c8c2ad0ec62e5ca0885b7080a36c44008803106e215c1598c6f0a1a32447b585891952503c65d81911596522c2148bac85671d8c3d883212672002a152c16128ca090a151c70907ba4ccc99042378e4e197410792af0ada159c11b8eef2ba5083e32e86452d564aba105c1991159061e5f2820e80a31ac451887270042149c0c581870346082c028429b8d42048214cc14500c61eda14bc249103a1fc46ab42958486316a148c3e705650a2e2938ec903460b0a141c46d28e103ee07d96212ece4aba140d0871f0e461a13ec8ab050e002a13dc3e702e61024737426b8136002a133cbd7182231bc26b8b2284b3026c591424f87fe001a126c4b7061e50a40779799014a00bc027935907b2191a125c40b081e02b2119c45b230d08c61958d85001508be0568217865615ea0eac40b03a9081e303800507e62fd20bfc17f019f033c0574205881616c20fcc34100c23c4c9078279010223720facb83178907562088a7483a31a8c1f282b683971d8c5f941c98e1a085a0e3c1a90a8106462f481832829045637f834b022a06420e2c6c70f7d06f635f92b0836704e405641a18e5225220bccde5168505a61d483e5087e229a0b2c8a72106) (q (ReplayFast.packedGroup 6 0x48f45944067803a02445f74047933e005e033870b0b8e152400e801707fe488c121804702f602ac5808bef040e12fc331942516d502ae38585c7003a658c460804b25b20c84a078afa808f0ffcad3401780ce1c2c2e38727008e005ccb198930e9a4cbc05689a9179201843c640178a92007446092d9002e6004121940f000230d200bc8c125b2231443685c70a9200745798bc3178a146ca058243246e2f2416195e5002d011e033870b0b8e1524205874d11824b64064851b2816090cc00923707ca011c05540c78a1214140b196e6808f2cac02340ab81ae07d45fa404788161c2c2e3874d1182495496c851b0cde1c8446188c510f221b4bc88165114205a41e4817b3142165c26384c302ee0cf419f883f1192203c71680472816231c3ba87df273a02ac28e89090baa1da440988210f5604cc991855f0b02031cad584888157131c28d804712fa2c042ea876905aa1e1c3d580ab0266091c1c4932282f70dbcc7a8b0082d319e41e1416588161c2c372864319fe0f14bb580d71602292c56e82a9308a2bfc93b8af68193024400e891517dd024600e800117062bea033c70b0b8e1c8400e835300ce0ef41f383370816096caf086770e9a5dac4368809118249541e3989f1b62035c484867301220ad438388e31e4a146c28f89230ed21dac3dc8b4302f6088c6f78291064a0c8c1d6877b0caa1b4a033c5c700ce034c1ff8a310d0a1a6c064851b2816215c6f088be81930ffc3a38549003a05945a183f3284a361406441658e16171c00e804b284a3612069c70b0b8e007475c8b0d0d5e30d4190804a80cf152412181650a361c2c2e38721244605bc383860700ce05a40be80d3108223143c2855d0092624c3a68335026202b420294d681a705bc58983530e8e4e743ef8db72eea1924056951107aa034c60f417d8a360dbc35e98cd1b82231423e886d02fa26a4c32920f015905f62e38e8305462c220b4c16f0d6a28c41f285c70afe17f475a88bd118a230c9ce886d0fe205a41b7978900461b4c6dd80ac82d31c1c1a98b131b6e0924657864908ba1c742a383a932a9019e2a4824302ca146c911816f06a61c2c2e3874728b621a403386bd0d861b246db83d5305202b2033c5c70e16146c0b4804728b621a439088bd286a225c461866b098e1324033861f11c601be19d806e82df035c0c28c3c82d320f441f92d91186223433888bc82cb1ad400e922314622c346188c3505865f5c00bc017135104ee1ff87450d0a032600e92972e5237a2049d7c3087604ea023c0470086157a037c339326901b6453816502d210e42219122803b007402bc18306b901462868cb71ca21afcbd481bc806b31ec4598cd8803b00d4afb8035099a1ad462e81d5003a015c4a3817114620f940d281a309f6117402885cf00de01b43ce8093139209fc43486b90d861b1c65783d50e623242049c03500a2007435a8a3107ca015c0ea8c5d128e05c40d181a5099a01bc036879d09f6117460f996b118a4e74657837080db173c1118093161201b4cb54093866e1a4cc768f0480df173c1118b2b260e01b603788c680a300d44a386b5146206940cf81a3003a088c2978c5d03aa015c0288b05179a263c0368be280a300741118035128e1ad451881a307ca05c462e805700a22cc458b85cd2846200c037c7750c0a15fc7644051806a1ad451883e518ba007402b80511896308c35f92b124ea3822028c01d006a133435a89471462069427d845d00ae0cdcbc280c310024e74657805119a901b60108c02806b00d4037806d18ba075402b8093160a2f344c78be313160082049c06f003a07540368b2b0b9e0534462883710da4ac457b8af5063656fc1fe8add0c9211f4028863f01ae192c57f406f80da31740ea803518062f7c5808bc90e7e2f5a01ac01d0446015c0ea8c5d00da14343938035085e0cac85291d122725c54c0794f32f9a3ccc2e791cd0bea14b45fe945121da01bc8ba835b06ae3e6403fc1a9233d01be876913901c205ac3898ceb0e220e340b791cb200a473c8848d5b05c224c201ac01d0446015c036850d0e4e00d4852837f2e2a5cbccb9819f2dc634a45184035803a075403682230a1a0f64860805103aa1c9c01a825d04be581c4a98afd00fe09b45fe8cf8806b0754036801d07b20b64111850d0e4e416cbcf8093006a05f4388870f0bea0a0406488730a9214b45fe83ad06ae1dbc1cb8e970af23f4c8338619034606b4110806f037e08047b7877087b31c9cb8a980f07b2014412f86672f3e483c0be87410bea137c2468d53026e134cb9743d9ae2a024c1dbd4511159024e393979f02fa17d42968b111af501b62868c5d03aa007402b87b10ec650445cb850d04ce01b409c80ad16260cac111831520e901b63b193510d3601b43e18b2d0c0e024c1cec8ab15d901b63b1835917be01b44558b6a86b31d8c26b819083ab0754200990a83ab075408ec7633251007600e876332520074afb876300ae143462e87b12822296c5498a8109ae2b2a010c2ad07d21c9435f832125621a8c448889b24aa1f6cc50880f28e60f14be084bd09821314224833f067a6104314401d823a100462e8057003a00840efca89155e2e0c528402180ae317408e8401003a0f942e592ff118249540108a5b15262a0419b95bc8043015c62e811d080200742e592ff118a) (ReplayFast.packedGroup 6 0x16ec4e9804b055a0fa420583c5269623241b2839b0c8d012e00e8c35179205bc60883f3049216cc87440478096005c02383210d460074393806701922a345458525112a37fc2c48a2b024e399c22e8121150e1ad491b83df030e071c25598dc819323444e982c3284a299a033c6bd18120532025c0170002625402580471782625400e8bc30b82019a023c04707d2102c1978184808f0ab435e83e92d2203cc3ec8649008d012e35e83f300960ab4b48840b01e65e543ec8649008e0562025d895009502ae0a281d680970c8400e872701560324612804b054a0b0c0c2830f0159012e19086a313521c2402540c98156019e2c487271bfe399c292814525724d6425387b71f02095c0318067015902ae00e85bb05de564a033c6bd07ca0aac161830932cd011e30092ae806b0fa42e180c8802f019c00b804701a600d4074940f1afa215443680ab01ae335419092b130ca37f435d8bb10c92544466840ab802e011c074940f2612217442a80d30b66019c2de87230c0e02ac5ac9301058a2cc2055c0470e46503c28d88550fbe00d41f99775015603eca128bb881570fcc19080aa81d3005c03380d3006a15240748c73164e1bbc1f983212fae31dc081813b1829040e3bc82e730522e2a074c01700ce034c01a80470a361c8c2a49223246e0f9407d836f02061c1c0748165162e5f5c4d481692f1e02b20b4d223162e0c8430382ab0d6e308a081c2fd01ad03a6033801701a600d402387230a36488c91b83e501f60dbc2a480e90206035c303816516625e3c26191df15e105962658529050504b635b8b308207005c023806701a600d491b87230a36488c1f280fb066e16f417e832104920ab40618a0905ce28e43ee87d90c920ea41d6881d0fe220fc90f871d195e0dac1e5857f2cda040cac2855a81d30cdc1b7851b0e4603a40968b5506420ab435b8c9a825b1c3444f8875025a5f5c17e412d81ae49dc59840fb96b2312c66a83370ef20ab417386070e0e2ee4324951119b21c34bfd87830fba1ffc3f793e72f0a10dc276403586a6152401a9237003a11fc9c2847924c217b407f866528823a1434580fb13e603bc1df830b2f9900d601a812d0a921bbc0b288d118290596b998b2706420ab435180470a9207445c5973518ee098c14a412d8c2e4f5c91c8b2707fe093a01ac047097e16cc6be940f10aa04b442c934b106e13544688c4b2d2a2ee4b9a8035193d04b63ef882d06a63c5c26e86730d721aec22e873116aa619c1f9860081a71d8ca088017008e019c3b1930506a61524069812d02ca503c42a885310b24e743ef87f126961d8c0bd86490e320ea40be8169162505f638382492eea28140d9417b86a652f46db8169ad2a0e720b2c017008e15240338353025a503c984885d0e46034c42a886d0d4e16cc30387630b7a0adc02c986508f64c0416286491aee0dd43268ae2825b1d8c9eb87430b6e0ffc202826700b2026c3d889c10015034e0c880d680cf019c00b80d30afe2454096872702ca300c1148763172e121c23d935128223dacb03867d0d061a142a293391ba655bc0d181270499059602382b317b6503c42a886d02c765945f1412d825a2c143b18b971ead04b6000811d16b1034e09680d282670fa40b1412d8446011c09689150e662f6a096c549023a04cc3b18229281e16cc09683e507fe21645808bc92696058e156933681a7011c06985b302c60474099caf505662f5a069c0470266503c984885d01a504ce2a4813302c724545ed4133823a1d8c0968a810c9a14347b0832b22a504b602c920481a7011c2de85fe819321fc307406780ce032446898013012005c02385492bee11d45828bcd0d460c8415680d317fe098c5f140d3891e083a064d801002e0324afb8bf88193019c1b786073002005c02395f724462c145e68321055a024635b8be280cf600400b95f71805011e00e804700ce600404895f717e5024600e922327ae1d8c6648b47197e30e4beb877905ce034c6624067808e007403380910ec633245a38c6b197e5f5c66280c91126224440e87db297a5dd4069c6492a222ea2064d965191d02ae3ef886d27ce19ccc7f409180ce00743b18087999200045f94067803a019c455823080cf011c00e992917e6007465f8b4706a60924664832100164ce49cc90f6808f1ac40238067010e4d443b18725003a2d1c63582ad1afa33241bd832117525cd4662821f097a323a043c617003a4f5c3b18b4705ae3322033c6b1003a5044bbd81ca808f011c468801d1872302c3b181390461011e00e93d711a21d8c61c4017802e011c2e3854911a2019c069824280cf2344a329385135219249978d9b118a2c244368889183d011e023801700ce152438585c708161d3446092d90a36502c12193d7246e1d1c00e938508f2498414f85ed010e11d438780ff0a8e5104345812d1d0a013407d80ef077e0c2c7b040878e8e152438585c708161d3446092d90a36502c1219237270a1924a3283e524aa23144368337313e36c4bb580871b3660141ea40878ce619243698b2c80cf005c3588a3107ca011c00b870b0b8e102c3a688c124aa019cc4f801d16862314436854910f21ac404882432b7e192495796ab1b6219ccc7f8325105a19e453f8923123e5384464880f129e2b9c71d8b410ca21eb40434091803a51949c28b410c92))) (q (ReplayFast.packedGroup 6 0x7d6009893483b7004c62441d7802632320eac013199507460098cc6839f004c66b41cd8026100a0e5c0131809070e0098a828383004c5f841bf80262c0a0d6c01318b106960098c78832b004c5c4419180262a8a0c3c01318d106160098bd882fb004c609417b80262c920bbc01315dd05be0098b4482d3004c59d416580262cba0b1c01314b905860098b1482b3004c5a9414f80262d5a09fc013197904ee0098acc825b004c5d7411d8026324a081c013187d03ee072938a81330264389828a80d301a41a7843107c613442698351005d02663899455115a0264235834b069a082c0c583b081331c4c7648013115a046408180fb1f261cac3898711021613f4a25811d0316066c090834b013104862868e96823b498cb7796bb0d06189a08cc0130ec9040e14e83b681f7004c3b2818d04121d5c0ca95890ae903ce0fe926681d3004c07981af01d213fc0978f9281e70ee40e640e981d203cc0e781db203503ce84781c3207503a68d2903f0382426a06ec34129765e84c01927c81ab116429a814e81a70d2cc0d40ab87a22cfa054c34908360e8204ed8e12571019e000805180260352025c2231385011e25e82f4803b00740238eb105963a8a023c2d1059e434a00ed0e522460b34766401780261d9406e4013802603cc00b80471672005c023801300b2012c5298223003a2ccc3b184871bf222aca5a83a9083e08bc13d8af88097004c00b8047312a2c2c59c80590ec619349eb94b515ca00fc1bd8af88027011c00b801d009601445998b39002648dc12185b3119a0274529840b312a2c2a009c01700a2011c1ff8b0b0096102c48a8af916721af400e8b330e9e230492a8db10cda0aa41f28b4f066e3c140ba817704b621b443c939d013a00fc461979114a6166c5728721084e4d0c59b870900ce035c38388e30c964b2c29080130c39019e23c8d351b1e047a028c04b008e007402880670e4e625458680d30b1237fc57d833507ce2ca42e586fd05322b9a048c325018d01460258067008e034c04892370b12488c2e087270a4a37fc2a0943d066a046c22e847901ae01445798b130e0e0dbc05480ab10d248aca348299049502a63f987ef273a48acad594691352018c12540518e4e37fc19a858907ca170420586fd01520f9412d939d0e4e37fc19a86fd01ae1624a1e845d06de51a446187f10156014456e40ab87ca1c1c1b483330c3502462e0804701222bd42c489d3160e166c14c8ae081231704023989501222c0458985890b3602a614c8aec812305842c480aa80cf012c023801d0e4e019c09f8a5501a637fc4e981710b9e2bec19a8b0d0f2a2d0a033c04b0e4e170403392370b12061cb9081a90a4a37fcca18e850ede0e3c4e0811880cf011c02580d30b12274ca1e845d00ce293c14d8a5a80cf10440338b13013a2c1a033c411117e215c909979107ce2bd2025c047002e2cf42c489d3162e012c1588af10532274c58b88950b12149400e8b4714be05cc11181b70b862c9c91b81c70346061c811404b81a62c142c4943d08ba274c58b87270a4a00745a3804b164e48dc0e3806714be061c204823b1d0d019e0698b0513a62c5c2c48525003a2d1ca1e845d00962c9ca0c80d70c0e2d641b7812d2f9a0146031995080972d643918d7d097e16cc1bd81b709ba2bc452f88292e6e018c5aa4047802e011c033804b0002034c65b404b802e011c03380fb00a214941f4801d0e4e162444a8dff287a046c19a845d0096300c66480c919aa5ccca0c81c718f603a425f85b31c7e654456c404b86421a8c2c4943d08ba0ab400e804b17e602a423c8bf90c0e0242054c6a317b612fc2d984dd105e22640b1404b8e4e37fc19a80c306421a8c2c4943d08ba225408d83e9055a1c9406480a902065ccc2c48525003a071c074804b32a22b1a025d951154a012c56a41038b1202ac17440a9803a0b5a028c0fb003a329c5f58cb700a202a417e877905ce5f5c5d086492a2232ca028ccb70d460ab4392803f097e16cc0288c8881f7007407d8ca7185e0ffc9118cb7007e000419085b317d60fcc99d40fb803a034c29287270b1222546ff943d02360cd422e89d3179a30e462583f30d460c840648c412e6650640e38c1501d212fc2d989a909ba1aec417889931fd034e097889480cf005c03380d301e71d8c5cb858906f9034e3b193d7260a0acc6154067802e1d8c1149351023a19f43ad80670f02061a033c7630b6e10149eb82b306b22f9a025c4bf043d011e48a8047002e1d1c00e804b17ce328c37d83f300ce30ac1ff9895244617c437785b3237d019e205989f26962324b958c8480971d1c00e8727112a37fc2c4811b066a50f422e804b07ca0ffc0d4806708f203a41ea80d3040a102c5f78e0717ad034e61a8bc918221704997892d01a503a611b850d1d09034e2d986af097e170439086090d864cbc46288c1105a220c96c82c728161b8c1b5406787fe0f942c4943d08ba1c9c6ff8335112a046c0338bc902de032612487071b2d019e44a81ad07ca1624a1e845d0e4e37fc19a81270a4a1d1c156840b078a20049a5939d1192019c35a816506960b241bc80c90dfa4c1c35c84e5057a2dac6578bac819300742dd82ef057d019e2c4943d03ae088447d8145030d012e2c4943d0e4e37fc19a85250e8e5ccc91b8a3103ae2bf4110867d11f6) (q (ReplayFast.packedGroup 6 0x369c10e80990a1a1b6a11fc15d001a29345178a4b066e1c140658a5b0d3e51140b8835c841705740068a4d0a5a1794c5488a9282629245258a4f02bf101ca5f400d89fa003439485272d920454380400d82ba02d402881cd0446032c3ab815f0812423cb8a815d00a2073439480cb234616e4cb9809906ba448c676818b0336003412c415f8b76032c6d3817d24c6062c10583bb162505760c6841f00d1042672380239652247c49180cb16861a7c35f815d004633cc68088b11a4a22dc457857f0876039c1128443064621b490f8c4704e619242528b0d30764a1c57d87a329c25acc6f6402382122ca45a186bf0196057c13980011efa26346a18b0d15f619d4b92823f15ce22dc324978f10da4e145a0802301ad05760848b290b8a2634599410982ba2bec38281091176203c457921f14aa088c39480cb1686368457386d108525fcc7be83b911ce1c0458681cd066a01d4204908f078a0ea4b8a853f32e60aa438e84b3061a5b5c8cf43b98dfe37fc2f7415d945e05745738dcf2fe615bc2f7415d968619d41398b0c8213032ccd18b4281970ee408483f507ee057457d85b516020f0c5828b651a4e05c41f280cb11cd0f262dc833281c7236407143c384e604221dfd8df07bd0ee671e810882bb04241f282c082571cac095815c876f12a48e84109867e0fdc1f58108876716d496c8773328212421d0c64907410ec638687b4874357c4a04439d937223041f79517268a49621cbc35b06fa08c4195800b00d60e5c7b042518b6a09421cdc2b1082a1b243a54389a5b21dcc0924387800229e21bbcc35066e2fba13ec6cd242e1c4432042738156537c724818904e614c206cc41f298e53143af83871bb2067c0c4818d065603641be823104fa16d48638b7923b50d163af89d3070d02ae0558287030206344e985ee850f107c27f40ab8156107c19587292f8e0ddcc0b819f0312060406c85af077e0a1c17e8d850b6a170c47940ab883e0cac1a283890ebe5f1c1bb98170e260f940cf81890302036405583be8713274c1c440ab850e0bf46c285b501550e2603d8345070e02642f7438792ee53121b3c00105450a4e2e482230d5616e473542718e0a1c0c5e24233915228bc2fa417d982207f460a817d0d3e08cc02b8c0b25ba301a119ca8703fa30540be8001177a1c142e78d91028633f20fecc11000208cc605817d0d3e2ef4aa188b710da07f4543989930ca02b20fec17d177a550c45d880f0466302c0fe8649067e088c6d080ad315201640f74233800205f42da8993132e2ef4aa188b7115e22e441b886d26121dd40918c0683fb550c45b886d188e301a0f7c71d01321c5a0ead45508e204da078d5bb0205021e0438b4701e20d4c0cbc11900a103c60ea83f501e222dc43687df0d5a1c140cb8ba92eea3d2465f824119920c5c32488e70c5601ec29b871d158e0ea4ae04197ae520f941fd8bf3168e059c66281d50e0a332419086bb032d059e15d92f51ba9044e12483f5055a5e14774836681e3497c0ea407f831214c2014c1fd07ca00a40b3823303de01fc29e80f101f213d438980f7025e09c4137811284e30ccc1fa83f302f507f60148167046607bc03f853d01e203e427a81a92366046402c81fc846700a40cd822b06ba17ba03fc02902ce1c4c29e80f701e203e46828233087a10dc13880f902321d5c03f4271805214f407880f907ae07bc137c3b300b2041a0f7c19b2d91059e097853900b7239c028403ba1fe39b2014c1a703525ba40f7853d025e163401980290e261c3c01d80591c8e02cc083805b070e36f427a9311074a09bc138829306de18aca7f8ecb1ee207f419d837f062a341202dc1ef2dd2016c1d28dbf09f100ee08c802982ce04bc29c819b035200a41c485ab0b1a5ba401d800b00a210841be835b1ec201ac6c283978e0a48ea1c4c1a9025e00a400385ed05820cfa014d6e9005201420fecc670b6a06920f7c1a92dd207f40f781190eaa61ca1c3c4f507ae319c0d285b5022507be0f7812f00a107beb7481ef25e50dfe5a185b5029d0df617e862286f71c6c2b8871686f3076c60f8c2b186a1c0c3528c1c86e30ab41f483ca86df07440d282370452259c0e7401b8e561db400d42a78dce0c9204cc0990e2656b2009c013054d055e009815682a7004c0a9436580261f3a1adc01308ed0d6600988d680bb004c02e4357802635c21a8c0131ad50d3e009937c82bf004c0af434780260d1a19fc0131f2508e600982388677004c1e7410f8026043a16ec01305b90ce600985a88667004c239432f80260e1a192c013139d0c6e0098d18861f004cbf2430980265faa17ec01327ed0bd600993da85d3004c9f242e7802623f2170c01311f10b5e009898285ab004c4c342d18026256a165c013174d0b1e0098bb48587004c5b642bd80262aea15bc013173d0ad60098c208567004c64342a580262ac2151c01317c10a6e0098a70852b004c616429180262f2a141c01313690a0600989b084ff004c562427b802630da136c0131949099e0098cc284c7004c600425f80262b6a12dc0131529095e0098ad2849f004c64c424d80262b5a125c0131729091e0098bba8487004c658423b8026313211bc013196908be0098cd28453004c64e422180262eda107c013194108260098c7c840f004c66d420580262d6a100c0131271) (ReplayFast.packedGroup 6 0x1c44389909d01260a3c740404380820154022806d076a03a46c38e9320da3f2c01880e50086001c388871301324274049810b051e05442528f8f00fe536c3c5854f2136028c75380b92d560e9a051c0a3342a3c047b3901a81d301b41da80e7867e01feb0b807f09fd02e61b9834b067e3bbc75340a383ba3b1a040c08f04bd010603683b500da01140208433036a01546bf833f2c2e06040c48d0b0146239a02ec00d02c50106036804500aa41b402e80071d261c44389909d0126129404080411e0207fc0da4041851e039401880411d8e0b8c50c8321059a1e5c82b88170efe196c7b686170db1020602a804520da001c0368711213a361c04c805d1a160e541c79063010202e40da82df212619145b38631060e29b202ec0071b0e06ec04c89611a16426c074838f03c602e45b38f0080ab011421d8435000e01b438997090125011602a805d0882001c03680450e264682022c06d0276015402e8441008a3b34018800701ce056c38891a7051e12940c88321003a542430b960683230a3c073803110ca1e2c252815b088203ecd0a85fb011240ec8cf91a52eb23caa022c045008644141ca8ffc80bb0154891813b04460174988833e80bb032c02e81c282770ed4036405580da3a54837908f076a42bc38890ad051e1c4c853809901ca0b3c02a8d891b1a032c100833f037e05bcb0b8eef20b20d7c1aa83611eca04ec7e681910a4a07620c8d3112f4104ee018815125a2536c2a986f2822f067c00340c987e23962055c0cb000d023e08b808f061e0324436824d05361b04c7f81910d661f7c0b183170c92189c120836301560c9208bc08f061e0324436824d05361b0409d869d0dad0326400808f05360934139825b00025a540e1408f84e6096c392824d01920644bf985bb08521ca417082e7011e1524c548009077609fc197823303860d1c12b84bf066e182416287f310aa218ca058603047e17fc37186e90a460894068865109010346a6d96f707560da2047c8ab049a0324bf9842900b2023c28685ef01320a2c348408f849a016415e88ab01920644214873304fe08cc0478ec904ae5e843d040c981a20af4139825b0e525fcc2148009068e070c19b87292fe610a400481c31156093400185251bfe150473381930236117409d80c902c50346068827f0a4e034413f8163022e096c9288171049a08cc0de889124aa28bc1b883370385045e08b947481a316442a48cde80d30634034408f988619240f7406f8196668a00fc2330bea007c15e8abd0e3e1a7c20c92dd156a519c01f850d0b72395416287c8803f08cc03786df0dc2023ca3380d10e0a007c0008a84803f007c0008a7681a3171435f82a4811f01bc119808f04be09fc2618c0f2ba20cbc12b800103861c1ca32813a811f01bc36e82330e061c14047800114f62a149148a76811f1a7c04792bf158e2b3c1d9938511223d4a047c69f118a230443683b3188e56ec55f406f846609640378df3158e658c46087730002034453d406f85d2171435f82e705c2097c13f99630e16146c26188c51182144c41b85090a0a0004047848303860464734889f066e01ba12cc23328ce143412c42a584be0644cb186a1097a65fc462888304ae20dc43692950a0a1b4c14d847d1e6d09662e28119240108ce1528233155e0afc5538387156609642fa89db28ce16e454c438783be0e1c1d0c52711cd0e1e152823301962abccd188af26120afc55381df155217bc2da92a52c790afe557823303be0a9415f83870bca519c98a8a9914ca16e45e34387955e2acc35e82bf054a2abc34f823303be1624ad081ef07422a6215fc1df04e609665578233054a2aa42da98d9115e48ac0ef8ab3057e349c6e18171080a13fa119caaf070e0a920efca89054a077c5328675155d077e0ef8ab304b20a9421497f3115617bc5578527013208cc7be871d14f2192438283b9155a649490787a108a25e842a143b9854a67d4528425983be2acc39482a501962a2429283b9080a101c53289492bf25fcc53c8aa90b761c1419b85b5024a1cdc9a588b7115e4c24a4c83c114562abc34f83bb155a182435d8daf153234d412c85e315550eee45582790ae61e821dcc1df15662a2439483b9054a1c1419b83c307762aa21e1c2a50bca519cb648a9902e216e4a2143bb854a0cdc38285b508d229421dcc94914f10e1e382838682bb032c1c48d50823f046438d400d82ba0684006811e86470fec00341a182ba032c11183230b6a170c0d0432382ba09640658087064623043b98b4300022b2457d4323829a2d0a186c8bb1192496212cc15d0212032c105c5c30b6a088c0d0c38910be180a092c859117604920aec20b149e068452980cb04b24f3c06b938528ca192452c8a51247a4e440ae4259915e4c240ae8a50847f089c301415d8342294c0ae8a5f021216d4c99420b8342294c0ae8a5f0212032c5b141a1841652b43558a4f02ba297c394852508f206845158e768417296c0ae8a5f0212233c46580cb0b6a1ce445b88af117220dc43693090eea048c52841a182ba068452f415d94a21d1c065811f1b3e295208fc11900b71cac2938d0900b5042601181090a4e0034105815d149a28bc028823f080a101c524825924a2026452d811f00b2350c09b4259801a082c529823f080a29442e2815d145e01440e680cb149e)))) (q (q (ReplayFast.packedGroup 6 0x2740ed84c30a361c8c394802f021614acb86402f84c60cdc0a782ad005e6024117870700d500de012809d03b60884203803704c60f9cb4a921f1012028c10e82fd0891028e0188207004a08a4110809d03b600dc13196951006215c11b940f034a0f9c158840709861c8c39482dd021602c41a580a2816308840ed82632d2a2004114805f01fe08bc9ad814e814700c4103822904421b2c21582fd2ff100de018820704520884365809d03b60ac4203842b046e16f428d8729068228bcad4951b0262098403481cf258209dc01b82fd05da1f9496c940f034a04bcc46804e813b00c41398206804b00c4103824d004a05cc14381da804b093411182370b7a146c018820704e600940ed826308120cdc1f383cd1016112404e81cd2075027621482fc804b0ed40188207145e0934111827303b610240a78a41044210a4012901c8127537c00b40858266053a018c2370e1608a42ee80310d8e1d44049822101060214ae7409385b21d1c00b40318e8e102c0184089868234241da85191e120e8a042c4bd0986069493181d0810708dc23e8485241e073a03ec6c7046e177438584110ea223143f394cf029d01ae303977280d31214362856280b71d1c065808080ab149447d8589329d011625f84c318b500b66b18623005a01146b1806a805b358c02d82171ac600b403485b506f900b66b1804500b600b402a94b500fa1d7c2dd806923e212141148bdf019609cc0928c1f26965a4a034c055296a358c02883a1046100b690b9683092e125401680832a96189467740558eba1a3402a92f51ac6485c39480511a120d0472583b52a3614e46e8989733bd01566b180d9242e01142d6805900fa016c0348089081a021402a91c8811308cc2038264810b1d7402d807d008a016490b85ad00d262d4345840d239212141988bdf044601d485783a92e2a5c9c1444069983e2a4c242806880fb485c022807d00b2016c6b1832b00160c545a8407da96a09cc028407183f653ca034c40d2391016e0348d63008a016c02c875f0b76485c38b864900da143c575406d9ad23d7491e40699ac601a4056804500b601643ae86b90ebe485c5c8806d296a2d82036c05928b21c34304824b0d3e1ca419b97250e0a391445b838110f22e3c31985e918be152a034c069008a016c02c875d0d721a343af85bb1ac6485c036869f00e22e3c2da94590da622443b9838911d60f9493f8b6080e3516434f8c471126224495483b307d901b6163824b0596130ca2c8d6880d30634a62405b9ac6485c5d98b9300da016c03480ac80db08845d285b5039253043fd405b9ac61d745c992171766121411080450cfa1d7c2f48a6f1bae0a4c8e4920d170d01166b1834500b602b4022875f0bd61d1c0368081056a0ca405e94f31e8a02cc1bd406d9ac61d743af85eb310e0d14022805b00e21ae42dd869f00da0e1c54684c3076620cc7be809c80e32a4c0ed8c35065216d4a79893c80b7621c3af85eb0b76358c3a3805b00da02041c38a6f158616d43768a5a80b7016c036c0450ebe17ac6b1832929e6074c0cd889480b7016cc43875f0bd6358c3a380810cea29a202dcd630ebe16ec2f5834500da01c40b9805b0612088c82490af0052045a038c74701020e1c1a383590d3e16d41c487390b2a20cc42f8891115e234c984812280db0114ad4405b8d3e16d403840458ebe17ac39487f6808715249208634806301b4a6f81da801f003c01890af087e45ecbbb803107ca06e40978028806300a400783e5033a066c76b8f9d04aa00c40f881ed03d60b948ee8f392012126406083b7239100c61f2800f0052066c07b92671a924c3c1c1402987ca039a007c00f00860f941fc90af2ac24742007c00b00523b5c167804307ca0fe4857800f23ae05ac0dd822b0062477402281f303da4024824854f02a225045058cf4808b3ce430a88050a0633bc8e891c90952341a018c1bb1dae00c400791d702d6002c0f881fb03ee412431e8f391b0240244028151063233bc07d84991a0d00a602183e507f242bc00791d702d608440dd81a723b617dc8ee81f70051010e0c7917a8077338c3c8813480534024b368f9c801f003c07c84b50109003e2c480890e2605b4116807d00b6003c0148715008a0ea401d8ec5076a19141c6804280775bb401d85a102da4d3c051809323a2404400f85f503c24802051c0291d79024e1ea800b043a17d4179823306a2327c20880cb2789016e2c487130112011402d98b4801f1c4c0228d630b1200a4389816d01124d3c022800f045a5bb403e819f02aa13fc2fa85a103a6077c76282f2801f0ed4389800f2e520cfa044c7130e2a4efc115808480ff0d3c056840f047501b6103840f044101562428228808b1c4c022838b115a162407c822b0bde09bc9004045808a1c4c007858900520e4c0d58715145a05b410e80f3045a067c02a82a1053a002cb64826f1e9a40647d789911dc602240708ea880ab10141d4804d1ae612d425880b105e60e4421591e30c8a316c9e28c54808b0ed438983e507160cfc2c494c72e52010e45683968027004c1f3817c808301540218041008a01b40d7807f0866002c7e38f5f0e221c4c83e8093094a02e4051810120f502e6388907d076a49cc14296ab20bd028e05180db2eae03f2051cfc70f363d7a03fce9320da3f2c7b180e5000e) (q (ReplayFast.packedGroup 6 0x312c293872b00c2335402f8d091805017e00780cb279e22bc90f8ad90812017ca70406195b2102400780cb004a31ec3558e1b18061c1419b944500bf05c4748402f801e149c395802f152626946848a80805f003c06585e1263a23043b993cf00aa00bc931802502e2184c61e4055801e032c293872b0d561cd43828d0906ba052c5e4402f801e1e346088e99005d014e0c68e90809b2f5c0128bf4808f003c1398527145e013454081df0e0a1714023850d154216e4a24857f09e5011e0078a93066e1c140239262809b003c06582730a4e28bc2e4804d1792088c6d3870503fa009461e93cf116a22b419a82970211013611185c9003b09cc2938a2f00a2102400780cb0a4e28bc04c88ad06ba0cd40b88115078e1d5c401921f0f8220240f2844902620c4c1d28109039a5aac847819d0039011e0b880c9001900de012949c8067032c007402f801a003a015c00f295a1c14019802f005500ce39a800e805722bc90f9309116e003ca5683370e0a00cc1568e59006e32ec66a8b1b1596324467082f1005632a201bc2ad116a1fc445b87df066e1c14124832d0d520daccbe80531a3e5572019c8af243e4c2400794ad01ae2d0c1bf8b591636296c5968ce1147a2ce4015d85b005500be00794ad006600bc5a192dd165900ce0078cbb25ba3242017c00f0e0a0cdc72c82ad116a1fc445b88790fbe092419686a906d6285431b8d2103d232b2015c00f12b22bb41968bac804b4e14012802b24c20a7c017847901fe1a2c266854709721c3c01980b709ea36b417b80ef037206c418580370302073201bc5ef0eb60e5a017c02501be041c00780cb005e49849c2829f00563a8406f9465004a192401b8b4316a22cb459c884325ea296a01bc02f24c200ac9c28c7101be51940128649001e00dc5f38bef17f62f7c26188430c1248f43628a8110ea0604bd78a4516d500de00786ad005e49849c2802b2d5631c406f9465023600941208705006e0ea476a836c806f003c38286ad0e5a192438080370a3221d4460804d0f7a011a026c00f190a572c6514047801e011c64f86f5192d011e91e92bf19b100de38295ec805f51940158025270a19240078d93005e26a45e48c2b1626307c91e87050fd500be06f9465023600ac01293850c924984120800f0e3e00bc35682ad006e2f9c5f78bfb17be1824362923d09864b9a01bc6ad023649841208705066e3b6a017c00f16022d445968b390e0a0cdc1b5936d247900ae9308253270a0a7c23c86b3005656742a3852b0972017c98984fb01ea01e4026402ba4c2094c094805f01fd009629286b324c24e1423c846f053e12e42c5804d016e13ec34084cf09960b22007c02f049a003c0ed802b03a200dc10380250442104c11440258852009201bc02b03a2003c0ed802f049a00dcbc8402f804a10ac0128427002d009600781db00560744012802f008e0154126840902e6088c80e903b0352225202ac055004a162429280250bd605142bb4055808e003c0ed8025040e046420580070b1214940e38e8e808f003c0ed803787d2053a017c025006e0934030802f008e17acbb48054805f00dc126806102e2003c0ed802f0056074401280690bd6081c0e2822880d346940cf85891d0d018600781db004a102c203820730b6088201bc00f03b600942048223006e14942c48895290a066c2758262806f2f94012400f84e6003c131806102e200dc1268223040e0464208814f07e6001c0cf94a6801f018401b824d0e5a00941fd834300d2081c08c8411000e003c2928b11244d01a61a18a63004901861398092806f646c0124031a9be0df2017c02b03a216fc114402b805e00ac12685cd045100be015824d004a00bc1038229006e05c44548263082251ec460925529c200c2023c119001d00de0128229005e00ac12680372b36069410394df008e088201bc02f0056251c0178207004a08a436381a5005609340ed8417006e231441b93e101761434395811923a2352c1cc8dfe806f08541034031831a076a017c4fd004900ae0868025804a05c411b8229005e081c2ee802b1d9e0742015c02b031a0092017c273005708a40128171046e076c015802f03a21744261960b10aa214c42c88572696231c0188207085600dc131833707ce5a541e5822105525cfc36897f30a16080c3d081ce806f10ac0128237145e3c9c0e78bd1258100c638586c708161d42017c183004900ae0ed824d045208dc01581d10986136442c934b010900ae01782210452020c11b824d0bbe076c0128223006217d408c91f300565e3c24b4031881208dc2ef802502e222ac21497f301321694517826329c2200440188790f82079409887a109d23c2c0e7402f83b6093411482370bbe00940b8807d040e079c0e882230ffa02d419f4025804a0d740e840258062081c012842b005a00c41038025045210ac11b85bd0a361ca401b802f2b52546c030813104c201a40e7402f8b22027401882070856028c017836f0a1a09e413e81cd0db500be06780a30062081cbf9809d03b608a4261842b046e146c391802f041a1e8403581ce805f00c410386d112ba08a42158213027a050401781cf04f2483c2aa83070622512c34284f6805f08dc38686c5005d028e01882072fe6164421581f703f61e840e7836f015e01ae018820704521b1411b870d12ba) (ReplayFast.packedGroup 6 0x9cc517834b069a0cfc1ae8ec90516062c0cd83df0241002600782731efa00d436884292fe6008c2f78009007a04e4148817d08de0cfc0b081cd04ba011cb8f8102807b1ca401a97f3003617bc6ff8335018605bc00d8729006a5fcc2f78dff066a030c3688429044610241a685250012008c0b981b702f609cc21486d11efa15041ef833f039a011c01e80a1018a467a01ac27300360c2404280350496088c05f8366806b09cc042803504460004041403585fa09cc04285d9044600d400081bf07ce21fc986408584f60ad4056831d0e765224336883b0eee523a004c5ef0e5228bc0048a011c6e52d2041c357059636cc0e040818e0a513203ec1270ac101e635f883710da515a03ac6bf2fc20dd4335864933061412035c15126aa12742a8939280d3032c67e40658582043a021c6bd29be106c0b38349008622240ac403b80060462005c0510642143c139800b2412106c1a494df251a06340d1819f0036019415097b91396338c01d96850a81019600d839f05f217cc4e540638232019a02ed2cf260d012660c8675171d007e0be86751701006e007801b13a6006c139801e80370174024801b007229d4aa188b710da1a7c19097e104650186402992280bf0894063404980ba00e4024805b877a065a024c049001d015600081cc809300041de801b1efa0c8406581cd008e44b489585fd22524d5c8364047a41227049a78e968037012402383bd039a006a023ce1b008d006e02483bd008e1cac047808100aa070c45483b50682342409594b3074614cc93e824101a604dc00d840501aa0374217825706060c0417f92e90d320294462869b014e1f7c1538da902c5015602483bd06a60d1c003808f02310126024825a809b624400b40498742011e0078081008e01342058048809b058c13f80810466313cb95404993a6096a023c08f003e003a01cc001001d00de34f85bf195900ce2e68508805f032c128402b85b2085a011c2b90045009e21483ba804b032c6794023804e62ba00ec5c32601003e00780330046082c00e4023804600944c6802300560ed408c93dc80570094011991b032d009600e85911bba003c00e85b500461494019812526960094202815d15b2107c51784290e910096007801d07120afc6cf8ad9106604949a585b50a4a16445178a810e0a524445b88af105a4c2424886e90de209cc549969514de0eec568805f0d8a044455093e10d564882011c01d001e008c55c85bd0b6a00bc549802515b203ac1f88a5a804b008c55c802f1526003c00e85b50b7a146c2c8872900b62d8c092838915424d2c41e802515961c0cca58e05115e19e4984859d006e1bac3868cff078a2b44537840503f200ac5404037803a05d4007851b1542009456586a50c0e23c447a8e45141a2a0419a833d025e0ed41c285d5048249e44098e4d2e0e0222017c0231572003c00e85b50b7a09cc0178ad8804700dc1398022806f008c00e8591020e003c2da803713fa27e46428c2b0196124c09287f500721aaca6a99191b4e572c45b857f044a089c28c86e30a4620b4b9e974108ba0344a4b8be68073003c00e80cb0b2200fc0128ca90d4a572c28c802b145e2f9a01bc023003a164400780cb16c600dc1bc81fd004a30f201bc01d0046003c0658b63006e10ac62b8025003a16440158bdf025e0baa01bc00f003a032c3e98ce10e061ab401b80d6805f032c0754023823200742c886fb001e16d473e401d803a008c08684fd0072274c454802f0092312c0078119008e01d2024c00f29fe104408c82230b9e0c344078447008f0ea49ee402f801e22a4a7f8c03179200bc4e48639115e0154026403991522a0401c8ad913a6003c549878d073a172c0ef4039801e22a454085e52fe609cca338a6f1526057c550402f8b9e300a011c01d001e032c4e98c35005e008c4c68cc8805f00744e98c35158610242928069118200bc5178cc928f6322a017c01d13a630d400780cb17de0ddc3828061115e487c16d8b428047011c457922b07362e940318cc133b2322a00ec01d1946003c0658047116a22bc41f922b004630d4473851904e6332437d870b0092624c01c8ba480470074017800f019605c40328bef0e0a0cdc0358e590045019600e83b500ca51f461a4065803a003c065802f02e2011c45d880f11721dd4457921f30222e9403580653062080c6e7406b801e332437d861280c305e4007402f801e0074065802f04e630d402380610ee6007400780cb008e22bc90f880b10be0192034c00f1d322d0a032c01d1586088c65185c9001e032c5088a150812111c224806b00f201a40324079803a003c18f81a080d7160430240698e5205241d68cf917de373c6c24065851a1df414687ed0ff20ebc15682b1064d018645b87e7116a00bc651842b1916041c1398c3500c214a47938cc10d9a5e3c0668ba504c21b2c15884071b0a0bb2030cc35191622dc416800f019628bc5f7870500be319c35585b9097a4854a24405f89aa0094015402f801e032c66481190df6011c457922b243e01940178c34808f003c9e7964119760094633402fa9be08c200ec00f005e032c0238ab9003a498c01f85b929aa22e43ba8a91190900760b880471572003c111818d185609a465b8c850b9a0072023c1830a4e003c9318c3b02321434a23803e805f015c0238053005e))) (q (ReplayFast.packedGroup 6 0xbdc25780768067032c34f8321021216d4656843b234500460118025005e000c00280130002008c065912b00221a5c0198035819644b2019c2730d3e16d407f804902121afcbf0973b1122586432f82708023032c89480ab0ea616ec394869f03761394511912500823abc250821d00e221dc0fb88b1012a449c7f1801100d500be001802301966174960892b004a44bc69285f7225500a600180230196616c2f58029080a4b040179129004b009411a402f828a6432014c5eb30b6000c01180cb004a650c73f823501d9000e00180aa800b1354286800104e6032c002985d00520c840e6832b225100a6002985d0d3e032c2dc8739116e21b4c32802300520bbc5cc4029800a617434f80cb0b721ce445b886d30ca20dc4168273004606ec01782ef00510016065869f0b721ce445c87750b76180c112821d1a0217ac45b886d30ca1f7c41684d50a1a000413980230e3e06ec01980ab000a1d5c162919f0db600a421d871131fe37f489486730ce21aec25282a109c25ee479695110c2a24145ee824513e900ce1398054805f4844402830480531a7c06585b90e7222dc436986500922d8c5c64023800201ec02880230231009e394895d0332013c38040258b6a000401281cd067e0064195869f225a2b8c10d8ce127fe0f4c4c6801a804b01ec13981190b2216d44e980e2803b002400980250a1a00cc01785e9003e16ec350801d006a0b2c01c8027006e01e442a401d80260094286802f0bd2007400f85bb0d4200a201cc2b7281e0b2a01bc2b712ce0b1a014c407005100d600980250a1a00cc01785e9003e16ec0dd8139006a004c35098050c9254442f481bd02de05a44b38158806b0b643508891111e4b64415883107fa0c1423e920f006a090c1368f5b00c100d6a0788b304cd00ce01785e90d420acc15a81d7281e215442c873310da4d2cc32800104960a8c01986730d7636c4127843b0b0500ce9588164805f10ac3b097f325821ae4017824f1c8e0ad412582b10e4a1a8400f8351043d00be960802f052a26a4723896704f500be25e92c10d4200bc15b82430c12477a017d2c10b8a39548e6802f058e391c4b382ca805f1c9425e86a10562141c33d8839060900a68ef8e5b1c5e1d5c72a401d803a06ca012c98d0011007e25e84bf03ad0076141828104f6054c2d982ae8027009400e82090012003c012801d0412007c01f85eb2f6e05f4c2d8195063a1b04000818500260cdc05f8219012d007e012801d0412003c139801f035a00a42f481870002004c0be802f062605ec0e68339055a001435b402f803a0094104800f04e60004009850d039a026c8944029803a0094104801f035a1714286827302fa61740ca84070856473200fc025003a0024104401d805205f400e818d29be007c012803317b61c145c58b27009600ba019c02902fa00740c6801f019600941fd834330ae526c43d8065164e271cc25840505520b4ca7b401d803e0094087801c805f00bc00d401d803e009401988b90eea31ac017801d003500be00f8025005205f4946835a805300a400d802f003e009402b8c6b021e00cc4579309008a2232019c01f004a032c4e38738805f00fc012801f0052006c086810f01961624292948517b65244457921f2d2a0a645c54029877a007c0a18033004a00bc63581bb1d2205c4007801f004a1a7c00080288067007c012802f18d6007c2c4945503de027c045811e805302045ed401f801e0024139817d0d3e032c014801f30b6626401f8c510b6a146c2de9463024a22d43f087f5269600cc0008bce80671c7c38283372ff63154b9a8c5302262c62014ce47005200d403788b90eea22bc90f9309116a1fc445b886d106e06ec139817d00021afc34f80cb0066243cb4a8337170a0cec01b84c30b7e526411f805e806b09cc0be8705000200ce5af83c90b3100a634f80cb313200a437187050002572c5e9402980de22dc436869f01365f82012c00f006600d400d8029004a00e420880290196173c67e403980020bea012c0250072104400d4039804a1014019818109fd0096012801b006600d601a928d065500d63a3811904d5009600080330e8e06ec01285170b7600d42c48052806b00a435e80350e0a2bd4065809b00ba64fc4b8403580d200a2012c029006a51a44608773004a00040149543066500d60dd803333b60412019c17d081600e4014817d007a0e740198035007e011c0398bd2808f14b43958a2b0b1207541ae4033807a00d401f817d008e22a401480cb061a4d2ccb788c10ee64f3c0198da4808f00a40be839d17aa032c18693cf269665dc457403d8b7600d401f85cf05de006a01ac5c702fa00a4385874d11823a6401a8341115a01cc58e4035805205f41ce870b0e9a230474c8af4806716d463140298e8e005c3a38119007200a400d928d00a100a60078039044610440a688c9101e00cc0be809b083600a42244033801e173c0dd86bd007206141de833707ce3c140b8835d063500b606581cb07e60812013c7530eb200b200cc119000d002601180390012003c00d81a1047a06840658273003600cc05697f30bde009c00c8bbf1786088c2da8034803326a435d8018806709cc0198705009500ce0198bbe806b1a7c2e688b080671cec33586690cda0c7405e981d322a00ca004c0090047003c7be88ad0a4e) (q (ReplayFast.packedGroup 5 0x1c3a3804d00160014000816f001a16240b4800300760df2001c57f000e1c2c001801b0d7a5eb4461883f0bb64c8c098851b1192203c2088e2d11824b64462886d10f200241a48001000a07d410082bb1baa106ca6f8043015205640a381710ca20ea438986531dae168c4b8808d01f5003600680010012000c00d800708221d1c08c80170062106c0cf8e8e801b001c00587470031002e0008009000e1d1c1f29729002d00160008009000e1d1c08c801733160c8c00240018006001c00680cb0e8e000408c80048013001c3a38062800f00040018009032e000c139800701960464002800c800f09cc08c8205005a001600580068007000c002801304e6007400884bb1efa03fc6a180210239001600280138232019c0018024800b0014000800304e600747238011097608e426180ff038204fcbeb816e800b001425d80031cbe007c00980ff002a0474011820f1efa350c010c165000609cc15a800105461de4010824a8047000c00082a30976397c3a382f50046009415a4015800a12ec72f80030986005404382f5004d005600180050976397c26180010382007c009866b04e609ec39e82cb131a05fc00a973e804f000400184bb1cbe07043a3802304f600960c08092804719c433c833707ce102c70683c4802b1b3c01d8d43019a09d403e83de800b00140088119251a019a002c00300220d9400280010376091c12582c300f6008c16883e7066e01fc00a82b7021a0b2cb9585d7038a231446088c9106e21b492a880f078a19b4bf087ad0121005601198e502ed0046002898d00b2000c139801d1c8e350c0088015004305fc01340158496055c15b82c700da0ec43249385025900460018273003a00144c680591a860004a32978f025a092c16180230d7e112c0bb4005800a26340084005802200140018273003a391c02c8021000609cc00e842b0029008615a82951352054c38687b501e235a200ac0010006101c00a82a305aa0b5c01081be802b101c158831d0d8200041f396951b665fe410e834b069a07341df4005800a004616c8003002d001618e8001000609cc00e8e4700b21b34c3985bb28ca350c0668261000a0ad413d81030c0e1a7435b82ab02c1001618e82b1080e00543f287e90eee495441c889b1b6201d4151400380020014001801100464a340018196804701ec0564011823200aa002c00100b6000e0008273039a000c065800510a23a5c11599732fa60a8438e4005800602ac01180cb0d3e00a400284050eae10b4012912f22562e642fd97da800b00a400180ab000a004c065802f0b761d4c00880331bbe44a489580350bfa350c836950f03f6) (ReplayFast.packedGroup 0 0x780010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39792 : (runProg 6 (evenMask 217) (s39792,get4 s39792 0) p39792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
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
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h40 h48 h64 h78 h86 h91 h96 h103 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39792 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R Z7253 u110 110),(R u1 Z4 1)⟩,⟨Z743,Z4614,(R (R Z7841 u40 40) u64 64),Z743⟩,⟨(R u78 Z1545 78),(R Z5413 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6512 u40 40),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3799,Z7434,(R u68 Z172 68)⟩,⟨(R u4 Z976 4),(R Z4948 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1771,(R Z5719 u103 103),Z1771,Z1771⟩,⟨(R u117 Z2739 117),Z6746,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4118,(R Z7577 u64 64),(R u1 Z389 1)⟩,⟨Z1172,(R (R Z5084 u86 86) u120 120),Z1172,Z1172⟩,⟨Z1992,Z6022,Z1992,Z1992⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6936,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4300 u120 120),(R Z7711 u64 64),(R u78 Z628 78)⟩,⟨(R Z1336 u122 122),(R Z5247 u103 103),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2247 48),Z6306,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3355,Z7116,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7303 u110 110),(R u65 Z26 65)⟩,⟨(R u32 Z766 32),Z4674,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1593,(R Z5540 u103 103),Z1593,Z1593⟩,⟨Z2599,(R Z6554 u110 110),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z218 65),Z3837,Z7453,(R u65 Z218 65)⟩,⟨(R u68 Z1013 68),(R Z4998 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5752 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),Z6794,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4158 u86 86),(R Z7642 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1197 32),(R Z5133 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2100 57),Z6082,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4388,Z7736,(R u78 Z683 78)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5284,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2320,(R Z6346 u64 64),Z2320,Z2320⟩,⟨Z3415,(R Z7152 u40 40),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R Z7361 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z864,(R Z4718 u120 120),Z864,Z864⟩,⟨(R u32 Z1620 32),Z5576,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2661 u123 123),(R Z6626 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z303,Z3882,(R (R Z7478 u40 40) u64 64),Z303⟩,⟨(R u117 Z1069 117),Z5031,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1883 53),(R Z5828 u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2810 53),Z6832,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 Z531 91),Z4190,(R Z7659 u64 64),(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5167 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6145 u40 40),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3206 u122 122),(R (R Z7023 u40 40) u110 110),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z708,Z4478,(R (R Z7765 u64 64) u110 110),Z708⟩,⟨Z1461,Z5331,Z1461,Z1461⟩,⟨(R u48 Z2404 48),(R Z6398 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3465,(R Z7187 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3760,Z7412,(R u4 Z155 4)⟩,⟨Z917,Z4923,Z917,Z917⟩,⟨Z1724,Z5679,Z1724,Z1724⟩,⟨(R u124 Z2701 124),(R Z6686 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4080 u103 103),(R Z7516 u40 40),(R u4 Z340 4)⟩,⟨Z1135,(R Z5061 u86 86),Z1135,Z1135⟩,⟨(R Z1948 u40 40),Z5958,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2916 57),(R (R Z6880 u64 64) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4250,(R Z7682 u110 110),(R u68 Z577 68)⟩,⟨Z1306,(R Z5197 u103 103),Z1306,Z1306⟩,⟨Z2216,Z6214,Z2216,Z2216⟩,⟨(R Z3263 u123 123),Z7071,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z724,(R Z4536 u103 103),(R Z7805 u40 40),Z724⟩,⟨Z1498,(R Z5371 u103 103),Z1498,Z1498⟩,⟨Z2420,Z6466,Z2420,Z2420⟩,⟨Z3534,Z7227,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7264 u64 64),(R u1 Z12 1)⟩,⟨Z747,Z4626,Z747,Z747⟩,⟨(R u32 Z1556 32),Z5523,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6528,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3806,Z7441,(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R Z4968 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R Z5724 u103 103),Z1788,Z1788⟩,⟨(R u117 Z2743 117),Z6753,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4125 u86 86),(R Z7599 u40 40),(R u65 Z418 65)⟩,⟨Z1177,(R (R Z5104 u86 86) u103 103),Z1177,Z1177⟩,⟨(R Z2001 u40 40),Z6038,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z3010 57),(R Z6940 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4308,(R Z7720 u40 40),(R u78 Z633 78)⟩,⟨(R Z1340 u122 122),Z5256,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6313,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3373,(R Z7122 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7314 u40 40),(R u65 Z30 65)⟩,⟨(R u78 Z785 78),Z4688,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u91 Z1597 91),Z5554,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2609,(R Z6566 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R Z249 u14 14),Z3861,(R Z7457 u110 110),(R Z249 u14 14)⟩,⟨Z1023,(R Z5004 u103 103),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R Z5803 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R Z6805 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4166 u86 86),(R Z7646 u40 40),(R u106 Z476 106)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5140 u86 86) u103 103),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6098 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4402,(R Z7740 u64 64),(R u78 Z690 78)⟩,⟨Z1394,Z5291,Z1394,Z1394⟩,⟨(R Z2342 u110 110),Z6358,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3422,(R (R Z7162 u40 40) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,(R Z7369 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z882,(R Z4904 u86 86),Z882,Z882⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5582 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2666,Z6642,Z2666,Z2666⟩⟩,⟨⟨Z309,Z3886,Z7486,Z309⟩,⟨Z1084,Z5042,Z1084,Z1084⟩,⟨(R u53 Z1891 53),(R Z5834 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),Z6837,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,(R Z4210 u103 103),(R Z7666 u64 64),Z546⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5178 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨(R Z3232 u64 64),(R Z7031 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z712,Z4490,(R Z7781 u64 64),Z712⟩,⟨Z1471,(R Z5336 u120 120),Z1471,Z1471⟩,⟨(R u48 Z2408 48),Z6414,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3493,Z7191,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,Z7421,(R u68 Z160 68)⟩,⟨(R Z942 u27 27),Z4929,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1738 u42 42),Z5685,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2721 53),(R Z6705 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4092,(R Z7527 u110 110),(R u68 Z361 68)⟩,⟨Z1146,(R Z5067 u86 86),Z1146,Z1146⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u57 Z2921 57),Z6902,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4270 u103 103),Z7688,(R u68 Z587 68)⟩,⟨Z1311,Z5203,Z1311,Z1311⟩,⟨Z2222,Z6234,Z2222,Z2222⟩,⟨Z3319,(R Z7076 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z730,(R Z4548 u103 103),(R (R Z7819 u40 40) u110 110),Z730⟩,⟨(R u32 Z1502 32),Z5388,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2443,Z6474,Z2443,Z2443⟩,⟨Z3542,(R Z7232 u40 40),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R (R Z7282 u40 40) u64 64),(R u1 Z16 1)⟩,⟨Z751,(R Z4633 u120 120),Z751,Z751⟩,⟨(R u32 Z1563 32),(R Z5528 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6534,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3827,Z7445,(R u1 Z192 1)⟩,⟨(R u4 Z990 4),Z4974,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1814 u103 103),(R (R Z5739 u103 103) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),Z6782,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4134 u86 86),(R (R Z7622 u40 40) u64 64),(R u65 Z427 65)⟩,⟨Z1181,(R Z5110 u86 86),Z1181,Z1181⟩,⟨(R (R Z2079 u103 103) u120 120),Z6054,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3096 124),Z6947,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z639,Z4312,(R Z7727 u110 110),Z639⟩,⟨(R u91 Z1372 91),(R Z5263 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2295,Z6322,Z2295,Z2295⟩,⟨Z3380,(R Z7127 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,(R Z7342 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),(R Z4695 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1607 32),Z5560,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2623,(R Z6578 u40 40),Z2623,Z2623⟩⟩,⟨⟨(R Z254 u14 14),Z3874,(R Z7462 u40 40),(R Z254 u14 14)⟩,⟨(R u53 Z1038 53),(R Z5010 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5809,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),Z6820,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,(R (R Z4174 u86 86) u120 120),Z7650,Z493⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5147 u86 86) u103 103),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3175,(R Z7000 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4413,(R Z7754 u40 40),(R (R u78 Z700 78) u110 110)⟩,⟨(R u91 Z1422 91),Z5302,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2347,Z6370,Z2347,Z2347⟩,⟨Z3428,(R Z7172 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R (R Z7387 u40 40) u64 64),(R u4 Z144 4)⟩,⟨Z892,(R (R Z4910 u86 86) u103 103),Z892,Z892⟩,⟨(R u65 Z1689 65),(R Z5655 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,(R (R Z6657 u40 40) u110 110),Z2672,Z2672⟩⟩,⟨⟨Z328,(R Z4052 u86 86),Z7502,Z328⟩,⟨Z1093,(R Z5047 u120 120),Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z5856,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2847 117),(R Z6847 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4224,(R Z7673 u40 40),(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),(R (R Z5183 u86 86) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨Z3237,Z7038,Z3237,Z3237⟩⟩,⟨⟨Z716,Z4508,(R (R Z7786 u40 40) u64 64),Z716⟩,⟨Z1476,Z5354,Z1476,Z1476⟩,⟨Z2412,(R Z6426 u40 40),Z2412,Z2412⟩,⟨Z3500,Z7195,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,Z7426,(R u68 Z164 68)⟩,⟨(R u91 Z952 91),Z4935,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1746 106),Z5696,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2728 53),Z6716,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4105 u120 120),(R Z7540 u40 40),(R u68 Z371 68)⟩,⟨Z1154,(R Z5072 u86 86),Z1154,Z1154⟩,⟨Z1969,Z5989,Z1969,Z1969⟩,⟨(R u57 Z2928 57),Z6914,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,Z4282,Z7695,Z599⟩,⟨Z1316,(R Z5224 u103 103),Z1316,Z1316⟩,⟨Z2230,Z6266,Z2230,Z2230⟩,⟨Z3327,(R Z7089 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z735,Z4592,(R (R Z7829 u64 64) u110 110),Z735⟩,⟨Z1509,Z5395,Z1509,Z1509⟩,⟨(R Z2450 u112 112),(R Z6489 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3566,(R Z7237 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z7291 u64 64),(R u65 Z22 65)⟩,⟨Z756,Z4642,Z756,Z756⟩,⟨Z1573,(R Z5534 u103 103),Z1573,Z1573⟩,⟨Z2576,(R Z6545 u40 40),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z208 65),Z3831,(R Z7449 u110 110),(R u65 Z208 65)⟩,⟨(R u68 Z1006 68),(R Z4991 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,(R Z5745 u103 103),Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z6786,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,(R (R Z4148 u86 86) u103 103),(R Z7637 u40 40),Z436⟩,⟨(R u32 Z1187 32),(R (R Z5127 u86 86) u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z6970 u64 64),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z651,Z4376,(R Z7731 u64 64),Z651⟩,⟨(R u91 Z1379 91),Z5277,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2310,(R Z6334 u110 110),Z2310,Z2310⟩,⟨Z3386,(R Z7139 u40 40),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R Z7352 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1612 32),Z5565,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2645,Z6610,Z2645,Z2645⟩⟩,⟨⟨(R Z277 u86 86),Z3878,(R Z7474 u40 40),(R Z277 u86 86)⟩,⟨(R u117 Z1062 117),(R Z5025 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z5823,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z6827,Z2806,Z2806⟩⟩,⟨⟨(R Z518 u27 27),(R Z4183 u86 86),(R Z7654 u40 40),(R Z518 u27 27)⟩,⟨(R u57 Z1244 57),(R (R Z5161 u86 86) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2166 106),Z6129,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3182 u64 64),(R Z7008 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4418,(R Z7759 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5309 u120 120),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u48 Z2362 48),Z6382,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,Z7181,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3741,Z7402,(R u4 Z151 4)⟩,⟨(R Z913 u86 86),(R Z4916 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u65 Z1703 65),(R Z5661 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u60 60),(R Z6666 u40 40),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z333 u103 103),Z4060,(R Z7508 u110 110),(R Z333 u103 103)⟩,⟨Z1129,(R Z5053 u120 120),Z1129,Z1129⟩,⟨Z1941,(R Z5865 u120 120),Z1941,Z1941⟩,⟨(R (R Z2884 u40 40) u64 64),(R (R Z6870 u40 40) u110 110),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4239 u120 120),(R (R Z7677 u40 40) u64 64),(R u4 Z563 4)⟩,⟨Z1300,(R (R Z5189 u86 86) u120 120),Z1300,Z1300⟩,⟨Z2210,Z6193,Z2210,Z2210⟩,⟨Z3257,Z7051,Z3257,Z3257⟩⟩,⟨⟨Z720,(R Z4520 u103 103),(R Z7791 u110 110),Z720⟩,⟨Z1487,Z5361,Z1487,Z1487⟩,⟨Z2416,Z6450,Z2416,Z2416⟩,⟨Z3527,Z7200,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R Z7430 u110 110),(R u68 Z168 68)⟩,⟨(R u91 Z961 91),(R Z4941 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1755 106),(R Z5703 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2735 53),(R Z6730 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4113,(R Z7565 u64 64),(R u68 Z378 68)⟩,⟨Z1161,(R Z5079 u86 86),Z1161,Z1161⟩,⟨(R Z1974 u110 110),(R Z6006 u40 40),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2941 121),(R Z6926 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4294,Z7703,(R Z620 u14 14)⟩,⟨Z1325,Z5230,Z1325,Z1325⟩,⟨(R Z2239 u123 123),Z6294,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3341,Z7110,Z3341,Z3341⟩⟩,⟨⟨Z739,(R Z4605 u120 120),(R (R Z7836 u40 40) u64 64),Z739⟩,⟨Z1518,Z5407,Z1518,Z1518⟩,⟨(R u48 Z2458 48),Z6494,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3586,Z7246,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7256 u64 64),(R u1 Z8 1)⟩,⟨Z744,Z4616,(R (R Z7842 u40 40) u64 64),Z744⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5414 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6514,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3800,Z7435,(R u68 Z173 68)⟩,⟨(R u4 Z978 4),Z4950,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1776,(R Z5720 u103 103),Z1776,Z1776⟩,⟨(R u117 Z2740 117),Z6748,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4120,Z7586,(R u1 Z392 1)⟩,⟨Z1173,(R Z5086 u86 86),Z1173,Z1173⟩,⟨Z1995,(R Z6026 u64 64),Z1995,Z1995⟩,⟨(R u57 Z2951 57),Z6937,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4305,(R Z7712 u40 40),(R u78 Z629 78)⟩,⟨(R Z1337 u122 122),Z5249,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u48 Z2249 48),Z6309,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3357,(R Z7117 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7304,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4676,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1594,(R Z5541 u103 103),Z1594,Z1594⟩,⟨Z2602,Z6557,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3839,Z7454,(R u65 Z219 65)⟩,⟨(R u68 Z1015 68),Z5000,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R Z5792 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),Z6797,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4159 u86 86),Z7643,(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1200 32),(R (R Z5134 u86 86) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2102 57),(R Z6086 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6984,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4392,(R Z7737 u110 110),(R u78 Z684 78)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5287,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2321,(R Z6348 u64 64),Z2321,Z2321⟩,⟨Z3417,(R (R Z7159 u40 40) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R Z7364 u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨Z869,(R Z4720 u120 120),Z869,Z869⟩,⟨(R u32 Z1623 32),(R Z5577 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2662,(R Z6630 u40 40),Z2662,Z2662⟩⟩,⟨⟨Z304,Z3883,(R Z7483 u110 110),Z304⟩,⟨(R Z1070 u86 86),(R Z5032 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u53 Z1885 53),Z5830,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z6833 u40 40),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z532,Z4192,Z7660,Z532⟩,⟨(R u121 Z1268 121),(R (R Z5168 u86 86) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6146 u40 40),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7024 u40 40),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z709,Z4480,(R Z7767 u64 64),Z709⟩,⟨Z1464,Z5332,Z1464,Z1464⟩,⟨(R u48 Z2405 48),Z6402,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3488,Z7188,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3761,Z7413,(R u4 Z156 4)⟩,⟨(R Z938 u27 27),Z4925,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1734 u42 42),Z5681,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2706 124),(R Z6694 u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4086,Z7520,(R u4 Z345 4)⟩,⟨Z1137,(R (R Z5062 u86 86) u103 103),Z1137,Z1137⟩,⟨Z1949,Z5962,Z1949,Z1949⟩,⟨(R u57 Z2917 57),(R Z6882 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4252,(R (R Z7684 u64 64) u110 110),(R u68 Z580 68)⟩,⟨Z1308,Z5199,Z1308,Z1308⟩,⟨Z2217,Z6222,Z2217,Z2217⟩,⟨(R u124 Z3291 124),Z7072,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z725,(R (R Z4538 u103 103) u120 120),(R (R Z7807 u40 40) u64 64),Z725⟩,⟨Z1499,(R Z5372 u103 103),Z1499,Z1499⟩,⟨Z2421,(R Z6469 u40 40),Z2421,Z2421⟩,⟨Z3536,Z7228,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R Z7272 u40 40),(R u1 Z13 1)⟩,⟨Z748,Z4628,Z748,Z748⟩,⟨(R u32 Z1557 32),Z5524,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3808,Z7442,(R u1 Z180 1)⟩,⟨(R u4 Z986 4),Z4970,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R (R Z5728 u103 103) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2744 117),Z6762,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4126 u86 86),(R Z7604 u64 64),(R u65 Z421 65)⟩,⟨Z1178,(R Z5106 u86 86),Z1178,Z1178⟩,⟨Z2003,Z6042,Z2003,Z2003⟩,⟨(R u57 Z3011 57),(R Z6942 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4309,(R Z7721 u40 40),(R u78 Z634 78)⟩,⟨(R u91 Z1368 91),Z5257,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2272 106),Z6314,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3375,(R Z7124 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,Z7335,(R u65 Z32 65)⟩,⟨(R u78 Z786 78),Z4690,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u91 Z1598 91),(R Z5555 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2610 u122 122),(R Z6568 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z250 u14 14),Z3866,Z7458,(R Z250 u14 14)⟩,⟨(R u53 Z1027 53),(R Z5006 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5805,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z6812 u40 40),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4168 u86 86),Z7647,(R u78 Z478 78)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5142 u86 86) u103 103),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6100 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6992,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4404,(R Z7742 u40 40),(R u78 Z692 78)⟩,⟨(R u32 Z1405 32),Z5298,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2344 u110 110),Z6361,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3424,(R Z7168 u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R Z7371 u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨Z885,(R Z4905 u86 86),Z885,Z885⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5583 u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2667,Z6646,Z2667,Z2667⟩⟩,⟨⟨Z310,(R Z4049 u86 86),(R Z7487 u64 64),Z310⟩,⟨Z1087,(R Z5043 u120 120),Z1087,Z1087⟩,⟨(R u117 Z1903 117),Z5837,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2822 53),(R Z6838 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4212 u103 103),(R Z7667 u40 40),(R u4 Z548 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5179 u86 86) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2191,Z6164,Z2191,Z2191⟩,⟨(R Z3233 u64 64),(R (R Z7033 u64 64) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z713,(R Z4498 u120 120),(R Z7782 u40 40),Z713⟩,⟨Z1472,Z5338,Z1472,Z1472⟩,⟨(R u48 Z2409 48),Z6418,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3495,Z7192,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,Z7423,(R u68 Z161 68)⟩,⟨(R Z943 u27 27),Z4931,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u106 Z1740 106),Z5686,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2724 53),(R Z6706 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4098,(R Z7530 u64 64),(R u68 Z365 68)⟩,⟨Z1150,(R Z5068 u86 86),Z1150,Z1150⟩,⟨Z1962,Z5978,Z1962,Z1962⟩,⟨(R u57 Z2922 57),Z6905,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4272 u103 103),Z7689,(R u68 Z589 68)⟩,⟨Z1313,(R Z5204 u120 120),Z1313,Z1313⟩,⟨Z2224,Z6238,Z2224,Z2224⟩,⟨Z3321,(R Z7078 u110 110),Z3321,Z3321⟩⟩,⟨⟨Z732,(R Z4550 u103 103),(R Z7820 u40 40),Z732⟩,⟨(R u32 Z1504 32),Z5389,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2446,(R Z6478 u110 110),Z2446,Z2446⟩,⟨Z3543,(R Z7234 u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7286 u64 64),(R u1 Z18 1)⟩,⟨Z752,(R Z4634 u120 120),Z752,Z752⟩,⟨Z1567,Z5530,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6537,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3828,Z7446,(R u65 Z202 65)⟩,⟨(R u68 Z999 68),(R Z4975 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R Z5741 u103 103),Z1815,Z1815⟩,⟨(R u117 Z2749 117),Z6783,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4136 u86 86),Z7633,(R u65 Z428 65)⟩,⟨Z1182,(R (R Z5111 u86 86) u120 120),Z1182,Z1182⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6058,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3097 124),(R Z6953 u40 40),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z641,Z4373,(R Z7728 u110 110),Z641⟩,⟨(R u91 Z1373 91),(R (R Z5264 u103 103) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2299,(R Z6326 u40 40),Z2299,Z2299⟩,⟨Z3382,(R Z7131 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,Z7345,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z840 65),(R Z4696 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),Z5561,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2634,Z6582,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z256 78),Z3875,Z7466,(R u78 Z256 78)⟩,⟨(R u53 Z1039 53),(R Z5011 u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),Z5810,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),Z6821,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4176 u86 86) u120 120),(R Z7651 u64 64),(R Z514 u27 27)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5157 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3179 u64 64),(R Z7003 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4414,(R (R Z7755 u40 40) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u91 Z1423 91),(R Z5303 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 Z2350 48),Z6374,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,Z7173,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,Z7399,(R u4 Z145 4)⟩,⟨Z899,(R Z4912 u86 86),Z899,Z899⟩,⟨(R u65 Z1692 65),(R Z5657 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,(R (R Z6658 u40 40) u110 110),Z2673,Z2673⟩⟩,⟨⟨(R Z329 u103 103),Z4055,Z7503,(R Z329 u103 103)⟩,⟨Z1098,Z5049,Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R Z5858 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6850 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4230,(R (R Z7674 u40 40) u110 110),(R u4 Z557 4)⟩,⟨Z1288,(R Z5185 u86 86),Z1288,Z1288⟩,⟨Z2199,Z6178,Z2199,Z2199⟩,⟨Z3245,Z7041,Z3245,Z3245⟩⟩,⟨⟨Z717,Z4510,(R Z7787 u110 110),Z717⟩,⟨Z1479,Z5355,Z1479,Z1479⟩,⟨Z2413,Z6430,Z2413,Z2413⟩,⟨Z3501,(R Z7196 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,Z7427,(R u68 Z165 68)⟩,⟨(R u91 Z954 91),Z4936,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1749 106),Z5697,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2729 53),Z6719,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4106 u120 120),(R (R Z7553 u40 40) u110 110),(R u68 Z372 68)⟩,⟨Z1157,(R Z5074 u86 86),Z1157,Z1157⟩,⟨(R Z1971 u110 110),Z5994,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2929 57),(R Z6916 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z615,Z4284,(R Z7696 u64 64),Z615⟩,⟨Z1317,Z5226,Z1317,Z1317⟩,⟨Z2233,(R Z6270 u40 40),Z2233,Z2233⟩,⟨Z3331,Z7107,Z3331,Z3331⟩⟩,⟨⟨Z736,Z4598,(R Z7831 u64 64),Z736⟩,⟨(R u32 Z1511 32),Z5396,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6490 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3568,Z7240,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z7297,(R u65 Z23 65)⟩,⟨Z757,Z4644,Z757,Z757⟩,⟨(R u91 Z1590 91),(R Z5536 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,(R Z6546 u40 40),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z212 65),Z3832,Z7450,(R u65 Z212 65)⟩,⟨(R u68 Z1008 68),Z4993,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R Z5746 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z6787 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z440,(R Z4154 u86 86),(R Z7639 u110 110),Z440⟩,⟨(R u32 Z1190 32),(R Z5129 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z6972,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4378 u103 103),(R Z7732 u64 64),(R u78 Z679 78)⟩,⟨(R u91 Z1381 91),Z5280,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2316,Z6338,Z2316,Z2316⟩,⟨Z3388,Z7143,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3688,Z7353,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z851 65),Z4708,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1614 32),Z5572,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2649,(R Z6614 u110 110),Z2649,Z2649⟩⟩,⟨⟨Z281,Z3879,(R (R Z7475 u40 40) u110 110),Z281⟩,⟨(R u117 Z1064 117),Z5027,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z5824 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z6828 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4184 u86 86),(R Z7656 u110 110),(R Z519 u27 27)⟩,⟨(R u57 Z1245 57),(R Z5163 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2171 106),Z6130,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3183,(R Z7010 u40 40),Z3183,Z3183⟩⟩,⟨⟨Z705,Z4420,Z7760,Z705⟩,⟨(R u124 Z1435 124),Z5312,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2401,(R Z6386 u110 110),Z2401,Z2401⟩,⟨Z3446,(R Z7182 u40 40),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R Z7405 u40 40),(R u4 Z152 4)⟩,⟨Z914,(R (R Z4917 u86 86) u120 120),Z914,Z914⟩,⟨Z1706,(R Z5662 u103 103),Z1706,Z1706⟩,⟨(R Z2692 u60 60),(R (R Z6669 u40 40) u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z334,Z4068,Z7510,Z334⟩,⟨Z1130,Z5056,Z1130,Z1130⟩,⟨Z1942,(R Z5871 u120 120),Z1942,Z1942⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6871 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4245,(R Z7678 u110 110),(R u4 Z564 4)⟩,⟨Z1302,(R Z5192 u86 86),Z1302,Z1302⟩,⟨Z2211,Z6202,Z2211,Z2211⟩,⟨(R Z3258 u123 123),(R Z7062 u40 40),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z721,(R Z4522 u103 103),(R (R Z7793 u64 64) u110 110),Z721⟩,⟨Z1495,Z5362,Z1495,Z1495⟩,⟨Z2417,Z6453,Z2417,Z2417⟩,⟨Z3528,(R Z7201 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,Z7431,(R u68 Z169 68)⟩,⟨Z966,Z4944,Z966,Z966⟩,⟨Z1761,(R Z5704 u120 120),Z1761,Z1761⟩,⟨(R u53 Z2736 53),Z6733,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4114,Z7567,(R u68 Z379 68)⟩,⟨Z1163,(R Z5080 u86 86),Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z6010,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2942 121),Z6929,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4296,(R Z7704 u64 64),(R Z621 u14 14)⟩,⟨Z1326,(R Z5231 u120 120),Z1326,Z1326⟩,⟨(R Z2240 u123 123),Z6298,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3351,(R Z7112 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z740,(R Z4606 u120 120),(R (R Z7837 u40 40) u110 110),Z740⟩,⟨(R u78 Z1532 78),(R Z5408 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2461 48),Z6502,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3589,(R Z7247 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R Z7259 u40 40),(R u1 Z9 1)⟩,⟨Z745,Z4618,(R (R Z7845 u64 64) u110 110),Z745⟩,⟨Z1553,Z5417,Z1553,Z1553⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R Z6518 u110 110),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3801,Z7436,(R u68 Z174 68)⟩,⟨(R u4 Z980 4),Z4951,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,(R (R Z5721 u103 103) u120 120),Z1782,Z1782⟩,⟨(R u117 Z2741 117),Z6749,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4122 u86 86),Z7588,(R u1 Z398 1)⟩,⟨Z1174,(R Z5087 u86 86),Z1174,Z1174⟩,⟨(R Z1998 u40 40),Z6030,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2953 57),Z6938,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4306,(R Z7718 u40 40),(R u78 Z631 78)⟩,⟨(R Z1338 u122 122),Z5250,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6310,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3359,Z7119,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7305,(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4678 u120 120),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1595,Z5551,Z1595,Z1595⟩,⟨(R Z2607 u122 122),Z6561,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z225,Z3840,(R Z7455 u40 40),Z225⟩,⟨(R u68 Z1016 68),Z5001,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z5794,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),Z6798,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4160 u86 86),Z7644,(R u78 Z472 78)⟩,⟨(R u32 Z1202 32),(R Z5136 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6090,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6986 u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4398,Z7738,(R u78 Z686 78)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5288 u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2334,Z6350,Z2334,Z2334⟩,⟨Z3418,(R Z7160 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,Z7367,(R u4 (R u1 Z91 1) 4)⟩,⟨Z875,Z4730,Z875,Z875⟩,⟨(R (R u32 Z1628 32) u64 64),Z5579,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2663 u123 123),Z6634,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z306,Z3884,(R Z7484 u110 110),Z306⟩,⟨Z1079,Z5034,Z1079,Z1079⟩,⟨(R u53 Z1887 53),Z5831,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2818 53),(R Z6835 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 Z538 91),Z4200,(R Z7661 u40 40),(R u91 Z538 91)⟩,⟨(R u121 Z1270 121),(R Z5170 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6154 u110 110),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z7026 u40 40) u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z710,Z4482,(R Z7768 u64 64),Z710⟩,⟨Z1469,Z5334,Z1469,Z1469⟩,⟨(R u48 Z2406 48),Z6409,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3489,Z7189,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,Z7414,(R u4 Z157 4)⟩,⟨Z940,(R Z4926 u103 103),Z940,Z940⟩,⟨(R Z1736 u42 42),Z5682,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2707 124),(R (R Z6698 u64 64) u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4088,Z7522,(R u4 Z346 4)⟩,⟨Z1141,(R Z5064 u86 86),Z1141,Z1141⟩,⟨Z1951,Z5966,Z1951,Z1951⟩,⟨(R u57 Z2918 57),(R Z6900 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4258,(R Z7686 u64 64),(R u68 Z581 68)⟩,⟨Z1309,Z5200,Z1309,Z1309⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7073,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z728,(R (R Z4540 u103 103) u120 120),(R Z7816 u64 64),Z728⟩,⟨Z1500,Z5385,Z1500,Z1500⟩,⟨Z2439,(R Z6470 u40 40),Z2439,Z2439⟩,⟨Z3538,Z7229,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R (R Z7279 u40 40) u110 110),(R u1 Z14 1)⟩,⟨Z749,Z4630,Z749,Z749⟩,⟨(R u32 Z1561 32),Z5526,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6532 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z182 1),Z3823,(R Z7443 u64 64),(R u1 Z182 1)⟩,⟨(R u4 Z987 4),Z4971,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z5730 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R Z6773 u40 40),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4128 u86 86),(R Z7620 u40 40),(R u65 Z422 65)⟩,⟨Z1179,(R Z5107 u86 86),Z1179,Z1179⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6046,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z6943,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4310,(R (R Z7722 u40 40) u64 64),(R u78 Z635 78)⟩,⟨(R u91 Z1369 91),(R Z5259 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6316,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3376,Z7125,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R Z7337 u40 40),(R u65 Z33 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4692,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1599,Z5557,Z1599,Z1599⟩,⟨(R Z2611 u122 122),Z6570,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z251,Z3868,Z7459,Z251⟩,⟨(R u53 Z1032 53),(R Z5007 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5806,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z6818,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4170 u86 86),(R Z7648 u110 110),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5144 u86 86) u103 103) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6995 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4406 u120 120),(R Z7747 u64 64),(R u78 Z695 78)⟩,⟨(R u32 Z1406 32),(R Z5299 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2345 u110 110),Z6362,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3425,Z7170,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R (R Z7384 u40 40) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z887,(R Z4907 u86 86),Z887,Z887⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨Z2669,(R Z6650 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z315,(R Z4050 u86 86),(R Z7488 u64 64),Z315⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R Z5853 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),Z6839,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4220,Z7671,(R u4 Z551 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5181 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2194,(R Z6166 u64 64),Z2194,Z2194⟩,⟨(R Z3234 u64 64),(R Z7035 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z714,(R Z4500 u120 120),(R Z7784 u40 40),Z714⟩,⟨Z1473,Z5339,Z1473,Z1473⟩,⟨(R u48 Z2410 48),Z6422,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3496,Z7193,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,Z7424,(R u68 Z162 68)⟩,⟨(R u91 Z945 91),Z4932,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u106 Z1743 106),Z5693,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),(R Z6708 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4100,(R Z7533 u40 40),(R u68 Z366 68)⟩,⟨Z1151,(R (R Z5069 u86 86) u120 120),Z1151,Z1151⟩,⟨Z1963,Z5982,Z1963,Z1963⟩,⟨(R u57 Z2926 57),(R Z6911 u40 40),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4278,(R Z7691 u40 40),(R u68 Z590 68)⟩,⟨Z1314,Z5206,Z1314,Z1314⟩,⟨Z2226,Z6253,Z2226,Z2226⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩,⟨⟨Z733,(R Z4552 u103 103),(R (R Z7822 u40 40) u64 64),Z733⟩,⟨Z1505,Z5391,Z1505,Z1505⟩,⟨(R (R Z2448 u103 103) u112 112),Z6482,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3550,Z7235,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7287 u110 110),(R u65 Z20 65)⟩,⟨Z753,(R Z4635 u120 120),Z753,Z753⟩,⟨Z1568,Z5531,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6538,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3829,(R Z7447 u40 40),(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),Z4977,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1816 u103 103),(R Z5742 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),Z6784,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4143 u86 86),Z7634,(R u65 Z430 65)⟩,⟨(R u32 Z1184 32),(R Z5113 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6061,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3098 124),(R Z6958 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z644,Z4374,(R (R Z7729 u64 64) u110 110),Z644⟩,⟨(R u91 Z1375 91),(R Z5266 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2302,(R Z6328 u40 40),Z2302,Z2302⟩,⟨Z3384,Z7132,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R Z7347 u40 40),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1609 32),(R Z5562 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2635,Z6594,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z263 78),Z3876,(R Z7467 u64 64),(R u78 Z263 78)⟩,⟨(R u53 Z1041 53),Z5021,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5812 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),Z6822,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z515,(R Z4181 u86 86),Z7652,Z515⟩,⟨Z1235,(R Z5159 u86 86),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3180 u64 64),(R Z7005 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4415,(R Z7757 u40 40),(R (R u78 Z702 78) u110 110)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5305,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u48 Z2351 48),(R Z6377 u40 40),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3441,Z7174,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3738,Z7400,(R u4 Z147 4)⟩,⟨Z905,(R Z4913 u86 86),Z905,Z905⟩,⟨(R u65 Z1698 65),(R Z5658 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,(R Z6661 u40 40),Z2678,Z2678⟩⟩,⟨⟨(R Z330 u103 103),Z4056,Z7504,(R Z330 u103 103)⟩,⟨Z1100,Z5050,Z1100,Z1100⟩,⟨Z1924,(R Z5859 u120 120),Z1924,Z1924⟩,⟨(R Z2881 u64 64),Z6854,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4236,(R Z7675 u40 40),(R u4 Z560 4)⟩,⟨Z1293,(R Z5186 u86 86),Z1293,Z1293⟩,⟨Z2204,Z6182,Z2204,Z2204⟩,⟨Z3246,Z7042,Z3246,Z3246⟩⟩,⟨⟨Z718,Z4512,Z7788,Z718⟩,⟨Z1484,Z5357,Z1484,Z1484⟩,⟨Z2414,Z6442,Z2414,Z2414⟩,⟨Z3505,(R Z7198 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R Z7428 u40 40),(R u68 Z166 68)⟩,⟨Z956,Z4938,Z956,Z956⟩,⟨Z1750,(R Z5698 u120 120),Z1750,Z1750⟩,⟨(R u53 Z2731 53),Z6721,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4107 u120 120),(R Z7555 u40 40),(R u68 Z373 68)⟩,⟨Z1158,(R Z5076 u86 86),Z1158,Z1158⟩,⟨(R Z1972 u110 110),Z5998,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2939 121),Z6917,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,Z4290,(R Z7699 u40 40),Z618⟩,⟨Z1319,Z5227,Z1319,Z1319⟩,⟨(R Z2236 u123 123),Z6286,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3337,Z7108,Z3337,Z3337⟩⟩,⟨⟨Z737,Z4602,(R (R Z7833 u40 40) u110 110),Z737⟩,⟨(R u32 Z1513 32),(R Z5404 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6492 u64 64),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3570,(R Z7242 u40 40),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z7298,(R u65 Z24 65)⟩,⟨Z758,Z4646,Z758,Z758⟩,⟨(R u91 Z1591 91),(R Z5537 u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2582,Z6549,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z213 65),Z3833,Z7451,(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),Z4994,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R (R Z5748 u103 103) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z6791,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4156 u86 86),Z7640,(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1191 32),(R Z5130 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2097 57),(R Z6077 u40 40),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z6976 u40 40),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4380 u103 103),Z7733,(R u78 Z680 78)⟩,⟨(R u91 Z1384 91),(R Z5281 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2318,Z6342,Z2318,Z2318⟩,⟨Z3412,(R Z7144 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R Z7356 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z854 65),(R Z4714 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1617 32),(R Z5573 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2658,Z6618,Z2658,Z2658⟩⟩,⟨⟨Z301,Z3880,(R Z7476 u40 40),Z301⟩,⟨(R u117 Z1065 117),Z5028,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z5826,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z6830,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4186 u86 86),Z7657,(R u91 Z525 91)⟩,⟨(R u57 Z1253 57),(R Z5164 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2177 106),Z6138,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3199,(R Z7015 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z706,(R Z4470 u103 103),(R Z7762 u64 64),Z706⟩,⟨Z1447,Z5328,Z1447,Z1447⟩,⟨(R u48 Z2402 48),Z6390,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,Z7185,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3758,Z7409,(R u4 Z153 4)⟩,⟨(R Z915 u86 86),(R Z4919 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1712,(R Z5676 u120 120),Z1712,Z1712⟩,⟨(R u124 Z2694 124),(R (R Z6670 u40 40) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4076,(R Z7511 u64 64),(R u4 Z335 4)⟩,⟨Z1132,(R Z5057 u86 86),Z1132,Z1132⟩,⟨(R Z1945 u40 40),Z5914,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2914 57),(R Z6872 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4246,Z7679,(R u4 Z566 4)⟩,⟨Z1303,Z5194,Z1303,Z1303⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,⟨(R Z3259 u123 123),Z7066,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z722,(R Z4524 u103 103),(R Z7795 u64 64),Z722⟩,⟨Z1496,(R Z5368 u103 103),Z1496,Z1496⟩,⟨Z2418,Z6454,Z2418,Z2418⟩,⟨Z3530,Z7204,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3794,Z7432,(R u68 Z170 68)⟩,⟨Z970,Z4946,Z970,Z970⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z6736,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z384,Z4115,(R Z7572 u40 40),Z384⟩,⟨Z1165,(R Z5082 u86 86),Z1165,Z1165⟩,⟨(R Z1976 u110 110),(R Z6014 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2943 121),(R Z6931 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4297 u120 120),(R Z7706 u40 40),(R u78 Z626 78)⟩,⟨Z1328,Z5233,Z1328,Z1328⟩,⟨(R Z2241 u123 123),Z6302,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3352,(R Z7114 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z741,(R Z4607 u120 120),(R (R (R Z7839 u40 40) u64 64) u110 110),Z741⟩,⟨Z1533,Z5410,Z1533,Z1533⟩,⟨(R u48 Z2467 48),(R Z6509 u40 40),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3591,Z7248,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7261 u110 110),(R u1 Z11 1)⟩,⟨Z746,Z4620,(R (R Z7850 u64 64) u110 110),Z746⟩,⟨(R u32 Z1555 32),(R Z5521 u103 103),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3803,(R Z7438 u40 40),Z175⟩,⟨(R u4 Z982 4),Z4967,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,(R Z5723 u103 103),Z1787,Z1787⟩,⟨(R u117 Z2742 117),Z6752,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4124 u86 86),(R Z7596 u64 64),(R u65 Z415 65)⟩,⟨Z1176,(R Z5103 u86 86),Z1176,Z1176⟩,⟨(R Z2000 u40 40),Z6034,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2955 57),Z6939,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4307,(R (R Z7719 u40 40) u110 110),(R u78 Z632 78)⟩,⟨(R Z1339 u122 122),(R Z5254 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2270 106),Z6312,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3372,Z7120,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7306 u64 64),(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4686,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u91 Z1596 91),Z5553,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2608 u122 122),(R Z6565 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z228,Z3854,Z7456,Z228⟩,⟨Z1018,(R Z5003 u103 103),Z1018,Z1018⟩,⟨(R u68 Z1848 68),Z5795,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z6800 u40 40),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4165 u86 86),Z7645,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1205,(R Z5137 u86 86),Z1205,Z1205⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6094,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6990,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4400,Z7739,(R u78 Z689 78)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5290,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2336,Z6354,Z2336,Z2336⟩,⟨Z3420,(R Z7161 u40 40),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,Z7368,(R u4 (R u1 Z92 1) 4)⟩,⟨Z877,Z4732,Z877,Z877⟩,⟨(R (R u32 Z1629 32) u64 64),Z5580,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2665 u123 123),(R Z6638 u110 110),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z307,Z3885,(R (R Z7485 u64 64) u110 110),Z307⟩,⟨Z1082,Z5035,Z1082,Z1082⟩,⟨(R u53 Z1888 53),(R Z5833 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),Z6836,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z541,Z4206,Z7665,Z541⟩,⟨(R u121 Z1271 121),(R Z5171 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6158,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3211,(R Z7030 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z711,Z4484,(R Z7776 u40 40),Z711⟩,⟨Z1470,Z5335,Z1470,Z1470⟩,⟨(R u48 Z2407 48),Z6410,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,Z7190,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R Z7417 u40 40),(R u4 Z158 4)⟩,⟨(R Z941 u27 27),Z4928,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1737 u42 42),(R Z5683 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2715 u120 120),Z6702,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4090,(R Z7525 u40 40),(R u4 Z351 4)⟩,⟨Z1143,(R Z5065 u86 86),Z1143,Z1143⟩,⟨Z1954,Z5970,Z1954,Z1954⟩,⟨(R u57 Z2920 57),Z6901,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4266,(R Z7687 u64 64),(R u68 Z583 68)⟩,⟨Z1310,Z5202,Z1310,Z1310⟩,⟨Z2220,(R Z6230 u64 64),Z2220,Z2220⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨Z729,(R Z4546 u103 103),(R Z7818 u40 40),Z729⟩,⟨(R u32 Z1501 32),(R Z5386 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2440,(R Z6471 u40 40),Z2440,Z2440⟩,⟨Z3540,Z7230,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R Z7280 u40 40),(R u1 Z15 1)⟩,⟨Z750,Z4632,Z750,Z750⟩,⟨(R u32 Z1562 32),Z5527,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6533,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3826,Z7444,(R u1 Z186 1)⟩,⟨(R u4 Z989 4),Z4973,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1813 u103 103),(R Z5731 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),Z6781,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4133 u86 86),(R Z7621 u40 40),(R u65 Z424 65)⟩,⟨Z1180,(R Z5109 u86 86),Z1180,Z1180⟩,⟨(R (R Z2078 u103 103) u112 112),Z6050,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u124 Z3095 124),(R Z6945 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z637,Z4311,(R Z7726 u64 64),Z637⟩,⟨(R u91 Z1370 91),(R Z5260 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6318,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3378,Z7126,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7341,(R u65 Z34 65)⟩,⟨Z811,(R Z4694 u120 120),Z811,Z811⟩,⟨(R Z1603 u96 96),Z5558,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,(R Z6577 u40 40),Z2613,Z2613⟩⟩,⟨⟨(R Z253 u14 14),Z3873,(R Z7460 u64 64),(R Z253 u14 14)⟩,⟨(R u53 Z1036 53),(R (R Z5008 u103 103) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R Z5807 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z6819,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4172 u86 86),Z7649,(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5146 u86 86) u103 103),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6110,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3158,(R Z6997 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z699 78),(R Z4408 u120 120),(R Z7753 u64 64),(R u78 Z699 78)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5301,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2346 u110 110),Z6366,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3427,(R Z7171 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R Z7385 u40 40),(R u68 (R u65 Z118 65) 68)⟩,⟨Z888,(R Z4909 u86 86),Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z5654 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z6654 u40 40),Z2670,Z2670⟩⟩,⟨⟨Z321,(R Z4051 u86 86),Z7501,Z321⟩,⟨Z1090,Z5046,Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z5855,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2845 117),(R Z6842 u40 40),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4222,(R Z7672 u64 64),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),(R Z5182 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6170,Z2196,Z2196⟩,⟨(R Z3235 u64 64),(R Z7036 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z715,Z4506,(R Z7785 u40 40),Z715⟩,⟨Z1474,(R Z5352 u103 103),Z1474,Z1474⟩,⟨(R u48 Z2411 48),(R Z6425 u40 40),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3498,Z7194,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,Z7425,(R u68 Z163 68)⟩,⟨(R u91 Z948 91),(R Z4933 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1744,(R Z5694 u120 120),Z1744,Z1744⟩,⟨(R u53 Z2726 53),(R Z6710 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4104,Z7536,(R u68 Z367 68)⟩,⟨Z1153,(R Z5071 u86 86),Z1153,Z1153⟩,⟨Z1966,Z5986,Z1966,Z1966⟩,⟨(R u57 Z2927 57),(R Z6913 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4280,(R Z7693 u110 110),(R u68 Z592 68)⟩,⟨Z1315,Z5223,Z1315,Z1315⟩,⟨Z2228,Z6262,Z2228,Z2228⟩,⟨Z3325,(R Z7081 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z734,Z4590,(R Z7827 u110 110),Z734⟩,⟨Z1507,(R Z5393 u120 120),Z1507,Z1507⟩,⟨(R (R Z2449 u103 103) u112 112),Z6486,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3563,Z7236,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7289 u64 64) u110 110),(R u65 Z21 65)⟩,⟨Z755,(R Z4636 u120 120),Z755,Z755⟩,⟨Z1569,(R Z5533 u103 103),Z1569,Z1569⟩,⟨Z2560,Z6541,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z207 65),Z3830,Z7448,(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),Z4978,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1817 u103 103),(R (R Z5743 u103 103) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),Z6785,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4144 u86 86),Z7635,(R u65 Z431 65)⟩,⟨Z1186,(R Z5114 u86 86),Z1186,Z1186⟩,⟨(R (R Z2082 u112 112) u120 120),Z6062,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z6965 u40 40),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z645,Z4375,Z7730,Z645⟩,⟨(R u91 Z1378 91),(R Z5267 u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2304,Z6330,Z2304,Z2304⟩,⟨Z3385,(R Z7136 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,Z7351,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),Z5564,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,Z6602,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z269 78),Z3877,(R Z7468 u40 40),(R u78 Z269 78)⟩,⟨(R u53 Z1043 53),Z5024,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),(R Z5813 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6823 u40 40),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4182 u86 86),Z7653,(R Z517 u27 27)⟩,⟨(R u57 Z1242 57),(R Z5160 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2164 106),Z6126,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3181 u64 64),Z7006,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4416,(R (R Z7758 u40 40) u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5308 u120 120),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2356,(R Z6378 u40 40),Z2356,Z2356⟩,⟨Z3443,Z7177,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,Z7401,(R u4 Z149 4)⟩,⟨(R Z911 u86 86),(R Z4915 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u65 Z1700 65),(R (R Z5659 u103 103) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,(R Z6662 u40 40),Z2679,Z2679⟩⟩,⟨⟨(R Z332 u103 103),Z4057,(R Z7506 u40 40),(R Z332 u103 103)⟩,⟨Z1101,(R Z5052 u120 120),Z1101,Z1101⟩,⟨Z1931,(R Z5864 u120 120),Z1931,Z1931⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6855 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4238 u120 120),(R Z7676 u40 40),(R u4 Z561 4)⟩,⟨Z1299,(R (R Z5188 u86 86) u120 120),Z1299,Z1299⟩,⟨Z2207,Z6190,Z2207,Z2207⟩,⟨Z3247,(R Z7047 u40 40),Z3247,Z3247⟩⟩,⟨⟨Z719,(R Z4518 u103 103),(R Z7790 u64 64),Z719⟩,⟨Z1485,(R Z5359 u120 120),Z1485,Z1485⟩,⟨Z2415,(R Z6446 u64 64),Z2415,Z2415⟩,⟨Z3506,Z7199,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,Z7429,(R u68 Z167 68)⟩,⟨(R u91 Z958 91),Z4940,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1752 106),Z5701,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2732 53),(R Z6725 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4108 u120 120),(R (R Z7556 u40 40) u64 64),(R u68 Z377 68)⟩,⟨Z1160,(R (R Z5077 u86 86) u103 103),Z1160,Z1160⟩,⟨Z1973,Z6002,Z1973,Z1973⟩,⟨(R u121 Z2940 121),Z6923,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z619,Z4291,Z7702,Z619⟩,⟨Z1322,Z5229,Z1322,Z1322⟩,⟨(R Z2238 u123 123),(R Z6290 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3339,Z7109,Z3339,Z3339⟩⟩,⟨⟨Z738,Z4604,(R Z7834 u40 40),Z738⟩,⟨(R u32 Z1515 32),Z5406,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u48 Z2455 48),Z6493,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3585,(R Z7244 u110 110),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7301 u40 40),(R u65 Z25 65)⟩,⟨(R u48 Z765 48),Z4648,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u91 Z1592 91),(R (R Z5538 u103 103) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R Z6553 u110 110),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R Z7452 u64 64),(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),Z4996,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R (R Z5749 u103 103) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R Z6792 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4157 u86 86),Z7641,(R Z464 u42 42)⟩,⟨(R u32 Z1196 32),(R Z5132 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2099 57),(R Z6078 u40 40),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6979,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4386,(R Z7735 u40 40),(R u78 Z681 78)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5283,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2319,Z6344,Z2319,Z2319⟩,⟨Z3413,(R Z7146 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,Z7359,(R u68 (R u65 Z65 65) 68)⟩,⟨Z859,(R Z4716 u120 120),Z859,Z859⟩,⟨(R u32 Z1618 32),Z5575,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2660 u123 123),Z6622,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z302,Z3881,(R Z7477 u40 40),Z302⟩,⟨(R u117 Z1067 117),Z5030,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z5827,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),Z6831,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4188 u86 86),Z7658,(R u91 Z529 91)⟩,⟨(R u57 Z1254 57),(R Z5166 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6142,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7021 u64 64),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z707,(R Z4472 u103 103),(R Z7763 u110 110),Z707⟩,⟨Z1450,(R Z5329 u103 103),Z1450,Z1450⟩,⟨(R u48 Z2403 48),Z6394,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,Z7186,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3759,Z7411,(R u4 Z154 4)⟩,⟨(R Z916 u86 86),(R Z4920 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1715,Z5678,Z1715,Z1715⟩,⟨(R u124 Z2700 124),Z6682,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4078 u103 103),Z7512,(R u4 Z339 4)⟩,⟨Z1134,(R Z5059 u86 86),Z1134,Z1134⟩,⟨(R Z1947 u40 40),Z5954,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2915 57),(R (R Z6873 u40 40) u64 64),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4248,(R Z7681 u64 64),(R u68 Z574 68)⟩,⟨Z1305,Z5196,Z1305,Z1305⟩,⟨Z2215,(R Z6210 u40 40),Z2215,Z2215⟩,⟨(R Z3260 u123 123),Z7070,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z723,(R Z4532 u103 103),(R Z7797 u40 40),Z723⟩,⟨Z1497,(R (R Z5369 u103 103) u120 120),Z1497,Z1497⟩,⟨Z2419,Z6456,Z2419,Z2419⟩,⟨Z3531,(R Z7209 u40 40),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3795,(R Z7433 u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z973 4),Z4947,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,(R Z5717 u103 103),Z1770,Z1770⟩,⟨(R u117 Z2738 117),(R Z6742 u40 40),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,Z4116,Z7576,Z387⟩,⟨Z1166,(R Z5083 u86 86),Z1166,Z1166⟩,⟨Z1990,Z6018,Z1990,Z1990⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4298 u120 120),Z7710,(R u78 Z627 78)⟩,⟨Z1331,Z5234,Z1331,Z1331⟩,⟨Z2242,Z6304,Z2242,Z2242⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩,⟨⟨Z742,(R Z4608 u120 120),(R Z7840 u40 40),Z742⟩,⟨(R u78 Z1536 78),Z5411,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),(R Z6510 u40 40),(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3593,(R Z7251 u40 40),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39792 ok39792)
