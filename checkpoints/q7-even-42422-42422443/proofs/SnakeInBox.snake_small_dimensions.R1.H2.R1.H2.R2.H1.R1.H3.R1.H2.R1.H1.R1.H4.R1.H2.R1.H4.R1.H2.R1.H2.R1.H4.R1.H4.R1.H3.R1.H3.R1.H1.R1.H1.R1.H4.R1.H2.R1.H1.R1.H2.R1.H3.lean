import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36968 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211543) (lf 7231952430489609371686) (lf 90117)) (node (lf 12013838499) (lf 139647037456438) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196232862) (lf 95663954690094) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280612) (lf 17181409379) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1384593) (lf 3342661) (lf 1153029269497610302) (lf 1384593)) (node (lf 3959791659) (lf 1144040758250029158) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 954865382027067450) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 8117306059743079727116) (lf 1859787) (lf 1859787))) (node (node (lf 936845489248256140) (lf 3391859) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959783715651750) (lf 954865381221548060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 1022421578413490188) (lf 1761491) (lf 1761491)) (node (lf 679987) (lf 990895281644732430) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 86870479077406) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 837756398552432670) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210304249880) (lf 1044959918455324698) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1153055660596461752) (lf 7010555464011580047382) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1138823) (lf 3227941) (lf 990895283926433840) (lf 1138823)) (node (lf 125905692565667) (lf 116557158711372) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 9371972905825460846638) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1022438074980466758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3211601) (lf 1153042464845299792) (lf 13624270987)) (node (lf 11068532859376786292772) (lf 783720896249823260) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140421) (lf 139646433230924) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 936852085981970444) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 113256140750876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400518164) (lf 124807187382286) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566517) (lf 675621314274443284) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241361947) (lf 1035922481221517356) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559979) (lf 9371900839435329765406) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 103365233893414) (lf 1810525) (lf 1810525)) (node (lf 1139544861982818492) (lf 1153040261929697302) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1351813) (lf 3506479) (lf 1153025970560024632) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 116557158809684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 1144013269855109172) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353597059530792) (lf 17180680286) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 43433863667727) (lf 3162463) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 95662612267036) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 1026937269984690260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 1153040261258608652) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 8925921308) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716797751741530132) (lf 126450683084828) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8117540287063797563540) (lf 1022431474555158548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800663) (lf 846773496901402644) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228112399) (lf 1135002772535476270) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021037) (lf 9371756731943835041836) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701903) (lf 1022438073504071728) (lf 69825498701903) (lf 69825498701903)) (node (lf 2105597) (lf 103364428546074) (lf 2105597) (lf 2105597)))) (node (node (node (lf 598021) (lf 3359035) (lf 972886383780364358) (lf 598021)) (node (lf 3825606697) (lf 125353386082400) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1035945568885194806) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 1153002877862707212) (lf 1007725) (lf 1007725))) (node (node (lf 1140973581) (lf 3424615) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 1026919677798285340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1144040757645852768) (lf 1712209) (lf 1712209)) (node (lf 17248690353) (lf 675618015739559950) (lf 17248690353) (lf 17248690353))) (node (node (lf 204823) (lf 139646903238684) (lf 204823) (lf 204823)) (node (lf 9002857885867424759956) (lf 9297942726354516951070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1022438071759241238) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 855765299369590804) (lf 16577667257) (lf 16577667257))) (node (node (lf 855771350710796430) (lf 1135006071070359604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 963864884700430380) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 104466221916222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 7010510435711887654948) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3326231) (lf 972880884745830438) (lf 155655)) (node (lf 8338730055520019054755) (lf 927843786880041018) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516145) (lf 8486430111093989425198) (lf 516145) (lf 516145)) (node (lf 134705812644005) (lf 1022438074443595838) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646761) (lf 3260743) (lf 8117540274411494113342) (lf 1646761)) (node (lf 12550774955) (lf 810734797835190300) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 1035930175722487866) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 7010510422517748121612) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 1035930175722176540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 1022435872064864268) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 855762000834707470) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845128286226) (lf 1035914784774340638) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11511025036863824265240) (lf 1134993975838081054) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368585) (lf 1022418281489170468) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 855787293360242710) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1153029268558086192) (lf 1597579)) (node (lf 125906229502117) (lf 126452763508812) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1144013269854765108) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3375445) (lf 140751984640088) (lf 1155085)) (node (lf 103915728511147) (lf 94563100622876) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 9371900865823608832078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 1044938477039058956) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 963886874261880860) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 1022435872199081998) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072821) (lf 7674539170375017906196) (lf 2072821) (lf 2072821))) (node (node (lf 1946329101) (lf 1144008872412823596) (lf 1946329101) (lf 1946329101)) (node (lf 103916399583387) (lf 1134993975838244894) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 1022425978204897318) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544902398014) (lf 8117306067439661121562) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 188423) (lf 3375413) (lf 891817192441036862) (lf 188423)) (node (lf 8486285992611741450374) (lf 1035944471454072916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 102261024309302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659625) (lf 846754804666581004) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370723245044590043142) (lf 3342687) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709976289488486564) (lf 95663954444316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 9371972926716181774420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927409) (lf 5534689832924518449166) (lf 16040927409) (lf 16040927409))) (node (node (lf 84023517546408279848181766) (lf 116557158711324) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 1144039658134208540) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 1044959918052671508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 846777894947979284) (lf 7986667575) (lf 7986667575))) (node (node (lf 52228882915351) (lf 98965106638900) (lf 52228882915351) (lf 52228882915351)) (node (lf 138551150198964) (lf 837764095133827116) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418591) (lf 140749300523056) (lf 69825364418591) (lf 69825364418591)) (node (lf 3416479) (lf 8117423161029972967450) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3506491) (lf 972891881338503248) (lf 598057)) (node (lf 11879653543) (lf 138547391594592) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 138546787385398) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 7010438364923710062604) (lf 909387) (lf 909387))) (node (node (lf 139277) (lf 3211625) (lf 139277) (lf 139277)) (node (lf 105015240155307) (lf 102258474139676) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632502259728) (lf 9372081023002843512934) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153052362329948336) (lf 693632414249074702) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 3825410069) (lf 783713205641134110) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796967) (lf 8412526032412612132894) (lf 31339772796967) (lf 31339772796967)) (node (lf 972895731106496662) (lf 1022407285701640218) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443580633) (lf 8117504222524730900500) (lf 16443580633) (lf 16443580633))) (node (node (lf 794655) (lf 102263507337270) (lf 794655) (lf 794655)) (node (lf 69823216705583) (lf 1135001672419639340) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 108864268427334) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 855787294299766820) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3277083) (lf 1153029267886997542) (lf 548875)) (node (lf 88253503491431971867082756) (lf 102263507648570) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 9371900848231422787630) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022431477776384068) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812045835) (lf 3440973) (lf 140750239809598) (lf 1812045835)) (node (lf 11745452171) (lf 927828389891653660) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 113256140750924) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 7674638245168773726220) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 3288702993) (lf 116553870311452) (lf 3288702993) (lf 3288702993)) (node (lf 51133264076869) (lf 140752723214348) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 1153040261392826382) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776331) (lf 783720902088310828) (lf 102815008776331) (lf 102815008776331)) (node (lf 1531963) (lf 927828391100006430) (lf 1531963) (lf 1531963)) (node (lf 14832787611) (lf 1022424878559035428) (lf 14832787611) (lf 14832787611)) (node (lf 1711436586065690716) (lf 103364160110614) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 1153042462697816112) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 963883579015348302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 927840485727911988) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 140752723771472) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 94564442800156) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114897932) (lf 9371909873022863589454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958119) (lf 855760901323079692) (lf 1958119) (lf 1958119))) (node (node (lf 117110136316053) (lf 86870478536732) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 1135023662652096540) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 1022407285298987028) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549861) (lf 6789140490831622602772) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 95666437718062) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 9371972897029367824414) (lf 102816351084699) (lf 102816351084699)) (node (lf 51132995575837) (lf 1044959919260631078) (lf 51132995575837) (lf 51132995575837)) (node (lf 140754603131118) (lf 7010555466210603302938) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 1237127) (lf 3522869) (lf 104466221875262) (lf 1237127)) (node (lf 1384489) (lf 1144030862645379156) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 139646433067062) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 6051198665889813790732) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 3490145) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 1144009971319816220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 1035945568885276758) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919785) (lf 666610816484802574) (lf 17248919785) (lf 17248919785))) (node (node (lf 118208171532435) (lf 9060483100) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 6420241643651337650206) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1022408384944848918) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 936852086518841364) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014032031895) (lf 954862085975212084) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341815) (lf 1035922479140929580) (lf 4228341815) (lf 4228341815)) (node (lf 53332690051161) (lf 1022424879901212728) (lf 53332690051161) (lf 53332690051161)) (node (lf 3383707) (lf 8117459189826991996954) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253511) (lf 3408193) (lf 118759873036376) (lf 1253511)) (node (lf 12416524453) (lf 139647037456480) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 1144040757645852726) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 846761401736445964) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 663569) (lf 3359083) (lf 663569) (lf 663569)) (node (lf 131403519221927) (lf 117653515976732) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912791167120) (lf 1022399588180606988) (lf 114912791167120) (lf 114912791167120)) (node (lf 958563) (lf 846773496498749454) (lf 958563) (lf 958563))) (node (node (lf 5973155865) (lf 86870344695838) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 954849988058726430) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 103364428587034) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 6125012669280108625942) (lf 17248886969) (lf 17248886969))) (node (node (lf 794649) (lf 117656670355510) (lf 794649) (lf 794649)) (node (lf 69823216607263) (lf 9372080991117006307372) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859779) (lf 118759873077336) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 140750106165284) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 8560118009296671146032) (lf 1138821)) (node (lf 95119098552483) (lf 1135009369605242938) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 1035923578652721198) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1044959921273897028) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3440975) (lf 8117540284307098763344) (lf 11476770955)) (node (lf 1417261) (lf 1026907583170199580) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 117654187327564) (lf 1663171) (lf 1663171)) (node (lf 2072813) (lf 8117396131735627300876) (lf 2072813) (lf 2072813))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 126450682920988) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 1022408384407977998) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019663920054450) (lf 1153049057485979662) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12550627467) (lf 954857687928700972) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957843482) (lf 9371873817837565493278) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14765670554) (lf 1044959919126413348) (lf 14765670554) (lf 14765670554)) (node (lf 139104127525053) (lf 882787996645490710) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 303109) (lf 3522861) (lf 972880885953790008) (lf 303109)) (node (lf 56628540153895) (lf 1035941172919189582) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276495052932) (lf 963869282746941492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 140752723837016) (lf 1908841) (lf 1908841))) (node (node (lf 79174300680324) (lf 3277145) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915728511117) (lf 1144008871808172060) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 1144027563506270286) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 8117450174931155845132) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087049461892) (lf 95666571690012) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 837768498751226002) (lf 1035945568885194780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134705007206597) (lf 124807187431444) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 6494001592850987663380) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375596059) (lf 95666437881902) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 783720898263105580) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980353237) (lf 124807187660848) (lf 16980353237) (lf 16980353237)) (node (lf 140204243271870) (lf 1153022670011826202) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 204807) (lf 3522871) (lf 990899682778251332) (lf 204807)) (node (lf 7046766631) (lf 1035945570965700694) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1144027563506122806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908937) (lf 7674512144379207122956) (lf 1908937) (lf 1908937))) (node (node (lf 7600842263877932630150) (lf 3457381) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 927840484519739420) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1035953265466703968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906513073) (lf 846759202847375374) (lf 15906513073) (lf 15906513073))) (node (node (lf 963857191877664902) (lf 126452763508764) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 134702591025301) (lf 783713200205316126) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1022424877619511318) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001689) (lf 1044938477575929876) (lf 17249001689) (lf 17249001689))) (node (node (lf 87421510402190) (lf 1026919680013271092) (lf 87421510402190) (lf 87421510402190)) (node (lf 4228309039) (lf 927836087681400876) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 1022438074040942648) (lf 6510338129) (lf 6510338129)) (node (lf 3260681) (lf 8560280126788628873242) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253509) (lf 3195205) (lf 127555966140510) (lf 1253509)) (node (lf 15637881001) (lf 1144039658134208519) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 1144016568389828666) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 8117261023746805940236) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3539307) (lf 14026940559) (lf 14026940559)) (node (lf 105015105904807) (lf 138546787041308) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430150867) (lf 1022413881831981068) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 1153022669206519822) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 963857190736281630) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407757334) (lf 1144001175226859550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103971162662587912732344344) (lf 1022425977399590938) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153056760913526968) (lf 693636812295585814) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 2617548835) (lf 126452763508790) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 95663954509870) (lf 140200551768223) (lf 140200551768223)) (node (lf 64328477483045) (lf 12617277534) (lf 64328477483045) (lf 64328477483045)) (node (lf 3277077) (lf 6789194543922755797030) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 8560118003799113007142) (lf 155653)) (node (lf 11476983971) (lf 102263507484730) (lf 11476983971) (lf 11476983971)) (node (lf 139650795946142) (lf 1144009971320061998) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 17181728956) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646737) (lf 3162439) (lf 7969930293024530235454) (lf 1646737)) (node (lf 3959808043) (lf 1144052852877934716) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 9371900854828492554298) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1153011673955860492) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 963872580610506780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1022424876948422668) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 103363623239694) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 1026907585385365534) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825655849) (lf 8412553054010376405022) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 140752723329050) (lf 14564384981) (lf 14564384981)) (node (lf 1024123) (lf 1153018271696814102) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204359) (lf 3309861) (lf 103365904941104) (lf 1204359)) (node (lf 125906229436579) (lf 8926265420) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 9371981913024715604014) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 124807858077766) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 3244369) (lf 140751447769168) (lf 11476885643)) (node (lf 11068532859376786292748) (lf 810742494416699420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388872717) (lf 1144040757645852748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 972880883000999948) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 1035941170838618140) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 1022424877082640398) (lf 121510599237843) (lf 121510599237843)) (node (lf 7852564565) (lf 846761402273316884) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944730714125) (lf 1035922481355735084) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559963) (lf 963857188119035934) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767885) (lf 124807187578918) (lf 53332555767885) (lf 53332555767885)) (node (lf 2089087) (lf 990874387702579222) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1613957) (lf 3522863) (lf 1153040264211398712) (lf 1613957)) (node (lf 127005338443943) (lf 116557293027412) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 9371972909123995729972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621353596925313064) (lf 17181728862) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 81604190059559036492267526) (lf 3244383) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 927837185984806940) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364581849158054887438) (lf 1035944469373648980) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040714415) (lf 990868890144440332) (lf 16040714415) (lf 16040714415))) (node (node (lf 84022336846697872777953286) (lf 9060139036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363716796102272647188) (lf 138546787385372) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003002018649834406036) (lf 1022435872601735188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800631) (lf 7010555462912068419604) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375596047) (lf 1144009971790233646) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971885) (lf 94563100704812) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332689936415) (lf 1044959919931719728) (lf 53332689936415) (lf 53332689936415)) (node (lf 3162371) (lf 140750106083354) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335889) (lf 3391803) (lf 990900782289879110) (lf 335889)) (node (lf 7046832169) (lf 126450683084805) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1144031961552699446) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 5682272791614206427148) (lf 893003) (lf 893003))) (node (node (lf 139279) (lf 3457383) (lf 139279) (lf 139279)) (node (lf 91277957943850287122137102) (lf 1035926877187244060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 1144052852273938528) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153052362330144976) (lf 1153003977508569102) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 3825410071) (lf 139647037456412) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 9371729702649489375262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 124804636852246) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985321) (lf 1153025968144105492) (lf 17248985321) (lf 17248985321))) (node (node (lf 253981) (lf 1144013270325116980) (lf 253981) (lf 253981)) (node (lf 8523341855) (lf 9371909854331165917228) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 124807321976894) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3162395) (lf 140750106181670) (lf 548871)) (node (lf 1351717) (lf 954865384510095418) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 9298086850338686091310) (lf 466993) (lf 466993)) (node (lf 128108474179749) (lf 1044959920871243838) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3293511) (lf 972881979425620030) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 86865042718748) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1135009369001033786) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 8117315066942334484492) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1135009369000722460) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1022438071088152588) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 1153029266276384782) (lf 2007219) (lf 2007219))) (node (node (lf 10404224882845128286218) (lf 1134993976442454046) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12416622761) (lf 1144001175227039774) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 103365099675684) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675347548) (lf 891816090379272214) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335443) (lf 3260711) (lf 1153030368069730352) (lf 1335443)) (node (lf 6641602578041397330052) (lf 138547391594572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 837768493180338228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1022438075651555408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143965709) (lf 3424597) (lf 1153049062452035672) (lf 42333143965709)) (node (lf 97318390292621) (lf 927836086473162780) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 963883576398102606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735119) (lf 140750105968652) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840614172431630340) (lf 95666437472263) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840803) (lf 116554675683356) (lf 3959840803) (lf 3959840803)) (node (lf 117112149942421) (lf 124804099981326) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 8117261028144852451348) (lf 2007269) (lf 2007269))) (node (node (lf 6241361941) (lf 810743599364210734) (lf 6241361941) (lf 6241361941)) (node (lf 105015911276715) (lf 1144001175227203614) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555702301) (lf 1022431475763118118) (lf 53332555702301) (lf 53332555702301)) (node (lf 14093884496544365527102) (lf 7010510430214329516058) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 319495) (lf 3391797) (lf 936853188714823742) (lf 319495)) (node (lf 1035920284480454790) (lf 1135023663256404052) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768159698950) (lf 1135009369000722486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908967) (lf 7674485122781442850828) (lf 1908967) (lf 1908967))) (node (node (lf 96217938927759) (lf 3375457) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 1026916379263352860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 9371981933915436531796) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248936145) (lf 6493920524759159963662) (lf 17248936145) (lf 17248936145))) (node (node (lf 87421443301523) (lf 117656670355484) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996995749) (lf 1135033558256893980) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 140752723279892) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 1153022669609173012) (lf 2089207) (lf 2089207))) (node (node (lf 52231030431771) (lf 837768495663366196) (lf 52231030431771) (lf 52231030431771)) (node (lf 138551150198956) (lf 9371783753541599313964) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364353055) (lf 103366441852984) (lf 69825364353055) (lf 69825364353055)) (node (lf 3449251) (lf 855768597904474138) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 114361826525264) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 138547525812320) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 139646433230902) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 8117243009348296425484) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 3228009) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510351) (lf 5100716060) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 124809066274904) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153052362061512880) (lf 1153011674090078222) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 5972893717) (lf 810734803405406238) (lf 5972893717) (lf 5972893717)) (node (lf 31339772796951) (lf 9371756724247253647390) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270019068054) (lf 1022408385213284378) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443580601) (lf 990873288190951444) (lf 16443580601) (lf 16443580601))) (node (node (lf 237593) (lf 8926101558) (lf 237593) (lf 237593)) (node (lf 69823216705567) (lf 1144008871808598060) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 124807858847814) (lf 811043) (lf 811043)) (node (lf 3211535) (lf 972880884611612708) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 1153040263003439142) (lf 286739)) (node (lf 88255274378863047984037892) (lf 102263641866298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 963865984212058158) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1022435875822960708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812062219) (lf 3457357) (lf 1153049060707205182) (lf 1812062219)) (node (lf 12550758563) (lf 954849988058529820) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 1144027563506122828) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 8117360102938608271372) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 117653516156956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076821) (lf 1022398488803180558) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 990869989656068110) (lf 1859795) (lf 1859795))) (node (node (lf 10671579275) (lf 94566925910060) (lf 10671579275) (lf 10671579275)) (node (lf 34638576050203) (lf 8412643126002923978782) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832722075) (lf 1022425978070679588) (lf 14832722075) (lf 14832722075)) (node (lf 14020088513050675347548) (lf 140750106050582) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1089541) (lf 3391789) (lf 140749300285488) (lf 1089541)) (node (lf 8412526040113757855876) (lf 113258623926350) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 954873085387358340) (lf 9371873829932193398836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8781695141208057757862) (lf 1022438076188426328) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1026915279751708700) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1026933971449806926) (lf 1695823) (lf 1695823)) (node (lf 2089199) (lf 1153025967607234572) (lf 2089199) (lf 2089199))) (node (node (lf 810731505810817156) (lf 94566925828124) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 1144030862041055260) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1022408384810631188) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549845) (lf 846766899831537684) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080595991) (lf 927837189676056622) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 9298194927933650157598) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 68725718556701) (lf 140752723427366) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153061708850118846) (lf 8117360110635189665818) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1368199) (lf 3408183) (lf 1044939579771912254) (lf 1368199)) (node (lf 2751782949) (lf 117656670437462) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 954876376337989686) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 846758103201513484) (lf 15638241449) (lf 15638241449))) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 98959670804508) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1135024762163822678) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906709713) (lf 1153002877996924942) (lf 15906709713) (lf 15906709713))) (node (node (lf 711652314142883974) (lf 125353251864604) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447573) (lf 774706003769131038) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 1022418280549646358) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783959) (lf 972880883537870868) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014032031887) (lf 954862082686615559) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 1144008871808434220) (lf 4228341807) (lf 4228341807)) (node (lf 6510338141) (lf 1022425979412856888) (lf 6510338141) (lf 6510338141)) (node (lf 3178761) (lf 8117504225823265783834) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384583) (lf 3522881) (lf 140751985410136) (lf 1384583)) (node (lf 15637749925) (lf 1035953267547095140) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 1144052852273938486) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 7010456379322219577356) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3391851) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155279) (lf 6442893340) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1022401787203895308) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7674638246268285353998) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 954849991347306526) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 963857187447685150) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 124807187480602) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 846761402407534614) (lf 17248755897) (lf 17248755897))) (node (node (lf 794641) (lf 8926265398) (lf 794641) (lf 794641)) (node (lf 105015911243935) (lf 810743596881182766) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 124809066807384) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 1153025969217847332) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1153022671488221232) (lf 1204357)) (node (lf 99517145063587) (lf 1135009369739460666) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1135002771931267118) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 140752723673156) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3457359) (lf 972891875030270032) (lf 13624254603)) (node (lf 24741897609229) (lf 1035914782559158300) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 125351037239372) (lf 1663115) (lf 1663115)) (node (lf 1941677) (lf 1153022669072302092) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 11879702673) (lf 139646433067036) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632900) (lf 1022413881966198798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 846759203250028564) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 963864887183458348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104749883086422042) (lf 954849988864278558) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14765605018) (lf 140752723410980) (lf 14765605018) (lf 14765605018)) (node (lf 1153060609204256988) (lf 891795195900248086) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 565253) (lf 3359023) (lf 990895284463304760) (lf 565253)) (node (lf 56628540203047) (lf 1135020364721520718) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276696404100) (lf 1026919677798645812) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273498697) (lf 1044959922884509788) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 94567463469188) (lf 3293529) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304812916909) (lf 810743593928343580) (lf 130304812916909) (lf 130304812916909)) (node (lf 61029271347279) (lf 8486529207877977800782) (lf 61029271347279) (lf 61029271347279)) (node (lf 16040911055) (lf 1153029266142167052) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087250813060) (lf 98964972404764) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1022421578950361108) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 846767999343181844) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563215) (lf 95666572099630) (lf 2080563215) (lf 2080563215)) (node (lf 855786745484361882) (lf 783720899605282860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16913244372) (lf 1022421580829409328) (lf 16913244372) (lf 16913244372)) (node (lf 17249067261) (lf 855787293628678170) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598023) (lf 3178809) (lf 107764756758596) (lf 598023)) (node (lf 3288670245) (lf 1135024762768031830) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 116554675683382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908905) (lf 8117234002149041668108) (lf 1908905) (lf 1908905))) (node (node (lf 7600842271574581174406) (lf 3506533) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637770743823) (lf 954862082686615580) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071971074416656526) (lf 1135032458745249888) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17248886993) (lf 7010438366023221690382) (lf 17248886993) (lf 17248886993))) (node (node (lf 963857191810515078) (lf 126452897726492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103915996881045) (lf 7822203200455068467230) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1022425977131155478) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001657) (lf 140750106034196) (lf 17249001657) (lf 17249001657))) (node (node (lf 104464276209814) (lf 1026919677798285319) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228309023) (lf 9371873825534146887724) (lf 4228309023) (lf 4228309023)) (node (lf 6510321753) (lf 124806918553656) (lf 6510321753) (lf 6510321753)) (node (lf 3293449) (lf 1153042461221421082) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384581) (lf 3227973) (lf 17181409374) (lf 1384581)) (node (lf 8560118009301034123428) (lf 1144039658738401380) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 7822347331036307374138) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 693631314737446924) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3285391) (lf 11879456909) (lf 11879456909)) (node (lf 105015105872015) (lf 139646432886812) (lf 105015105872015) (lf 105015105872015)) (node (lf 1745107) (lf 1022418279878557708) (lf 1745107) (lf 1745107)) (node (lf 974899) (lf 855787292823371790) (lf 974899) (lf 974899))) (node (node (lf 14563877013) (lf 86867861291013) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 837756397210255390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438565912) (lf 1022431474957811738) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153056760913395896) (lf 1153006177068728342) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 3422871587) (lf 126452897726518) (lf 3422871587) (lf 3422871587)) (node (lf 105015844126878) (lf 1144009971319881774) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731139018789) (lf 15235252318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 846773498109362214) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 1153022670817132582) (lf 548869)) (node (lf 12013854883) (lf 102263641702458) (lf 12013854883) (lf 12013854883)) (node (lf 4228325425) (lf 7822347324439237607470) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132933) (lf 1022424880303865918) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1384601) (lf 3211591) (lf 936853182406590526) (lf 1384601)) (node (lf 11745468587) (lf 774706000279355420) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 963872581281824826) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 6494001588452941152268) (lf 1663147) (lf 1663147))) (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 102261024309276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1022425976460066828) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 140750105985038) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 1026907585519583262) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825655833) (lf 9371783745845017919518) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 1022408385884373028) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 7969822184643240591382) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3162407) (lf 140750106263600) (lf 1204363)) (node (lf 99517413531813) (lf 9060483148) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 9372080992216517935150) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3260753) (lf 990910671586295896) (lf 13624369291)) (node (lf 11068532857727317475340) (lf 94561624227868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132727140365) (lf 954876377143345230) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735143) (lf 990895281510514700) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1135020364117164060) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1022425976594284558) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852564533) (lf 7010456383720266088468) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069845) (lf 1135001673023848492) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648939) (lf 1026907583170740254) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 1022421580158320678) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093884496544902529118) (lf 1044917583902130198) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3244337) (lf 140749837156408) (lf 1105927)) (node (lf 127005338427555) (lf 1026937272199315540) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 9371981916323250487348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 140753059471464) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370651179753903570950) (lf 3277151) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 954858784151683100) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 1135023662652194900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936169) (lf 1153042460281896972) (lf 17248936169) (lf 17248936169))) (node (node (lf 84023517438318590189256710) (lf 102263507337244) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447603) (lf 139646433230876) (lf 103916265447603) (lf 103916265447603)) (node (lf 9002984002601856041108) (lf 1022438071625023508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798679) (lf 8117360107336654782484) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858207) (lf 1144009971924451374) (lf 6375858207) (lf 6375858207)) (node (lf 103916332548268) (lf 94564442882092) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825498701855) (lf 140749300326448) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195139) (lf 7231979445490303877146) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598033) (lf 3440955) (lf 108864268386374) (lf 598033)) (node (lf 7046897705) (lf 126452763508832) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 125351037239350) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 6124994649384040972300) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 3539303) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 1135006070465789980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 9371981942711529554020) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153052362330144944) (lf 7010456380421731205134) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 5972893719) (lf 774706006386376734) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 810734797969588254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1044959918186889238) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985305) (lf 8117450179329202356244) (lf 17248985305) (lf 17248985305))) (node (node (lf 6509813789) (lf 1144013269854748679) (lf 6509813789) (lf 6509813789)) (node (lf 34638576148511) (lf 1026915279752134700) (lf 34638576148511) (lf 34638576148511)) (node (lf 827491) (lf 107764756799556) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 1153018272636338212) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3195163) (lf 7231979452087373643814) (lf 155659)) (node (lf 55528357437477) (lf 963872583764852794) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926021652528) (lf 9371873826633658515502) (lf 175926021652528) (lf 175926021652528)) (node (lf 130307497435301) (lf 140752723623998) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1138699) (lf 3342663) (lf 1153040264614051902) (lf 1138699)) (node (lf 11745452195) (lf 837756396002066460) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1144016568389992506) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 1153012773467504652) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 1144016568389681180) (lf 3288719405) (lf 3288719405)) (node (lf 51132995624981) (lf 124803965763596) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023651) (lf 1153030365788028942) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 1144001175697211422) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 7822347315643144585246) (lf 12416622745) (lf 12416622745)) (node (lf 977398781112287384) (lf 124807187562532) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1711436586065756268) (lf 972880883672088598) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1153035865627951152) (lf 1597587)) (node (lf 8412490009117514285188) (lf 954876379626373198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 9371783757939645825076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 124808529166416) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 3490133) (lf 140752253075548) (lf 42334217805837)) (node (lf 103915460059301) (lf 954857684640038940) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 8486466157483194499150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 7674701295563557027852) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840616371656237060) (lf 98964972404743) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3959840787) (lf 1026937269984591900) (lf 3959840787) (lf 3959840787)) (node (lf 121510599237829) (lf 140752723230734) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 693635712783958036) (lf 2007253) (lf 2007253))) (node (node (lf 6241361933) (lf 95666437537838) (lf 6241361933) (lf 6241361933)) (node (lf 105015911276699) (lf 8486529181489698734110) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057693) (lf 1022435873809694758) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457101795695841518534718) (lf 8117315074638915878938) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 581639) (lf 3424565) (lf 972881985733853246) (lf 581639)) (node (lf 1035923583082487942) (lf 1135023662652096519) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113812943986883) (lf 1144016568389681206) (lf 113812943986883) (lf 113812943986883)) (node (lf 15638257833) (lf 8117206980551277395980) (lf 15638257833) (lf 15638257833))) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 1035923578652311580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 9372081013107238862932) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248936113) (lf 846758103335731214) (lf 17248936113) (lf 17248936113))) (node (node (lf 118207768879251) (lf 8926265372) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996995733) (lf 1144040757645852700) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721031) (lf 1022401787874983958) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023655) (lf 855787293226024980) (lf 2023655) (lf 2023655))) (node (node (lf 52228882882575) (lf 98964972601396) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150149804) (lf 927836086473424940) (lf 138551150149804) (lf 138551150149804)) (node (lf 12913153249393488019486) (lf 124807187726392) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3514795) (lf 1153025968546758682) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1106053) (lf 3350935) (lf 140751448539216) (lf 1106053)) (node (lf 15637749927) (lf 139646433230853) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1035953265466703926) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 6493947545257412608012) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3260777) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155303) (lf 113254932594716) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448521) (lf 1022395190134030348) (lf 14027448521) (lf 14027448521)) (node (lf 1153051262549885104) (lf 846767998940528654) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 466969) (lf 86865042718725) (lf 466969) (lf 466969)) (node (lf 34638441930791) (lf 837756396002263070) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270018969750) (lf 1022413882771505178) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443449529) (lf 1153042460818767892) (lf 16443449529) (lf 16443449529))) (node (node (lf 237585) (lf 113258623778870) (lf 237585) (lf 237585)) (node (lf 69823216672815) (lf 9371972904725949218860) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 114361826566224) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 103365099634724) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 140748629196838) (lf 548883)) (node (lf 88255274414891845003001860) (lf 1026922978548154426) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 9371909855430677545006) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1022438074846249028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722763) (lf 3490125) (lf 8560181070686570725444) (lf 9597722763)) (node (lf 12550758539) (lf 963857187447488540) (lf 12550758539) (lf 12550758539)) (node (lf 1695947) (lf 116554675683404) (lf 1695947) (lf 1695947)) (node (lf 7315497005) (lf 1153018271025725452) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 6443073564) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972254741) (lf 1022399588314824718) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1153042460416114702) (lf 1859763) (lf 1859763))) (node (node (lf 12550660251) (lf 837764097616855084) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957909034) (lf 8486430102297896402974) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14161633435) (lf 1022435873675477028) (lf 14161633435) (lf 14161633435)) (node (lf 1711436585663037532) (lf 8117423158830949711894) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 106501) (lf 3440941) (lf 1153049059767681072) (lf 106501)) (node (lf 1368103) (lf 113258758144078) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 954862083492184116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 124809066037336) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017453136398098436) (lf 3211609) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 1035922479140667420) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784587) (lf 1035941170838765646) (lf 52232238784587) (lf 52232238784587)) (node (lf 1958095) (lf 7305793435686459179020) (lf 1958095) (lf 1958095))) (node (node (lf 954846693886673028) (lf 94567060045852) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824099) (lf 117654187327516) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 1022418280415428628) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549813) (lf 7231862348601457147924) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080595983) (lf 954858787440328750) (lf 2080595983) (lf 2080595983)) (node (lf 855787295844221082) (lf 9371981904228622581790) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718491165) (lf 1022418282294476848) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754603131070) (lf 1153018271965249562) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 1630343) (lf 3424567) (lf 140750240579646) (lf 1630343)) (node (lf 3288670247) (lf 117656804655190) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 963883575726948406) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241481) (lf 7010429357724455305228) (lf 15638241481) (lf 15638241481))) (node (node (lf 6420178585566483398790) (lf 3375461) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994343) (lf 837768490630152220) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656582) (lf 1144031961552781398) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17248919761) (lf 5682272792713718054926) (lf 17248919761) (lf 17248919761))) (node (node (lf 7895918115861830975622) (lf 125353386082332) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 9371720695450234617886) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 103364160151574) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 990895282047385620) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014031999119) (lf 963869285229969460) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341791) (lf 7822347323339725979692) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018385) (lf 1022431476971077688) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 8117540254620284813338) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646727) (lf 3547567) (lf 120958896291932) (lf 1646727)) (node (lf 12416589993) (lf 1135032459349426276) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 954865381221695546) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 7305604284502109274124) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 3457387) (lf 9731956877) (lf 9731956877)) (node (lf 131404458762415) (lf 125351036895260) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1022407284762116108) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 1153018271159943182) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 954849991481524254) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 86867861487646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332377) (lf 1022421579353014298) (lf 53332287332377) (lf 53332287332377)) (node (lf 15638143161) (lf 7010456384819777716246) (lf 15638143161) (lf 15638143161))) (node (node (lf 10625756948515482959888) (lf 9060483126) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 140200551866543) (lf 9371756733043346669614) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 120958896332892) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 1153040262869221412) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 855787295105073200) (lf 1335429)) (node (lf 125905424130211) (lf 1144016568860000314) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161633475) (lf 1144009971320225838) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3490127) (lf 1153040265822011472) (lf 10403045515)) (node (lf 26941055082509) (lf 1134993975837704220) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 126450683084876) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484325) (lf 855787292689154060) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 954876376337989660) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 1022418280012775438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566565) (lf 7010438369321756573716) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378261) (lf 94566926254124) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124557991190806554) (lf 8412670147600688250910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 120960373571738) (lf 1022413883576811558) (lf 120960373571738) (lf 120960373571738)) (node (lf 1153060609204256956) (lf 936831192174034966) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1155205) (lf 3408175) (lf 1044938479991849016) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 1144027563976278094) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1035926877187604532) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 140752723869788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 94567664820356) (lf 3342681) (lf 94567664820356) (lf 94567664820356)) (node (lf 130304007577741) (lf 95661135872028) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784527) (lf 9371972923417646891086) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 8117504218126684389388) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 98959536390151) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 1144031961552699420) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1022424877485293588) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 8117315071340380995604) (lf 2023543) (lf 2023543))) (node (node (lf 4228112407) (lf 1026916381478387758) (lf 4228112407) (lf 4228112407)) (node (lf 103916399665325) (lf 9371729710346070769708) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001999) (lf 1022424879364341808) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249067261) (lf 972880883940524058) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 139269) (lf 3277113) (lf 1044942878306795588) (lf 139269)) (node (lf 3825541157) (lf 1144031962022789206) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1144030862041055286) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 666609716973174796) (lf 909421) (lf 909421))) (node (node (lf 7600842271574514024582) (lf 3359079) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637770711055) (lf 963869282075574300) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 1144039658134208608) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17248886961) (lf 7969669057857863204878) (lf 17248886961) (lf 17248886961))) (node (node (lf 1253401) (lf 138547391594524) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 783713203023888414) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1022431474689376278) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 7674701299961603538964) (lf 16577798361) (lf 16577798361))) (node (node (lf 104464276209806) (lf 1026919680147488820) (lf 104464276209806) (lf 104464276209806)) (node (lf 8523341879) (lf 954857685445673004) (lf 8523341879) (lf 8523341879)) (node (lf 6510321745) (lf 1044959920468590648) (lf 6510321745) (lf 6510321745)) (node (lf 3326217) (lf 140747823890458) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646725) (lf 3260741) (lf 140753059151976) (lf 1646725)) (node (lf 1400875) (lf 1135033558861054054) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 7896134307331279798330) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1153006176397639692) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 131404458746023) (lf 102259682131996) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916739) (lf 103363489062924) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 882808890587643918) (lf 811091) (lf 811091))) (node (node (lf 14564139161) (lf 86870344859678) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 7600896314765679738910) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 1022435873004388378) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1108019664322756792) (lf 738672808569372694) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 11208532131) (lf 138547391594550) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 837765194645454894) (lf 139650796044462) (lf 139650796044462)) (node (lf 64328208785445) (lf 127555966140515) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326229) (lf 8560081975002093977638) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 855787294433984550) (lf 90119)) (node (lf 12013887651) (lf 927843786745823290) (lf 12013887651) (lf 12013887651)) (node (lf 516153) (lf 927837187193028654) (lf 516153) (lf 516153)) (node (lf 130307766132901) (lf 1022435875420307518) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646745) (lf 3227975) (lf 1153035866567475262) (lf 1646745)) (node (lf 11611234467) (lf 783713199668314140) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 1026922976333529146) (lf 15638077641) (lf 15638077641)) (node (lf 1071986468854513834) (lf 846767998806310924) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 1026922976333217820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 1022431474018287628) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 8117423154432903200782) (lf 2007267) (lf 2007267))) (node (node (lf 10404098780955983101962) (lf 1035914784640122910) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 3825639465) (lf 86867861667870) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 1022413883442593828) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 828744801116946454) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1153025970023153712) (lf 1335435)) (node (lf 125905692598437) (lf 125353251864652) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 98962489393204) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 140752723689542) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7453250302387237781643) (lf 3342673) (lf 1153042465382170712) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 837764092583575580) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 8486457150283939741774) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 103363489021964) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 1144027563506122780) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 1022431474152505358) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852433461) (lf 7231817312605183361044) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 1144008872278605868) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 1035914782559698974) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 1022424878693253158) (lf 53332555767837) (lf 53332555767837)) (node (lf 14093884496544902529086) (lf 140747555454998) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3309873) (lf 882809993186279486) (lf 122887)) (node (lf 783718705347707014) (lf 1026937269984591879) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 9372080995515052818484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 5460875833932270125068) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 963865983540641820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929432590) (lf 1144030862041153620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040927441) (lf 140746884366348) (lf 16040927441) (lf 16040927441))) (node (node (lf 84023517546404981246148614) (lf 102263641554972) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 1035953265466703900) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 124804502634516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 1153018271562596372) (lf 7986798647) (lf 7986798647))) (node (node (lf 17044242358287) (lf 98964972421172) (lf 17044242358287) (lf 17044242358287)) (node (lf 1135011022429913260) (lf 1144008871808253996) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418639) (lf 140752723509296) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260675) (lf 7674701303260138422298) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598041) (lf 3473723) (lf 140750777450566) (lf 598041)) (node (lf 11342766245) (lf 126452897726560) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 126450683084854) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 846759202713157644) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 3178857) (lf 5435957263) (lf 5435957263)) (node (lf 97318524510375) (lf 1144013269854748700) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 9372081021903331885156) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1071986469257216176) (lf 8117261024846317568014) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 204821) (lf 783713205506916382) (lf 204821) (lf 204821)) (node (lf 9002857885867424645268) (lf 810734800788160542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068102) (lf 140752723296278) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248985273) (lf 1153029266679037972) (lf 17248985273) (lf 17248985273))) (node (node (lf 253969) (lf 1144013270459334708) (lf 253969) (lf 253969)) (node (lf 69823216705591) (lf 1035922479141093420) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 124807724630084) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 7231952429390097743908) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3244315) (lf 1153025969352065062) (lf 286731)) (node (lf 55528894341157) (lf 963872583899070522) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 954858784957300782) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 1022425980218163268) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1006739467) (lf 3375437) (lf 990896377935134782) (lf 1006739467)) (node (lf 12550791339) (lf 86866519113756) (lf 12550791339) (lf 12550791339)) (node (lf 5167996995) (lf 9371972912422530613306) (lf 5167996995) (lf 5167996995)) (node (lf 7315693613) (lf 846773496364531724) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 3288703017) (lf 113254932774940) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 1044959917515800588) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 972855591146553358) (lf 2023635) (lf 2023635))) (node (node (lf 10671579283) (lf 1144001175831429150) (lf 10671579283) (lf 10671579283)) (node (lf 101716906541208) (lf 7896134291938117009438) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832787659) (lf 1022421580024102948) (lf 14832787659) (lf 14832787659)) (node (lf 1711436586065756252) (lf 990895282181603350) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1597603) (lf 3326247) (lf 1153040263674527792) (lf 1597603)) (node (lf 8412526037914533249156) (lf 963883578881130574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 98962489573428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 1044959922079203408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 963864884028997660) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 9298122896727891165262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 8117423153333391573004) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283283) (lf 86870344319004) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 1035944469373550620) (lf 12550840499) (lf 12550840499)) (node (lf 134705007239381) (lf 1022401787740766228) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007221) (lf 1153006176934510612) (lf 2007221) (lf 2007221))) (node (node (lf 51129237020685) (lf 837765197128482862) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911211163) (lf 9298185920734395400222) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718556749) (lf 124805710594086) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304358953151) (lf 846773497304055834) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1171591) (lf 3473717) (lf 990896384243367998) (lf 1171591)) (node (lf 1035923583015338118) (lf 1144030862511161428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393151171) (lf 6443073590) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908965) (lf 5682263784414951669772) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911371) (lf 3473761) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 1135002771930857500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 1026938369496318038) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040730801) (lf 8117234003248553295886) (lf 16040730801) (lf 16040730801))) (node (node (lf 118208171548823) (lf 6442680327) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 1144052852273938460) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1022407285433204758) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023639) (lf 882808890990297108) (lf 2023639) (lf 2023639))) (node (node (lf 87421577519247) (lf 927840488210939956) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 94564443062316) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 1022421581366280248) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3547567) (lf 8117450182627737239578) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3375425) (lf 990910677894529112) (lf 1187975)) (node (lf 11879653541) (lf 139646903238752) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1144039658134208566) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 6789095450437302304780) (lf 614443) (lf 614443))) (node (node (lf 401425) (lf 3309929) (lf 401425) (lf 401425)) (node (lf 97318524477583) (lf 116553870131228) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 1022398488668962828) (lf 14027448465) (lf 14027448465)) (node (lf 974965) (lf 1153012773601722382) (lf 974965) (lf 974965))) (node (node (lf 729113) (lf 86870344515614) (lf 729113) (lf 729113)) (node (lf 34638441930775) (lf 86866519310366) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108003719927611542) (lf 1022418280818081818) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248887001) (lf 140747421237268) (lf 17248887001) (lf 17248887001))) (node (node (lf 794653) (lf 116557158711350) (lf 794653) (lf 794653)) (node (lf 69823216672799) (lf 9371981911925203976236) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 124808529936464) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 1044938478649671716) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 846777896827027504) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 1035930177802911802) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 1026916379263762478) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 124807723860036) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403029131) (lf 3359055) (lf 140750642462788) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 86867861291036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 1144030862041055308) (lf 13893197963) (lf 13893197963)) (node (lf 1941733) (lf 846777894411108364) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 125351037075484) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 1022401787338113038) (lf 51132995510293) (lf 51132995510293)) (node (lf 1728691) (lf 140747018584078) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 94566926090284) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 9298086841542593069086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14765670602) (lf 1022438072698765348) (lf 14765670602) (lf 14765670602)) (node (lf 141304224522429) (lf 855766398881218582) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 172037) (lf 3457325) (lf 855787295641944120) (lf 172037)) (node (lf 56628003282983) (lf 1026933973664432206) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670170696942895236) (lf 9371900851529957670964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 1044959922616074328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774698310208405636) (lf 3227993) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 1135001672419213340) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784583) (lf 1135020364117311566) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958063) (lf 7969876222341210996748) (lf 1958063) (lf 1958063))) (node (node (lf 7822230218758660702340) (lf 95666437472284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 1026938369496236060) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 103364025933844) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 1153011674492731412) (lf 16443547861) (lf 16443547861))) (node (node (lf 4228112411) (lf 963865986695086126) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 9372080983420424912926) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12839492374438441746460) (lf 103365904982064) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 140754603065534) (lf 8117396139432208695322) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 139271) (lf 3473719) (lf 972885284268736580) (lf 139271)) (node (lf 3825541159) (lf 1026938371710943318) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 113256140750902) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241449) (lf 7231790286609372577804) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600770206283894702214) (lf 3424613) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 98961147199516) (lf 26941189316623) (lf 26941189316623)) (node (lf 936862535504150670) (lf 9371981935014948159574) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17248919729) (lf 6789077437138304417806) (lf 17248919729) (lf 17248919729))) (node (node (lf 963853893275631750) (lf 126450682527749) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025317) (lf 6641611579735509680158) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 124807187447830) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001705) (lf 103364025892884) (lf 17249001705) (lf 17249001705))) (node (node (lf 855771350710796430) (lf 98964972765236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341883) (lf 7896134299634698403884) (lf 8523341883) (lf 8523341883)) (node (lf 6510338137) (lf 1022435875017654328) (lf 6510338137) (lf 6510338137)) (node (lf 3227913) (lf 990876586725834778) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187973) (lf 3178821) (lf 140752253845596) (lf 1187973)) (node (lf 15637815465) (lf 1144039658604183652) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 102261024456762) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 7674539165976971395084) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3506539) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221903) (lf 126450682740764) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 1022408384273760268) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 828740403070435342) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 963857190602063902) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 1134993975837900830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 1022424877887946778) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153056760913527000) (lf 8117261029244364079126) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1335331) (lf 125353251864630) (lf 1335331) (lf 1335331)) (node (lf 140200551866527) (lf 837765192095285294) (lf 140200551866527) (lf 140200551866527)) (node (lf 64328477483077) (lf 124809335242844) (lf 64328477483077) (lf 64328477483077)) (node (lf 3227925) (lf 140748494979108) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 972880885416919088) (lf 1597573)) (node (lf 99517413499043) (lf 1144016568994218042) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 8486529190285791756334) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3178833) (lf 990906273539784784) (lf 11476787339)) (node (lf 59926403915789) (lf 1144001175226662940) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 138546787385420) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 882808890453426188) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 963883575726948380) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 103363623280654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 7969669061156398088212) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378253) (lf 1026915281966759980) (lf 1946378253) (lf 1946378253)) (node (lf 105016045559987) (lf 9298113863140357341214) (lf 105016045559987) (lf 105016045559987)) (node (lf 14094516378) (lf 1022418281623388198) (lf 14094516378) (lf 14094516378)) (node (lf 1153060609204125884) (lf 972859989193064470) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1220741) (lf 3457327) (lf 140750106329144) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 963886877416013908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 1135006070466150452) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 127558583386206) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3342685) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 837765192095219740) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 963886874932985940) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 8117540246923703418892) (lf 17114718415) (lf 17114718415))) (node (node (lf 30238650327059) (lf 98965106622492) (lf 30238650327059) (lf 30238650327059)) (node (lf 11363716797751741530148) (lf 125351037239324) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9003002018649834406084) (lf 1022425976996937748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 1153012774004375572) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375596055) (lf 1035923580733145134) (lf 6375596055) (lf 6375596055)) (node (lf 139100906021045) (lf 810742497369554988) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701911) (lf 1022431476434206768) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105599) (lf 990895282450038810) (lf 2105599) (lf 2105599)))) (node (node (node (lf 335877) (lf 3309881) (lf 140750643232836) (lf 335877)) (node (lf 7046766629) (lf 125353251864672) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 117654187327542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 8559955859918876213260) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 98962489376796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071970524325265550) (lf 1135033558256894048) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15638077617) (lf 8117243010447808053262) (lf 15638077617) (lf 15638077617))) (node (node (lf 1677910037) (lf 138547525812252) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 8412499010814847860766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 8117423157731438084116) (lf 16577798329) (lf 16577798329))) (node (node (lf 104464276177038) (lf 1035926879268028468) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 9371900847131911159852) (lf 4228243487) (lf 4228243487)) (node (lf 6510288977) (lf 140752723574840) (lf 6510288977) (lf 6510288977)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253521) (lf 3293509) (lf 882809986878046270) (lf 1253521)) (node (lf 3154485291) (lf 1144040758115811430) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 927843784262795322) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 846766899294666764) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 3359091) (lf 14027202705) (lf 14027202705)) (node (lf 7010555477762724118670) (lf 927843783054671900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 124807187365900) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 972880883135217678) (lf 811059) (lf 811059))) (node (node (lf 972878684850667668) (lf 86867861291015) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825655861) (lf 7822257243650597011486) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438467608) (lf 1022438072027676698) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153056760108089528) (lf 7305658333195195957270) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 11476967587) (lf 139646903238710) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044446) (lf 9371783754641110941742) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280644) (lf 127558584074344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 1153018272770555942) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p36968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c3eb806a9037229c0fa886d1035482e274920b00d5484e0359213042148fe46b8909122948f691a857ea47705d4045523985da092291bc55f03bd48d645987ff92161ffa480c91312021c0a90ec1f5243a200a919d233025222d43fac90d0fe948ce2368580a46348643ea522f820a0512916c44119c145860bb81528fc345843f0522b88b6137a914c377244f248c42ac90910a9240e48489030e05212e489884aa44b1fb445bc907116d488e40987e992161fa2910c1f5243f22dc90ec907102d312e1eb83dd1895486e8f488669143228490cc90d0fc1485e2428776a42b01244008144a427207c3ea52118b021f6603587d91171482e90587d6a41f11c40b785df0b0213ac906c8b72417241c4515209863e022a903c04f061120864838820a40b29dc53d808aa40703e404550c3a1861032900c17d011547fe15c83caa3fb0c5c8fdc6b7060947e6280841b08ad152612d82108a8315043848548a3ef1a4c3c851958d8246528fac78707ce23428e7c749239d3ec62dc8fb0915f2424457489d91a622728f9c48523e305f413a91ef81fe022a8f6c87510d547ae42b91e991fa238a8b8c78707ce45c2170c30d05c1479e3c3832907ca0e528f2c4550c5d478e48e886123c31e143d386fb0729477e884890ea3bb167c38787b8a3b71e1c1e89170a3b31e7438583b2a3af460c3434897923e225a8b9c5e722e5475639f86a50f49474e07b80d6a3a31a04389859ca39f05041bd51cd888218728e5c1a103563c928e4c0ad085212ba8c6c483011542f627086390dc542de85b83b9217a0cd48c651c79026202e485880aa38b1f6403550b78d0a0a4c14a90b690bf231c42f51c391ea19c28e0c6b30f6146fe34d8495233d46f60a08fa6a3771d4c3d851b98f061d043d451b7877646d638b8335066e46268c4859ea36713ec2cb47c98f9224428d8c71d0fa31f44487878ca35f0a3c34351ad81a6136a3d5c7850f5546ae14a8199077146a635587aaa34f1acc3db51a59222244c43851a38d6a4522468c7430f511f363e688d0a32f04540ad44ff8d26465c3d244fd89fa13fc018456d87ee1ee22b4c56d0e1e15a28d0c6ad0f0a1d0c1f687a6a33f1ad4343519d892e124c018478b8f0a1e2c8cdc84323331e1439f86a50f4d18862f386208f2b1c7c3ca519790861e428cac3f50f65464e13682670c2546462f785f3049123c63e888f10ce1463e338890f123e23c28c6c3372313126c8c4518b814a065c8c4c4990061461e1e086a1059146164708922a30717c42f98030a3031d042e387a4912723f4449517f831a0644018517d8f0a1e9a8bdc28f22d945e6102824ea2ef034c14783f3060945d60ca90ca908745ac48e47cf8f9e210a470c90911c145ce2208620a2e30ca41ca516f89ea155a8b6c195077542c627d90b08f4b1e143d24fb18e661e6a7c0c0dd01b6027407b8f8103663ec28b5c91f121d20fe47e883ea2d3091c35e824aa2cf01ac42e87d991f61f62312c41308b10bc6029862505e209221b3c04104ce07f4117435d86ba1c2c1b3516580a609a41768246816f00f415c80b6a2c71fd48b0c90d1029062e28085988313062c0068188a2bf044c0888718a2bb0cbc1d9515b807e1cb4397813aa2b31c4438b8566a2af00fc0bc808aa2ab18a423e913aa2a717bc3158686a2a307f4116514f8e5e0d828a6c5ed0be210d28a5c26904ce0b228a4c2890d0d451e0be8489228944ee029913aa28b014c135808aa287043c099514187f61b041ff513f821e05e4099513d81060204037913b849600bc22d513980aa11f40455137857e44ba89ac72f06c944ce0878355026544c61d1819aa25f00f405b481f921a207a895c053225544b6133805303fa092a895c24b003a022a894c05304d20932003c011000e000403584430fa6220e48588828f97083c3e551278d3a1cc43ce5125890e022a891d11d0f264486487911f8fa2218447f83950cda1c0a88ec65f0cca1c0c1ca911b9206242443250f3821a04e241ac78507d643cc86f87ac8f9716c42148723015a179430188d70f9620d44489119a1b219bc257511780fe163288ac8950ce21f3447b511389ea15cc2ab51118d86137a887c18f032600c2886c501219a167c885c49908b1442648f8860873b1e141948743073a437c3d35107a1da1782882c4e3091a12b2881c293052a42d685a859ea203113c01850d98d2a436286ac5e50e4a1a3c86a50ff865e0d9287ec1db05e6076287dc5730bc143e62f68610a1ef200c48387eca1eb082c18582a0a1e71e141f5818321e30a041cc48738f9e21ca877c4810eed43b686088caa1d71e443328394a1d31404873c4950b2d439624a859ea1c71c84349878ca1c313ec2ce50db8f0a4382431c78521b61f4448790d110c61f2449090e18f521eac377865d0f1943461cb86f521a1437e49090dd9226218a86dc78510c224741cb86fb0f51436605682a4a1af0c9c1ca50d5841e180a869c4e30bc143461cc86650f19227e3f4890b113d433e0ca90cd892a432e280859ea1931e14356827f0f4e23ce3388921122623ca863c41308ee1cac3968436a18b0c3435683e1081a1e9c861c86f2183247c48e50bf8e661e8285ec59d0e2e0ee285dc5010b2d42e62d1851aa16f167485ac5070a1200c2859c41908bd42c62dc8596a15f16f424684410981) (ReplayFast.packedGroup 6 0x125e014849724551e063a785690ad6106c22c477f8efe1c143c051b19d5e06a47af51a588f6120420f5195833a06a473c517b82ee05d43bd516d8eee1de40be838ea1271cb427d87189ed73dac0d581ad1cb93dae7b581a91d853f7e7ef81e303d22d0a7efcba903de2a72742c6b509de1ba252ec6b50cb213b43714a3d85020f9c8b8886b90d621d493748e38bce1aa43a388e2943b25042d989ee923b1a2c38e8911850621861f4886091c708ec30f48618d5a1f463c191e28f67179446a88490c020cfc31c837d0ef11e9e38e868b0f1b1e0c3c644c38bde4a1a0d7c7b324c61adc9238783008649240d784c30fa228544cf828107ae27dc3a1917110d621d449491990f4e29cc35585ef0c961d343189281146e1b8c31782e70996454a3e8d24709861ecc93181af00864924345871d11c61f441ee83d713d11f463c1868b0e3a1e34487891f10c20104021919b1fe61f44325909291c7498c3c1878d121e247c430804324920f3c8cd87d10bde1d347ef47d1a51e26849328a168987491c3d99263035e49543c180432492287453b89a713fe1a2c38e87d124c906be74287b324c6491c0219249007e010480684c3123a1cbc197836306fa28f44718783007e00f402089f7133e254c1ee8ff31ec63acc14e81af081a46948fb48e3a4c6238c1ee917b07c625ba471c7830e3a1a2c3c68911122621c401e804100863fcc759919b081a424c14e88e2947b0104197872f007e0d8c1be804324920f3c1f98a3d1306078c4a94a3d8f061a2c38e878d233624444898871081a0c2c94091b0923b491c3d98e85201a130c021924913b21a2c38e891d0e9a277c94889c6923b491c3d98e85201a130c1478783008649244ec871d0d161e34487891f123a498c51e926700f201ec38589c7071e0f743bc91990c96277a51ec3cf2332277c2f78fde89870a3c35b87830086492403c8077007e010403d807d13c629dc397832f06c61a2c38e8961232a45b4387870d0e9a1d3c3af87610d0e44ac53f8a5d0dc61514245830909c2293c05f84cd0b6628f43c986a70882245c44d84c2a2db0a3c19783bb12c227fc397916d131a0f6c93986870b2a1c628b6c28f065e45b28cac96107e6078c4c6500d8e9646527f0c3e32335213e427883791fa20da742c7b300f20cec03d838f24c60f347424fdf8d6e192c31882ed25013a1601f804112cf3fc47ad833d207d238e32589a08f67010c924900d11c61c342f789670f663f8493f8e0c92cf1c348e083fc91c7403438685ef248e010c9248fdf11c63a143d983f72516259c0f18936a51717bc4718e8507ee01b403d91910bde4a546d9823b2363261c0f189589fbf40342f7924700864924945870d0bde010c92491c11fbd40462208e22a01b491c0219249251a403494c87a300da007403d927f048e0ff4943900f20221ab43c1928f0e8608ec3d38a73123a1a2c8d8529b8d6a1b9294cd00d00864924036801d00f6091c94388e391c64a5e1ee83e11359238e036807b003a091c4719011937a26fc79fc68b0e3a466a471c783007e010447189df13f21cbc1978e8d0e860d8c1de837d218a2682746c03f00821cbc87f48e3a332249447e88e30e7e1ab401f803d251e08ec79f8e8d202206a44a9528f93ee1c74947500da52e01b403d801d048e4a1c021924924aa3f86036807b003a091c020804313fe270c53b8a7f07fa28741ec85e50d521d1c11d900d1fc20a0c2fd91db2436187a94bc06d00f60074123928724aa3a1294ac96f03c62502742c06d00f600741238077007e00f402089ff1386278c53f872f065e08ec1b283bd0642269c4b0830d1d0a06a479c528da48e010c924806d003a01ec1239287251a4a2e03c833b00f60e3c036807b003a091c390928b137a26b44df92938d164a461ee919aa5171c8401f803d07c24a3c1bf8f4b1d3640140d4928aa51f27dc4fc868b23354a36036807b003a091c9438043249249547efc079067601ec1c7806d003a091c4ff89c314ee29fc1ec832506fe1794354874704763f7c1ba863910b2187c43a88e4a51708ec4ac52898506476a3c7c7830f1d435e14190d6a50f192c3a69256a50b0aa43435283846a0c2c16f52818c961ac437251e38f1a45ae8b591e2a4fb49f48295093a12617ec840489b91fa226a93fc3e107ae26ba93ec5fb208d49ee0ce81a91ce11f463e88860a4f3246c439840ca3371e0c8cd878ca467145491952778ab21c6293ac1e3131549a61079268a4e700fc01e88f59a7606a4680449d8d1a1c942f2878705060c9c1ca886110ce247c47e88d511ea17fc338849f093a341a938c3390e3149be4949198a4db47ac930526b87960d72934c68f0bca1c94192837f0c020cfc46cc8d911fa213a933c3cd0765499614091daa4c700f40208317050a0b2a926c30d24994986192837f06e9446e88d87029077247c41d525f841e363292ec2531b6148c6918806aa4b70bac17983ba8f671acc3d95259807a0104372867f0595400601f8041024a0f347994fdf8082010c7ef90030bf6400292bc6b10c6149563a591c0a4a7442443752518b4643ea927c03f008615142a385710b421782808c5e50082010c7f1861f0bf64042926c27f05bd492e2dd90e8a48f491c53452498bda1cac3278610a48f07bc4ae52458b06159a921c8fd11b14906352861c8faf)) (q (ReplayFast.packedGroup 6 0x4c0e1f191a8a603191c3bb50b1a16219dc7d852ff8e324bf620b8432a5f71d4435c87b0a5f31a4c3c652f790ea228a466c8cd11961f2486092f58f2619743d252eb8c8e18d631786350ce61af48c9d19325d6091a979c4fb0a7d4bc6421878ca5df080411552ed915a2462975c1fd0c254ba62098456a45f16a495184e3245e2462973c78d23be0e5a972c4f90a7d4b8e1368246a5c3457c1a48132a5bf14547b752dd88562204035465588f611f43bb46118caa184296dc90112414b6604e80d4a5af1ca490784890ef54b5608a92d382ea054a968c275071d4b3e3ea882d04794b361828307051a092a965c17902654b2619383968f67083c3d952c7813a0372962d15f0265499e9339032a39b1a348e652c38d261e4a85cc4290ae613d439190b8a5831f143f552bf813a035a95ec5710efd4aee24a90b0a57316a4959c6910f214a9e2ff851b115a236a951c5a9250f1a443c9490b89c6242a920c2830f26477c1cc523981f2036a917c7cd0bc143ee2d290faa41f1ca43bc51f7822a054a8e6c4290bfd470e3458792a21b1d2c8864899913246564578556a26703dc06d512384fe235a26bc67d09ad4476209845aa21b1afc3d847b38e4a1eca800c33b20013e060d88f8089ff1e0c27f50f18f06448a875c78321d5435e02792b2862b0c5495150d18bda4a1a24bc021092d1986330911ca18b1e0c86850af8f0a4312308c5ed0c21247e078920e92271d148e6490d80aa44321cec3e70739242e35390ae9213179c953490783564652482c78721ad23fe024922e91fb179c92048fb80a648e247cc78721e1152601c854891ef1e0c8fb48ef82ea0e3a468c78511a123b60bc913291d7025c89843998f0e0e622ffc5e50bfd049e01b81268c3b179c30e42138072084a10ac0390429084601c8210885b00ec216442b807610aa217c03b085d02ce01a80b2815f00d405740b1806a02c205ac0350169051e0248146828b01240a24149809205220a1c049028504ae01b812a8187011c06140c7808e031a062c0470189032602380c8847f012c11f42418096090211ec04b047904b601b812c842f00e410b4129806e04a2222c04d0889111e026844688870134221444b809a112a224c04d08911ea63c287a88c3f179c30f4833922620ca3eec91f0fb9237648f88dc802f23ec00b487d91f621f2415c8fb10551f9647d87e491a723ec47647ef91f61fba452c8fb1149222647d8888910f241c475487b920e21ea414c9071051200e48388028fef241c3fb4875920e221a42cc87510b1214643a8850907321d441c48b191a622c2456c8d311592256469889491af23f48e1484d92122132455c9091155232648488d690db21b446448bf90da22fa440c86d110122f643688bc914f21b4453488d90da2232463c8c711dd211e4638846905b231c4164823918e208a3e2c90d0f8921e64868878901b243440647c392161f0a460c90b1181209648588248e07241438147dd91fe1c0a338c8f90ce11f6e47b867080d71f7403547d58fb601aa3e9c7d500d51f1e3e9806a802f1f1c00b47c58f8a005a8d4c78523510e563c38394872f1e1c1cb439b8f0e0e6a3c9c7830f251e463c187908f5b1e143d646018bca1802301c5e50c051f2e34a87caa217015488552a180aa4a8294ec04f253949be34d926ea34b17c48d2516180a245828e9c04f23a5495e2f79256a3f301548fc51fd850a47f28bcc05322f10bc613482f0a2d3014c8b440b781f602da8c9c5ed2325189602a8624a30f0a248c351778d8645da8cbc051232d46063559180a2a3099c8a8513f807e44fa8aac26d22a9450e01f9142a26f025c89b424780a6091a124c0530491092e029824a849f014c127445b80aa116a22fc05508bd116602a845888af015422b445d80aa1172859c05521650936029824c845b010411640bb807a02ea05cc03d017108262f98208883f17c420f4139807e04e209ac03f026904ce01f813281b3013c06c40dd809e037231bc5ef0c6d43ce01f90f282ab01440aa415780a2055a0adc05102b50566028815881b7013c06d40d5809e035206bc04f01ad02f601e80bc826f00fc09b415380a2054a09dc03f0275184e2f686128c2b17b430a46358bde18d2319c5ef0c6518c62f786308c5f17bc317422b808208aa119c041046508be020822e846301041184435808610d2219c043086510e60218438886f010c21b443b808610ea871c78321c5185e2f68616a54b013c95252498d2e4922931c69b24c546460299190a29b010c8a650c78086431a95bc67325691f0e3e18016a56b1d2c3d852b381aa027c050c0a10d0d106e22d85f108361c62958c683052a0a4c38c92af8a06141401852ada0da177c83952ab8d064aaa919c16b007648ca955c681014e460a954d03f08164092953c6a50c3d4a9607c84cd25394a8e14280f901fa0c0c89682caa543132c885529f8e0e1c343bb529d8142035a94cc04f00a60c0a948c72b251f17b4309877904e245b2946c72b0c9e1dda945c68f041e0a828f2c74f0d6a17bc32591e48f031e0402a8568a50f17cc341822f059549ce24684e3098949be18f8e84a4cf102c82250efa1de17042df8caea1df32dc2e38cd28c231cac87786109f733ee420592479f6a067c74a4fb99e9606747dc522b8e9e15ac384877aa3c71d3c39685830ef5) (q (ReplayFast.packedGroup 6 0x45f48cc87a90d461aac56685bf15862b1c98286db26c54c168cc87a9159a16fc56384952609525e07f8320a92b45f43358394a927082c10786131595524635991baa91f23c4418548da78a0c9499345ff8bfe12a4a45c89511b552261398232a90f120c21d5193a3262b22a42c4830869520e323877ca4ab11048c085c7124a226c2605193a3262b443df919324aa2b42a40c7bb0f6151f63dd91c0a8ef51dc55f510d8f764432a3dc37d0ae21dea929d253081951de9328aa0a32751f456587251576464c567871b0f821a643ce947b078651dc550547da3262b3c34e947d15761c9c5628fb123261f04567547f89f61662a3ed193159e1a74a3d947715420f0c3e09126a8f7464c56786ef0e361f043ce83bf157e0f5c3d4919928f316fc2e08acd158e47945615477924243748c98acf0f821bd438d879d077e2afc1eb947585020e528c9cac10e361c7439085a915962aec8c989210f921a5c3278613045223dc55051938e3a2b2c2f6872115761c7c562871b28ea475456686470d2e464c2615475926e24e42df85c50b822b1c5438ac30e9e160c866819321260cc4880547385022a82a38c3dd157951be24c8434a8db1c441af546b8b6a3002a34c32f21fe0d7c0bc8134a8cf43048be54658b521e42a31c74315795186387877ca8bf12548d9545d8a021c6299cc69f26711e562d28794a8b74fcc8b054598cb606bc04553f3822e04643b4c76927e505360158025029a4e5aa2bc2dd047951560ba876d0ec2514e0ab94518232045c38c544f812a513607a80b8a897110c3f8c88d0fe1512614682450d7a0c02a23c515288b0414095481b81e2206c273544386620e3a417c61b047e1124446882ea88300d407687c6a87f03a401a8049020a1f4c3fa943c8da706a405a46c78da61b1c343543d835204a2a1dc107033a04a2a1cc355026d50de39c861689bb223440444d789ae1372a1ac6b90f71211e3ea8847062550ce1f083d307b23132a18c5df2151503ea07881ca85f10ac44087e6a85b121c2428089010e0e3c3978776a857050c009823ca8531c143878542a84f1b041fc87b6a84b22043fe54238a02159aa10c11522c1507e298941da70a04d4397915ea83740cc2ec902ca83311a43eb54178e421e32a0ac6770d0a0b22a09c25d007201240b191c4a8231634396874d0e3114ce29285330e31502e0af8105039a04a4a0580c48c0b181421a540f904a08faa06c5310a4e165aa05c7f70fd950263058436a80f182c21a540582361c62a01c10502515006100822ea7ff0d3c09946098c1208ba9fec267048d4fee29a8134a7f3049c00680aea7ef157c0ab53f58e56184a9f9c75d0e314fc60878134918b1fbc46253ef812e02e29f6c45927d71d542b553e98c8a11629f3c82510391fee41187faa7cb0dc40fc8240a7c7104c88e8647086d4f8604780c501624f7e90c87eaa7bb049c9bd8144818f023c06353db8a6204d29ecc10b030e0514401880ea7af061c40587dea7ab025407a80d6a3c3430488491e090df21c443790dd218247829e9c78727a2235c433892523c14f4637b86ff279f45f49e6d0df07294f2e07e80b8a2034abc9cb856702a244029e4c26f045d4f1e138822ca78b0c949e1c37f067d4f0638f85a50f1d4636021918ca77f47140358805111a051c00a8442a77b11c42ef80f124154eee1fe80d307fd4ee647b91df24c941a683885d920d14ede39d84fd0a894ed688d8904a7671bec1ca53b1865231929d7c10b02854eb614683fca757024c06253a99006050a79ac037007600e479a53a78d5a0a0c3e853a588e238ba9d1ce1f1b5a186c71b53a18a2604a29cfc8230fa94e763ea88c70c854e6e280856aa7331a4c38f878c90db21b44045397a55e15aa9cac73f2332461447e53938e221c5c2b55391823e00c288ec47722394e3e0fc8210a71b0ad4116538b85e603dc19053898e3a1e2a9c3c2ed26494dfe144937f09d54e160bd813aa7070a241db5381906e43629bfc70b07714df6093937b8fea20029bcc0f501794dde4268340a6eb1c9c9b9c37f064a4dc6092834082830f6c0a0536f84be4712961c71f25854d2e346934a8fcb1f943fc536da38a4db20a0c1410e924da29b6c8b90af9228695883b289d71a841e0879c816703b427588a101654dae08a8154a6d30dfc1928376a6cf1cec38c53658d764d8e3aa84550c5d4d8610787250c014d7e1f788d0a6bb1bec3d6535b8d5a1eaa9acc71f0f1d4d5e39a879ca6ab18e43005353850a0b329a8c28506094d3e1428686a69b083c19f534b8852180a9a4c3a70e314d1e8ce8686a68b1d5438c53058d764c129a1c73921f14bae39592eaa6831c84961533f8e421e4a99ec17302a54cee19783b8a67308a4309533784760b7a99ad18511c547ae8f58374a667179c3a38902a2471abc89153318e421e3a8f3c28123cd4cbe3ee890ea65b1f5c3f6532b86520e5a994c17702b14c9e4288702a64b09ac12651d78332065c1d791d6a647020c21a53218e5a150a98fc183072d4c0e19783609f3f172c9814f0f9f3e06ec78742c185821a1a98ec5c50d5646a40e09272a6371fd43e9531984521a7c30b5317877e1e8298ac6c30d0d4c4e27a851aa6230e8c1ff530f865e1c62986c68b0e3a1e4a985c28922b94c2604c912ea60f087c16452eb8e9a4baa982c45509a9) (ReplayFast.packedGroup 6 0x44ec68581a91a8944ee0d581ad19dd37661eb913a9b8337742058dc29aff36242fd8dd094cf37642058dc09423284468581a9033e3514a318d7e942306b40d081ab19e6518c677449d9422127453350d184763692533c3d71c19195607e84f0893b0f0c386867b0d0226e424e807d01124b5c47790d10caa455426a8a66a3e7196437151558e1a1c1c24392168cab1c343838654a1a31c3438985850ad5299e72189b90d021c4c2cf8a6714462e8c771c5c71721288e0c98a2294cf1724526c5cb195526e6386867b0d021c4c2f78051009e0154533856f09be29545268a34893b1e8c1e083ff078617b42f9849d13722996138822e937326e424e86a10f460f041e1867b0d060b2c374870d0cf61c1c07e84f101721b949dd8f0d012e45ec0ec4a23831e460a4dcc3c10f464af224ec3cf14221a843d183c107861c3434185ed0bde17cc90786391dc608bc868803d14ca297c4eb926305961a944dc86df093a288a771c70d2902483a508c6a10f460f041e1870d1422284c7718b8122aa47cc90792d721a2520613b93f79bbe102c6e350d18e0e1c343bd867b0bde4af486886e901fa13c404580b90b0e034424b52bd862e0ff28f9ca1314221c3433d8707257a1ddc37191f30dc94af6509870d0e261c542f787070cb21dd413c88ef0ad6321420d92bd2673388c71a85511ac54af6642867b0d021c4c2e38c7f0b3e074c26f51558782383489dc3dd1891404618b86e49dc7078c5824ed387821c3433d8ed329023232769cee31da62d12771cee31e33060478ac6810e26167a771c70d0cf652047714f0d84f20e3a771cee31ddd3c2e0878ef9812e460a777c6810e26165a771c7971b061e5c1e18c41064e1a8477192c90812101c6e38ddf057244fc68881a91a953b8e2f68cdd18821c94386870710ca2134771834106fa1dec6a58eeb8a624e12771c1251f62331a769c70d0cf65202526c5c72021276e04a80b88c5b1ce499c400b8092002c771462b8fb215e2005cd2d009a012c7868eef0c5618a4316800b0eee1de42af945493a7081419c487d8d3e43e2315c04b1dde01347868d2d0c56092c01582050016533c89d815680171cb4005473582ee4fda315c04d1e1a0224042862b1e22157c22d802d02ad18ae0258eef04d609b495e405b821a04ca02cc73b299e0d248f1400ba98e0134786800b218e3c2a005d1551da60134786862b0abe3c4478b854b298e012c77785150016274c2eb89db0bea0d9c77585fb067a3c643b58ef8801714542a5800b0012016402d833b0e6a04ac52687f90ffa21f445e842b0af216a42dd8f14a2ab531c39790f2948f104c21b49db8016016402d8579085e21f445c462ba98e012c777804d1e1a455478c89db1e22291c043808902ae00ac086862b0495291e4ed8f11009a3c340258eef22aa3c6452394c902ad291ea63804d1e1a00b4015810d08b618ae769804d1e1a012c777862b0e0a1cbc863872b29223c2c77585150bf6291a4edc04d1e1a012c77791551e32531c0bb8157021a1cbc863876d0e563b4c7858ef906ce3bac19e85fb13b5531e0258eef009a3c3469694c702ee157c23d8157005a5144316845aa99b125426d54c7809a3c3469694cd299e531c0268f0d009652c477754cf8ac6159438c54cd80963bbca66804d1e1a0814a58824aa99b09a41358ef508163be2a65c8150fea049aa63c04b1dde0134a638f0ca277021c042913aa98f4554a6394c982ea1dfaa63c15722aa00ac3bf94c584d6092aa61c10d02e6055aa58c6290c5a1ddaa56c1fd0455524e07d912e9ff70b747fd5491845e0d9c1398630a9130cd414983b2a8c705ec8a153059d4e3fb414e9022a19f1d6c3b3871895971b64367868683c3014402781e0958306548da8aa08a37146ca56456da2060ee228dc56d15a22b248678ac10a3651c48484aa1832a440c1dd451b8ada2b445648ac1219e146c5638741079e1ea455e8923124221343e494b12912464c34c83bf07821ca455d8acb1542524c9e24ac18a362b1c3a0893712721f045678195220646d41dd83cf1582210c98251038d0a440a2b6c6b3295a1d2c2b6451b959251dc56890cf0a36243c86091d528c62b3228dc51b29132b045675463a3ca2b0c3559462a8ef1efca48451b8a362b443de94908a372b2434c90cf0e9e1f0439494bd0f361e742d083bf292e2b348ea892311562134565877728ee160c28d8ac495972aec550864f29122b2c1078ff68a372aec5509193208a530c924864f251a1084a4985710a361c0419f54c395762a84565820f1fee53061388232a97f00ac117549789864a04a5d8269292d52f639484eaa9771ac432586e2a51f1cac327928ea6ab082c9aa54b98bde1d549b354b78fde2042a5ac69929670efc9ab536789f24d9aa58cac1159e1a64a57c7290f392b068c986eda5462b02375c6ed0ce61baa489c5e7122552b654381e9159152ae0ba8158a5e34bc48be54a9843e51a2a53c4550eaa159aa31d4630f49130624684c0a94b45d40ca86850775528e97887a4a9431f243c650cf8b7e433c56350bf8b7242fa867c5c10b8a2b0c8678a86a5bf425c96f90a8a93f43048ea549da3da24a48be549b832a4392a3bc37d0e521f0434c8ac9241e1e743a78ac7157a16fc1bf91d5157624841df83c321ba51daa4cc49509a94d8e1ee917ca60b)))) (q (q (ReplayFast.packedGroup 6 0xc29fec1fd27f955162099544ac4303e4278561fa16a065c018561d8f7e47028cec33106664672989c5af262512a624684a8ac371c24387877aac3317c42f787130e1a159cb0bc47908b11cee07187ed07c203222a0c5410a7e1cec8a150f7aade042c87b43078fd21ffc062800d02850bfe183867f05fd585649487aa8c07245c9218602ac2717c42f68436ac23025c897560f87ce2bca550c71715415836b058b2b0b5e2c52b05c5b50b663252b04c2830739581e8778ce2ac0b232c8609180ac07061c40587f2aa4f0414a93560188d6104425b959ca807057ca0155ffab72135aafec6970c2557ee4088186abf3035c06a84b305a620baad6c3892b5a050aafbd4c90c7d560622b958108b5501608e9404abe7023caf955f581c23a3aaf9c0e1016157c61578686abdf1044ad855ed896e56c2af5c1f9047957a601d846b23891f863f080b0abcf11ec04555e5812655caaf1c19f012200d40788161036601243e3880b030d57863b0876d22bd577e07e94e2abbb11e42688456abb74714aecc8b90afd575e446806aabab1d3431755d3a38a20640fa55d1890a13c2ae7c7650eb25142ae6c19d036607d2ae5c1c7030d5726a0c87ed27550b462418432858f0b1c33c82d0ab8f023c0d4806524321fd4058842528794ede0128023003600ac9db55c58ebe1c62a03c483280d570e26e8446a1ef43dc0a1556b888e55ac21755c18c52092aa65d4cb03e956fe0d195b2ab7b120c21b55bb88fa116a43ec22b10fa08baadcc41308ee10caadbc4810b1956d607684a3016156ce04880b0aad31d4cab455b188ca110aad7c161036648740a255ad90be201aa93c15f2a96549aad5c26b071d56a604795a781c20312ad2c64f2b471a5c37251a78f7e469aad0c47b08ad567e08a8156ab3b1554221559ba7aa0fcca7a498d821a1cd23dbc98f131a022a35fc6bf0f6d566608793daa8330134a0c55978036008c045559584020ce2ac9c0190042022a8add15b02690d5e8af8134868f0d5c1a38718a7f348649fc542f802a0034253942f0161564625380b0ab1f04cc8add15b22bd56362968432ab171d3c3a6845aab130d1c1175587826e0d241ac8718ab0b06fca7055838826447422b95818d7618c2abfc55d0e9a4472abec353259550ee0b3943aaaf70d4c89f55798132026c3435577897a070c062540989065022abac2dd018552b613394acaae712e40625571810202248978029086555be0e393aaaa4700dca91556d83a64b629fdc10f27f54dae399879e89a705dc9b544cd899a134c343556b90f22212ab4c6bf0f71559e1e98904aacb0f5c14091e0aac71d0c1ee837f218645f217bc2eb05ee1a1aab0c0830171557e2a88144aabb041c19e8126a43f07d490f8578aab307e441688232ab1556e0fc804b0fa61f5440f882d2ab30844186823caaaf012c234861b0faa20b4120555580720594024847526dd554e0b0810b036648740a153db82f64f6a88bc083222d554612981f90429553e13c82710c25553627c85830e5a1512aa5d37b0251001644491c5000a110a04fc09f05d60362aa4c1ab22c707d48b18128a24b03fc8925547807611b48e2554588fe14ec21955438126030aaa0c2c9059e54fe07d80b88da703a4369553d9a0e177c684553b84ea23ba24ec6a10e0e1274a9cc7c10f3954de0bd877caa6b02748c155338e26439277cd4f91df1543ea878dccaa63038c693552f8a62544aa96c883088954ae25180ed016954a60af9527820a050aa84c5fb1b195416a828e1908d638ba92ed50924ba3662a92c16f02ce350aa91d1c50ff204a2a90c0f5012a0352a8fcd73033e33faa8ec041007a0b3aa8dc0e92a33024405755179b9a102c6dc53c98bda17cc9e45515890210d2a89c173021a04d2a88c3f90f71543e69c833d1b1954366f785df1be5542e07c89daaa13097c12c8d84842f4e7c10b5507807600e46c8550588e611bc708521383f2484a6f5c61b1bd5540e69c819d1ae5540607480f11a0d4fe63fa93f8a9ff14ec21c54fd806e00ec69e54fb99fe06a469c54f9804201bc05c54f786aa539268cc04b008e3462a7ac09501b136766ce8dc304aa36c26cec26304b2367271ace351c52175c7164e358bbe176471a54f3900a0512a78c19d1aed539e074809129cd53be46b8867073553b60a292350af153ae0878138a9d303848e2405b82e6016aa73c0af0fc31f840fa54e58bda17cc5324dd59baa37442518cfaa9c7009405c4d699ade35a419e8d2ea9c305840a254df809a01246ad54dd881636f2a6dc0b9004a04caa6cc70d0e2615aaa6bc0cd09b538ae71585df0bba38ca715ce2b0bb638a2a6ac5ed0be609cc11752a78d1a10a4953493f9c36145471c449d9dde1e5c24e83c107861a8449f54d38bda17c42968436a993231c3ea493f83de24faa63c2d7108d24fe49f8639298e0c5ca64870d0cf6535455e83d129a553561e9870d0cf6534e70687b107f953461be840ca99317bc55f8ad516122ba4936c74707b2238c11d926ca98f17b42f9865b045e19ec34087130d061ba416580fd0172025c2cf493f8e1a19ec3838779242e45b249dc93b127e022a49cc9371272022aa48ce390bbe38c2a40c47f0869485e18e82790dc93c2e01f8f0aa27705e409d4ed3924243741cb486b87d221ac482449d9da612743cb8eee9a17) (ReplayFast.packedGroup 6 0x1f5ab79c42909515bc614783f3076d5bbe197968285c7012c02382e2addb1c2c388877cadd716bc2d98b1aadd3477c97c56e78c5a0f2a8b3d16707115b963a490f0adc70dfc1a0463780a6015431b56e18d0a0b2a415c23d10562012b6fc0ef108d5b7606296dba44607d23f0c09101d2067c3f056d9820e049a9bed37d0285532e083816729955b5e451887b08595aee2f396baa9c701fca7156d5892a166a938c02d005e49c2b69c291051a00c2b68d40503355b3e24a91acad9b1e1c19492650e92446ab65c49b093251f4018821f06bd5b261e9828307315b1e1e8932aad8b02b475256c3a89e0762b60c6c32d7f12543435475906e0a8a929d25328e95af60898598ad771d1448156b9827a15bab33c3312ccd5ade2408432accf0a1cb3356b5808200f416342d1a86e0b4430956b3805200b40cd56b1815a1a541515541810a01fc190518baa82087c8c591d6ad5f3d540d48ea4ad5b1a5446b56ab84ea0c827c3cf871f22070c76c4f87837e06ec7814ef7846a498276bcef71f0e070c76b56a982f24fc2b53c289065e0ef41dc530b877a4c2ab51d1032d455a9634283b8a3bb0eec33f868523b95a8e8da83b8ad431d3c2b54e999f6e067c74c569faaf202e2b4ed3c515f55506aa08097059d5a6e07d80bc882b105421c56998e9a18c2780cf0103763e3ab4bc22300615a5620a8432acf30fccb3c4faf9d1e067c7d75693ab7218528d8d1b1035606b472a55f788e657dab48c17b026d114e02a845300615a3e38887170f7219f42cf568dacca165ab45c2cd289e4d42b44c051009e077a8e9c30123a60c22b43c08504d604d41b151b7a20646dab42c3e30b9246e28d6c6c323595a0e14783f307755a0604b80baacff1a6c374567d85060ca411d885786ea0b7c41f8856a5071ac4373928324ad51b6382946ca60f0a1c983567b82ea0552b3cc28f22b959de06684d68adb06542b65675821a0552a55d4ab02b205cc1b056738e864304884917d0cd6476a37dc7a7121e4424860871d0d164b9c1cc86fb0cd645f2b38c30b0dd559be345871d0c01462638b8333231159b62cc859b0a1259ae24d8030acd3141c24c8596accf087c10456658e261a1ab31c69b05120b22b30c2830d5253be3c394eea5170c3413f928aacbf1a342f2820f04fe23c441890d8acbb0a0c3d391df23b5596e3c6890f22120f5c3a191db0cd64bc2b2cc6b7050a0c5c34d830106ce0b22359c90f0cd61acab2bc2850d361a1a8d1c69b092a468ab2ac027050e550273fc0ad1cfd4766350828923b1594e41c891aac9f505c8ef8904a63f0c9c98f5475864e51d2afdc0172bf5516632c9458a82317bca0848f38f0a23ca002c46700091cee0e0873aaab30974aac55c782ce571a8b1c16722c556b60b195acaaaf0964aab558782f2561aaa4c1672a9120be234882ea8ab17bca2a564b88f24fa29dec16f2779106e02a841a9f03013c7c0549d8e865272b16c0e12c594c4e38f9312a1ef071c87b55af821656baaf1c10b2bc557360b095cca9cf067ca73414d80f20532a1fc161287d4cf6086933ca4ab1aac92a564988fe13c29e8c66727a15876194961ca77f119c9df555d82d25572af2c0e72bc955ce0739572aaef039cabb558388ee560aaafc1652abd582e2d6960a9df300f477c52178d36485aa1ec16728794f8607093e0a88f0594a2353e389064f8ab23c5c526bd0d660bb8358a74309cc9d04605890e1812311c47d0c4518261398608a76f04bc9db559b81ea566aac4c2712b114fee0bd93faab8309b4ae0538f84a64e3aa8dc19f2a3550e60bc943892271a9c489537f87824dfa063c0e1018d4b0e2d992c2a71b09bc9c649098e7e242247fc15f11fd23f639f88fc91f709a447d48ed807e23b255fc51b157d002e023800a948f11dc52354f581ea53d2a69c48129a550d63a89434a6331ce498c52e988ee4ba2950c4792541189623b8624a2a301048a856238d86034c184549d87ce52748b8561d85020f9c1ca48f38bce23cc8cc4ef7837606fc77b547d8666588a7a4c1a91e914d4e18b93528f7b1d2cb0e46b3a2120e52344d64f0d12591c663870528f91a263448cc10d1a3252344d647198e1ef4344879d2c961accb24965185665692b24c6892c8e331c3de964b093a592461a86b30c2618e43228cc318b649b46078317050a1ba4165868701fa026c05c5649ac8e331cb2586892c9233143de935787864d5ab27ccc52c931a4464a5647ac9e3204b2383d72c9118be32792490d6256e4317564fac9632543488cc52c9b1f04a5e564b97ba1a5464a5649ac8a1d0c62d56478652316ab22c65d0cca4f3a900c2752401590e137822a8af71d349c343598ac2055a1abc17902760d641ab45778aee019c2bd564188e203cc3e3563f81fa02f229ec7370c2914ae295853d0e314afe0e792bea77f153425b8442800b01342a893bf000a000c4028146a68708ac9a1822cac7b09642fd963b83f2084a04fc0f701b2027c05056398cee136a9d0c60b045d0696083816b034a4e82b1bc1710fad58d634d86e6ac6703ecb08489f81c2023c25e85d92aee227c27356318002000c0c3562f81fa4fbab16c4a727c158ae0da9542ac5319cc33f82c8ac4f1d3c2b7512581f20362052c2772249028e05280a30d0d589629695b8abfb1cdcafe46238c46133c22c56238662)) (q (ReplayFast.packedGroup 6 0x484aa15c803105250aac09c08f0185604615c9632b01f164438c580d856652b2c05c15902a61d3ca2858098e521e6ac03d02f1e8e1454814580587b62daa820c409208102ee05d9681052a0ee2bd0c6cd2af10426084850d2a914d069a0820f2f42245298ac28f262959beb37923f2619600e46785e0b0031adc142978b862e5e2a918d2312a350ade35b8285062e0adc16657ffa9da000c315578baf160c0abfec1052a455fee608965d19915ba6b749264aff30a644235795863a5e52a07c253281d5dae38a976aafef1c7cb9d414d80e20532b8bc6972e2d5ede3a097b6a6971c8c9a546218e7e1882bb4c71f2ed1473639191cca6c31a3c9b051d987824762ac4c2012b1157e612c95f8aab700e4aad57f5af4a4caabc9d73301ee077aa39c68d2fe5479e19497932511474e18b91d2a2830a0ca3947b58d26479a3d8c7b122821ed2b69c2ed2da55a5e34e9696afe710a4bf457f1922e224cbf457ef80fe13c2bf6d6810176126c86557eb81a6444288ac48d22295fa627184a89083227442041c78126071a9eec10527b95f9e1418394af731d54bdc57e5862e0c0a436c86d2b095f8e42a93d0afc30c5cb1a57df892a5ebabeec63909c258d2bedc287048d5f662098434a0231a6c35b9010afaf1adc37241c7838e4f62bead6d521ca13ec2dd56ad8d565ab2260c4e309815c5e3589716a68f1ad49a354ed82ca53b2be9c81f11d15f4621a8546af775eec49357cf8902151ab45c2852d155f362108546a6af1a849ab57c18d865f02be5c4750fad5f2614286b7062e0c02be3c7550c495f1635b8302af8718942a2540f83f2503c10a57c181a60c0abdfc5b928fd5ef62dc8c34af771f34869c5c121a55ee622a856eaf6f1aac2e387ac98171ab4605573d86520f9cb9e57b5850a0c0abd9c6770cfa1b9215bd44f06050a9e15382b70d0d302e3558c0a8c671ac431956098d5a5822bb1c0c10b963c228ddd76323751ce6144832085a31a5c39c82d0af63591497857af8d864d3a9a2c5ef26895eb6352839caf57045c0ad57a98d361b92bd3d7a50729479e8f397a5a3be1e4abd1c67d06055e86426833eaf3f09d48ab579d889e107abcdc337032e0ed29bbd37712295e66b9887a4a68b14049a2579785025272bcac2712c52485abc9c23b10ca21541ba5751aea22faabc8c08101964b32a53c501294e4332bc7d45102b55e362dd818aaf17513c165578985fe09b4966578782ea055abc2c48709e15e0e1419776af030a049cc91df072945761df915d0cf252cabbfc78705025ab624696aca94f1d5422a94a7284215baa52c195236a5292bbec6ab0f493b4e355818307d6172c76987acace302b4214868f2486224c41b91cd09625ac431c84e12ce14f3e1f486ad05064f3abbdc0a303355de682881c31df55dde357848d11e15dd606981deaee71a5c87c57718d360b2ab35d6692cd6165abb7d0c122125252bb6c69b05991886352862090c30a043498860a65f0c9c9979416acc3179cb30576b8e0e17b48a8835eaed316bc9435767968a078c5d5486387ae218abb2c6850932126ca8e8030aec719f4865459d81765a0404d859caec358fcb4d86e8aebf06540c5486d90da1732baec7530e315d6eb8e914123755b463a990bb03161a0424d96d0aeb32c542148b3eae93477c47c573785025d22b96d72d2e6e3232168d69705a15d5e1a58718aeab15bc23d910aa66f09fc1869336ad4b0654b529174aea7327c2d88b42aea3328466e8b450f963102ba7c6ad2e515c0e280856b03a25c0c865574dac7e5332ba5c041007e0d92ba4c6ab091a4f4aba3c6932cb55d1614b8686ae8716ec83b567582e659d28c3c3dd15e520761ee83e117f1184e1f08ee2865b1a848c386dd0c250cae196832b0f8620741085741a90e10ec23f86e2ae7f0654b4147038f0a1c0ab9ed6452cb524063c390dd12013b8e356917c949b29342e48ee2949b29345d157318d5a5cc2a33d467121d5cee2d9878eae732d0c9868b3eae6f5cb41f18b80a7a321949e847038cda1c0c48191ed27a3248ca4a466d8cda4f42b9ac3e117f95cce0ef81db013a0362b98c6ab180d5cbe0e18f04ae5b0f5c1ea8baaa35f1adc8d7572ba0e6417c28a8f5aae531a4c97856578d6e595ab93c56b0ad2140c22c572587ae5c8e1e98c1cada709a419045058ad615a438985050a060154b695721864e309ab8fc199032e460ab8ec7530f695c6e7b681a91d895c6683d8f05039a3e4ab7ed6fd077547761fb819523b95be61d4868692035be448057178c8a1b9a330c4f50cc15b4eb698686ae2b10a4643537d8d22326a9b9c10502be4df2993d32726e54d3e350849d269d5c4e240843aa22b445425452158f8a057c90a57118ea65442b4bc0430082185a168d69705a154463609510ae1b3a942cd849b0175532e0378030a6a30674a6551d3850a4d448e993d52e195c3e28086770b3d5c360fe82caa8eb1a4c97c830d04fe51d448b50f58d2e1b9c87a8612ae171e3c428c85112355c2610f82caae0f015495794cf023d5c1613f830d2d614486abc80ba8cc31e0c1e883290e921984890878cae074624b80c6810e315b96194871f2dc95bfe23a95daadfb0a241e6518986624622b7dd47d0e315be633686ff07295b9627a96e4adef02b462843b787760edc19783cca8c31c24a3056f588e6) (q (ReplayFast.packedGroup 6 0x121c36f8c0d18de28044ff8c5d01163a1462c948b18a130361ec8e0c980745ec1c687710eea3044a4889c5138617b4610877104f218e433a80a5090e022c7428c0d2916300a8bdc5f10bda56f43b887750bde17cc13c824b0c721c34383838f22f605e4c6494d91b666334c65893f182163363ba87710be217b4ade893f18b9632e2f7823b1996335c1ec85731c0d63266208ce1183a49b463558c7b122269c4d48a08b18b06a40cf8d2eb11717b42f9988ab187340c2528e10b12f19ec33a86e71b8617b42f9808101fa08b4c4b58c18f921e9ac5fc67b0cea1b9c3b886e8b17b441465458bb99fe379c2518dee927f24fc6a554cb8be617c403b94cab17308b41a882cc9adb35b42058d6eb16f09b412458b584d24642c59c07b00ee0c825f8c5ed188e2fc46c658b18e3a4902c56cdb5315a3622c57c67b0cea5d82c56c29d19f562ae21085449a77363c6e7833d1a7562a638687070efa1b6c3bd57b9af723382c53cd9f0c36374ac52c0410d0619d4166822501fa022ac51cd870bf636f2904c5ed0be601041379209045962862f785f10abe116ac4fcd850bf6369ac4ec5ed0b5a2d22c4dc5352c25582e38987070b4214fcb0596eb166549e693c87a6b1334be4b29928ab12f366414e8d0e97e3339c1078bf0b12b034426d4d5d99e235742518d58b127343c9bc8302b123366c6e3829d1a2161162f785f13089584e2409612b11f0434955588d8bda17cc159988b84de08b2c44d6bb10c9365e6cb85fb1c2948c66818d7701d2059c9185535822a54d26ddcdcf081636eac43c1e903de2a7abebc31b2fad5bf633c867f0dc958e60d081ad1cf9480e0d581ad1cc13fde2429202907b3fdc819829d1d8d20ce419883ca143429c2ef90a09e6f04941078f36ac4f5bf41da56058ce658e2741c03f007a010479b81a91d05527e2ee85db21394dde9bb87929437160c3bb4a0f86a60e3a504c6590cb6022a26cca1309b2286c0388075140a608c2c64a0580aa014450244d980aa014426c8a058a02589a26cc7bd143e15c450785bf140a16a4a4f8a09092a1362a4fd60521a51366509805500a6013c50285a90d6a136427085e10986232ca4f8b088ea3123492a46b98d721d4431b5885a35a5c04bf554998d6a5262b36d669221e59b2c41c64b2ba90d0e99888510685620623d87350abe00b422b42e184fe0b82c3fc74307ba4982151c69307c23b8c186827f124a248441b87c9054606b43c8587d8d5a0c34ab156558d3e0884b2a587b80a201542b7587987ba4662c3bc5010e9e463ab9dc72126e22144b9d52c189f64392310d2c101890dee39f823b23420fb4492892323d221541bd8620b0eb160c2dd568f892a16ec2cd54a9a3061cbc38c850709f652a401851dd832a5a3c8ee56dd8352023cb6e5873817202f434d9578b0e3102482a586f86e20902af3c0552bcd51ce2d19472b0db0744a1054a78a02125422a94a6b0d741647aa851520dd61a6140986787d2619635687d091e71a94140869511e5618e0d48e9cb07706d47844909a33246144844315862a13c2b80c47908b55bee37a878ca2e71d148b951e78e5e1a0424d96faa31f5c042cf470389ea1d0438150f18e7e1eb237fc74723cd1bf62f2868b231e1e9a331c90f0f2112c637e86f10dee1bfc87844ab8962198c255534bb076243a91fd769247e4d2ab2dc5a128bd525638e965aa79b0f5c3e8c7d1292a1bd49e65495a2fa1bbc3e8531f87aa4c7a434c92710d20ca43a19494b0c30c9ca4a585f87ae4ecac2ec2730459616e19a82930775616634c879cb0af3bec0dd8f88b0ab06ac1a051738d4e45cac29c6f10f25614624c841eb09f16d4348933eb09b025c01853898d164e228c5c3bd23151c06105934a8df31c0437c86f32f630f5c359d6452f621acc3c6584b8e5e010401f836286cb1cbc1af835706c9462e397832f2e96462ac24d1df07355a1e1339686a107176484150579ea6145c82b56b98bca5ae2c23c04b2425060e0c18b2aa207168487343af875e440a8c5d18b2d4d611623e8458a9171a348e685a329154d4e34d9352af071e1cbc1582dad0260b2c21c1ff052d60f6c1e91cca317462c98558418dc61b9407f84f0b07f40a42fd8fe4af7307bc5a653138b7a2c9a22ac6bb08aa5ee40e784dea5db10a4bb492ed262560f691f9768b07743048d058398b424c32c1bc0f301da0a8ac1ac90f218260bac19c3e307ba2a2ac18c3f107da2a2ac17c3dd11a14d6e1f0935aafe71a2c3ca548ba9165fca14dc66f05355fd607d93eea7671eac3d4866b27655ae6214868d0b465ae29aec69b2c521ba293ed27d1fd1235e3c286ab091a235c433892526ba0e52b5cc4e322290dee1bd843d2d7145c61f397f4a2371e14194911b22e11bee1eb86fab05b02b475d582b8b76439ab9ec7432e7960a60ca96a6a3170ebc8c55749ae924e62a64c46b241545ae8b597f685370a6c2574641a9921902c13c4d5304b11ec22d58238d321f047d851f18e9e1df2308c6970c9e569494686110dc647c43bc47e58fca500ac10c5cb2351607e38e92f8a4a31254bf54c8989c616f49284b09961207bc6445665acca43929b0c63926c160761038338b0370a34b6053638e864d8ac0cc4f90b0615aa888c0d3092a443c227911085cf09a410182e7048d605e3a587b8b02b0f8c586521384a6) (ReplayFast.packedGroup 6 0x31646d4804b229a11fc70e816f0bbe03c490845758aea53941a88e028aeb09c43b985f30bda08b424e94e506a253dc1058239084231643e7867b0cea17bc1c685750bfa180c5418ce918e6338cbc5847f08ee1b9c9d18317184a08ec6d585d51b5d180e345871d0c064c322fec49d0e261c1c2d0854317e115d62f985ed04e208b4a728351047231643e785ef14f63394bc584771bd637fa11cc8e304720d44a72423991c61f3c1be867b0bda19d42fe8c6f047204841a98a0f188609d419286e50f82339c66e989d0e425c2c1a04239949e1dcc52785ed0bfa31bc2f78ce514f231643e7925d2a0e238c11c87130e0e15146648cdd186e31c42ba8ceb1a86146428b850f1c661e5c67393c10c8624544749333103e0c9460a45758aea3112638cc371a7a384c0b58c4583e64e7261bc46f08ea384a60acc15186e55446d685151a6530566c895511b4d17f647185fd182a283e0bc8a0e8bfb0e2c11c8c59313e34c45f6861b0bde1f3c33a867b04ea1b942fe8ccb18e20df462287c1064a33a4b9d8b4c8bfb17bc63887cf0cea19ec13a86e511c60df438987070bfa49a467485a10d161c743b9838b0a8a311409091c29a6319ec33a87cf04ea1b9404488e30bde17c43b98c1508b60d4c02d94d898b317bc2f994c4982b293c3e087130e0e293c3b9854504722fc42dd8d9697e32fc45998b4f0b4a2d125f8cbf1198e16cc6714bf18b5a169c6664bed9c1e17ec6c94a4f91c61f3c33a867b0dca623437180ff04ea1c34a1685ed253e05f466b920491c71f3c386870711c61ddc11c86830e2a17b433a87c1149e05e4a7b8c59071e094413a826b227e0b241dc8bf11bce363460a87210bf631bc5f696e9191d316652794f704721f3c2f785f306760e2c125925d182b379c6c68da308de17ecaa897d30c85293e47182390e261c1c2a28a4f18b2305261bcd950a2a34c260ac5ed199254246f34a4f8e26238c38385450bda17bc2f9912d04e208b452786e1271a0c5c62c8ccb18ba304464b823b182a36aa527c8e30f8217cc2f68271045a293ca72838d00821c4c38385450f9e19ec34186750dce0b3405480fd18b2331c6668a51192e582c345930d0116245c27688933179293e38987070a8a17b462c8cc891c71f3c33d86750ee6238c24286e291c705f411c87cf0cf619d42f785f30be21c1c3b986e30dca1e7413a80ff0496565cac981af0062579c5408db30c36389a11cc7cf1c8a1dcc11c45fd8f2e49a211cc7cf1c3200ec38987150bda17bc2f987071c6e11b4527824b2b7a08e46d8807500fa021c1c7917f141e0d446a485451b3205ac28a8cc918ba238c6638ccd0bfa30440f48ba1186e2f7cb748c831b87318cb414c3786a2366419d804b05320c5c90980ef1b85293e3e78dff0f9e09ac6d882751b8609c46cc8e191c6e391433d86830bde293c61b917b1a9214545ef88e3053a624c6084c378e261c1c2a2853f06a61e5c1e64a4f8cf619d43e782750dce09c471b8e190e261a0c38382cb149e1514aef957c949f1f3c527917b1a91293e14c87cf04d636c402582751b860944236803b0bde05ac28a88e32dbd08e63e78e191c6e11b401d85ef0be6092c6d8804b2b7a30dc14c90d12fca45fc11c838f141e0cec1a88d491b3205ac28a9213149e037c0454239809611b401d87cf06fa17b42f7815d02f205d46a48d650a2a33246658c5d199a238c11c83732dbe49e2bf2c67b0d0617bc02797e513895e2e33a86832a3a19ec045831f2c6a629416450d18f9e1c4c38390d10a8930de3e78c3721a305e48684c378f9e17cc2f6822d1b3217bc1258db11c6e386438987071a92151428a8cc914a2293c5ef88e3041e304461b838d01160c6cc4b55bd8f9e1f0472249c594022a0411d89c4a9971c34383916c9bd737ac6d152698e261c1c3b9853ea3870c949bb517f8f9e37fa8bdc353227543465078dfe99af391470d85fb1b35318e0c68191230531666f98de70a2a34e260acda7094633da471cccb047631723e7c7710bde17cc13c824b0c7219ec34185ed0cea1f3c4718a6f14e233746358c0d14120e34a6a8c4124d25e2c5f54c0d8cf61a0c33a831b060603e43744c0383a6463a471c7710eea38e42eb8e428f9f1f3c2f785f304f2092c60687710eea17bc2f98279049630544718b63292236cc16a86df1b8d2d8e5fd83db16c5238e60a8c030f9e270c471943293871a0c38a85f30be2270c5fd89c507a22ffc8bf83ba982b1dc470687cf980617bc2f98279049618e41e783fd08061f3c471c68304f21dd43b888e3071e19d438987150e0e524436f8c150a8a4edc507835505920ee4c5781912996631a60ac7710bda1dd4a4884870be210d2471c7130bda17c4383808702f210d42a247cf8bde338460e8c6b31921aa4471823b11ca1f3c9268da3077a2faa601cc59180627146088c1d13861dc43ba90d122f6305262cc7710eea31ac50089ff18ba43448bd8c629807300c2f885ed2b7a1dc43ba85ef0be609e4125863907fa31646d9823b150229fc66590d119ae45ee2b98e38a1a31dc43ba8675292253640ba86df14123a14b0c4c598bda19d42f78ce119ba331cc6488e304761c8ca5988df1b4e36b467187c90a22470a601c5ef0be609e41258c03181b338460e8c6b07b24342601d17b071a1dc43ba82790c7217b433a8c032922))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c10b83cf0cf61a0c1808309009e263a1efc3db07a22e121e3c3c706d2085c5da836d080a36cc5278dc6878f12741b48217079e08e438a85ed0bde0f1c1ef85f930960efc5848c8f17960f6c1ec8b8517fe269c4d4988d18e526a634185ef1352293c36e96231bba629c3128d7e935319ec3418a790609269e20382168bf312742fc8369042e0f645de45f9878e0da410b82390e2a17e44f28c2d13ce60122fcc5f3093a17b411883c70bf21a0c38a8217079e0eec1b4823907b6271453f89a916aa269c63149c58bda29dc4f38bb08bf30da411c85ed191e29fc5e543df86d2085c1e782390d061c542f685f30766323c5e583d917fe0f7c1188a7f18590f7e33d86830e2a1c1cbb5835f31160c021e3c21707a20da62fc8217079e19ec34183df149e0f1c5fd8309140208e418b8bc7311627142f68c6f04721c543838368938b622c38a870714ce1c544c7cce724b60f2a2fcc3df0bf21b741ef849d178e085c1e7867b0d06293c1e38bfb06122bec9bc96f71a2117e62fc83df093a622c5e38217079e19ec3418a4f078e2fec1848a010bda31bc11c87150e0e36641078e451bfe30a43cb83631c762bec9bc8ce71a1e069c6c045f984721c3438386390f821de21efc239042e0f7c2038db487bf102410b43c793fe280410b83cf0d061c54a1983df0776318c5bc436986be0da210bc21715f607bc10b8c6a86d3497c6144217988617e44e2836914f6085a1b4c3c7042e17e44e28369182a19d40d789e717ea29c40f4898e97eb19d418b8a4f181a1c3438382390ef21decc46871528b205ec533c3630799293e2f785f304d2092a4f3ca6700a62fd21e3c369042e0f1c60a82390e2a17bc2f983190496300c527837f13ce27945338384949f0da41e38c150472293c6e74c0384721c54c25838517eb19ec34183f3240e299a1e3c5f9042e62344e2836904721c3438a85ed0e0e1b743be83c706c6626c53d85f9042e62341b485ed18420ff47058d8f0bf6381253dc31707950f1e18583c7062e30846128bf506fe49e210bc70d0cf61c4c34187150e0e310c10b8c4714f60ffc6748c03060533a611c8b6b1b8129ee2fc8c43042e29ec6234a79a6f262b210bc2390bf2085c78a83a31b75299e38a8dc2949f0fcc1c2d8872ecd085e1b485f9138a310c5278715047227941e48c7319d6299c10b83851b9e33a41ff4a678c7208e4386870714ce541a10bc715047227941e48ceb18e618e438685ed0e0e085c6da82650efa626cc518dbd08de29e49ce81f319b9299ec4d877c93cb612c4f14217881603bc1318239042e34d45338dd108de33ac4f297f9078d33ae11c87150e0e31cc1b14a678e1a18e4383877d0e2a17bc240961329a6142c2c18a67083606ac6e9812d009a11a498d42178e1a18e411c87070efa626c11c8dd108de17b41e483cb18e60a646c48d7f14f2085a674c2390d0205bc0b0816703d6375c6a98d35021a075439a8ddb1a3a5fac6e984bf164d31ce341867b25321c4c38a85ef0be617c4896835b06060c041ff80cf03aa074c9c84a4f9e320cec341867b18864a6411c85ef0be631cc02d8a4f0606092c042914306fe35ba527cce71aea0bec5274ce7807e17cc2f8809d021e00c2639c33b188627142fc867b0d0617bc639912d060208e41e483a31ad931ce19d89c50bf208e469d8d6918e30e8c1e44c478cf61a0c1808b6b1c15311614097a698870da460acad103de30725decbbd0bda308411c85f3046229fc5fa4bef834206749bb49c58f8217e44e283bf093a08e438687150bda19d42f987070f361de496b877b0cb661745b5836302f64f6cacb8c0d07fa38325e0c1d5023d27164e28bb584721f046ef49c5938a1f0470649c586d22ed41bf8bf515ce0fcc4e24bb58bf212741e24b6b8bde17cc536c26d049517e6383867506d2378ca9c85f8938b31040f28b6a8bf308e46e685f906fe08e44e287150d060ee46e68a6d0cf61a0433a89e323ad271638a86830772373453685ef0e0e612c1af836118c644b44e245f9976a17e46ab82391b9a29b42f685ef0be60ffc0d881d103aa35cca8b8d21012623ec0718da301861fb44108bc11886311c61693c90e3a3634b74938e97831c542f685f30e0e612c1af8361271a623a2fccbb50472373434187150bda19d42f785f30e0e0dc46d1824b225a09b48a5835f1b1a37fc5e08c43188e30b42fc96e8976b08e41bf8dcc94db01440298a6c950735446b2861b1ab5293e6b58d4d06e235ba4e2d33d14d90da62f785f305a6093c4e283fd1b4a08ec11c8dcf149e0da4bf38867106e2a0c674849d17de2d34b828ca2950717bc2f982d3049e27141fe8da50bda08ec672965d149d29fe1bf820f1b11271678a85ef0be60b4c12789c51b4a0e8c6d149c585a617bc4e2823b14fe318c5da81e3169929ee1d18f1494db355c1b88da2949f2c2411d8bfe8fb3021c044838e8f9f11dc8a645758bda17c4a8a42398bda17c411c9515047217b42f8857508ee10d2301c60308ea11cc7144603a74a38da2bac5750bde5ee22fed4810dcd15d611c8c590f9e17b42f893a30bfa15d4a4086028aeb31643e7857524ba08e42f685f10872119c026850b02de177c078858114da1f62471c5ed0be25202301ce2f0c3636aa2fec2390bda17c421c85751b2600e43e78e2508ea316492e82390a16) (ReplayFast.packedGroup 6 0x280649e87f913fe36f42a48e1101e2269c02883b31ba205a401b833d2aba049c6bb8009002654d43e9803d103e340c14e821093ff01441d98dd102d204841b08d91067a55740938d77020629eca9a493d8a9229fc49e49a984d20bbc8c8493d806e152470889a7076637440b491c50096369c1d98dd10bda26a41b38d91067a24f24d4c1210e2a17bc383912d06c5269e230847108ca27fc70946d3812203ac0574549876637442058a4e8767287c90c83b3140236f45b180ef170a059c4d4881f0fea10247028de707461b4cb089137053212746c883c90676152400981268da726a45008dbd1bce102470283a301de2d8c0b38a1f0fea486434186751a061b4c05793f9001a0cec4d382cb078917fe34685fe970b03f407c8d031a461b4c04780ae96c726a41d981a92c5e340a5aad8111bcd29ee03c81cf02a529e6179956c940328041d949a99aee26a468183b3143e4864a8d86d3149f36f4500c6e11c3526a66bb810714f20ecc50f87f529e2059c093833b29ca36444d48a4f04b6097c6de86df1c3126a61d985ef0be2118403289a90eea386450084691ab229ec707880508b21fbc25984d12ade348a4d4c0fd007a384c61b89a908ce38640ba8e0f04f244e253cc04b14f1293e1d98d77020e287c3fa94f102ce049c19d8a4f1b7a09d436f86e1299529e662c8da6949f00dc0b380ef0fae205c6bb94f11c2e06e40fa85d716a90ece09080370e261c542f985f118b2369c0258a7f076636f412a81670812381452782d305ae348c0278b6314f200f407a809500622f0406a4a7996c631646d383b31b7a09540258a79006e340c369923096c70ecc6de8c591b4e00dc0258a7f04aa059c70884091c0a293c16b8d2305a6074c96384b3277a2d5670987731c35293e53c87d70fda211c14c86d31a064de4691962b2d0235da4f2c79707951b4e2f685f305320a749e38d9087671b4c69189e51a06023c50f8c591b4e29fc0258a791c22486401b8167076606a46c895f304a61f5c40b87ed16aa07045278e0496ab031427181f4949f06c452781b51ab24b546bb49e58da6348c13a8c591b4e29fc0258a79006e17b42f9938d01f636441298de7057260441908d7705a6024c0b381b50fae1fb4061443f820e10fa369cb5518b2369c50f8a7f16c629e40b387f52432340c0d489e50532127436980af3186003470a81290a1616ea4f2cd9104a603dc13a832127160b4c70289e5234e0f7410b4b63a9ca0d446f34b559386379a50fcc59143d29fe0788e1094f735642f785f108c229e44d487751c3211a4707845908b613442a58e171a46073447f49a988c21c3438a85ef0e0e384c23394d9135129e653c8e10943f287c6ac815f020a200453d81bf1c2d29ee0a28a671c2d29e623895050eea384a50fce1b1b4e287c6de8255009600dc3b88e191402059c07787d2943f386c6d3804b006e1dc450f8e190ee60964709816b0fa603c43708e1094ef03c40fa4a678a9617bc2f8854f0aaa384cc128e0e949f293c69180f705e655b40d98d76949f073470b49c5809609643e940a79a7a293c6d387150bde1c1c1be80a706c208ec6c88363067a2b8a053c16d138a029c53b8257009617b42f989e5271a4f24681833b006a459a4f2c04b1b22541c0fc92ce814f29dc4f2803f04ae012c34086830bda17cc1b8836d1ab23814028810d267a460c0d881d503a2029c6918d77271a05b453395432a0e4cb253bce1b0dba1b84a824a6781c603a46918d0303aa0bcc04a80df01a927961be836113ca0dc46ac8d3d1b2207e4383816929fa095c025870d138a386c50f87c7104a08fc36e8e190c36383c533847b0ef9299e2f785f108b662842a58e131c2e175caed4a1f94021b7470c4a0188c230dc23489ffb142383a1b0c7150e0e62341b093c893cb34f40b482571b2207e419e823d10b7209442d8388938b03bc6de80e301d2379c6918d031387025405b49a7a9ee539469e833b035210fe0b38126876762346f343699a46038405480470362004c1b489a703a2356470b810502c234f44c787ed105210fc1d98da6931f023c2f785f12aee569c70884b3097e585c707443f806a10fc4c78dd0887f200c38687150bde1c1c12b837104821f5c0a484610a9610fc4d4c41b1c1d269e0818d77020e042c69e8d59007e0144955498faaf6379a202c25706e208f21d9cc59149e53746e843698cf61a0c1b48309149e0c121b4cd231c0a0da404780e103620ecc3f68829002617bc2f9824f1b4e10146ac810b020a0dcc6bb8d3d047a095c1298dd111da3642202cd231c0a0da408180a900a210146bb92ab020e00fc69e440580a23814386867b0f72085c20285f987ba26b2202cc6307ae0f1e1ee8bf686d317bc2f982d305ba0da21d9c5ef0be6030caba82d306d3093c6d3423981c603bc68d421786d2085c11c83db310e2eaa11cc21706d20ecc20283c704720f44616837f079237321d9c5f9042e0f3c4e18405078e1a0c38a83b313ce498c1e645f986d20f6410b440586d2085c1ec8405042e0f3c4e18b62880b085c1e7867b0d0617bc202912d06020c5cc45440584721c541b48217079e19ec341870706c6101498583d1143e0c5c1828ce71e29101611c87150e0e0d8c1af83c7042e0f3c33d8683080a014c527830519ce0eec1e5440584721c54383836306be)) (q (ReplayFast.packedGroup 6 0x1274b1f4239802610842fd989f1afe0dc46a7405780ca004c07480e30472270ca808ced0dbe26a46878cf7182a3414208861b00ae33c41dd8cf3021606cc369844709ba5382369cc151a0a155468643bb802630546828411118a33bc68681bf0aaa079eae188fe80af03a44e182392a021b7c68780e319da26a467b8c151a0a186c0f3804f2a6a015a0f3c0130bda17bc02081e714e5015e4e180e900ae33fa0f3c5fb19e9015e02b803f0da6270c074823901c633b44d48cf72a021b7c6878c151a0a186c00985ed0bde623467a85fb077607540f38bac877733cc386867b0d061c542f685ef1a020eec0db8b09175a033c3dc8a4f183d015e07489c319e608e40718ced135233dca8086df1a1e3054682861b01be004c386867b0d061c542f685ef19fe623467a85fb00ae2d8c68083bb16121ee45da8c6c80af270c074823901c633b44d48cf719ea07e4009950119de041c0ce8c151a0a104402b803b004a02345b48d01036e57ea5b4c0130dbe343c67a85fb19de1c542f6870703aa4b4c6868cfb06c606e419e8b68938708e40788c431796270c6f74c4780ca018c463863e988708e4071950b0dc234b260ac4d118292fb6009842117da186cc4f4c158bde17c4b0b4b6383aa0bcc06a4a798822110a415c82b028508e607780f104723054a858dbe8aeb0944131826504be29e46da41558ede4fda009c0130aea05524ffc46523891f3e23491c482ab004c2f685f1290a05543e7825913fe2d5253cc6830bda19d42f98d87317253924ffcc591b3a316492e988d1b451f3e0aa8b550f9e53941a88dfe91c703dc53c47cf98b24972301c19f2b5d05560098eef0bda17c4a7f80130bda17c45b181551a8654945aa87cf19f2004c4718e2901e2180c6748d7d188627fc6844c4382aa004c47186032a4a350c71480f116aa1f3c67c80370fa61fd471b8e1f2832205c67381a9287e50f40fa8d5f0206276e0d892d282ab339c5aa801311c6180c3e785ed0be210e44ed815519f205bc285837d188e48420aaceef0026238c3018b550f9e17c42f684390a1614ec4ed8c43086a021c0418cf902de27fca2780b9004a0234675803719d21f5c3158d791a2e1fb42a585512ae635340d8815499d705bc69f8d2f1a26308467587ec988733e40b7801311c6310c6a080370c55340e0cf95b2988f00dc01c8035188e33ba67ccc5917ed33ae45b85809887004c4718c431c3933a60ce8ce893b7004c47180df1796276ca8047cf8f9e004a674c1072a45339e00988e31c6931be13c918c988f33d4a7b8cfa988715347164c3796522cbc2208b1c985335cc0d08df68da701443694c2588e2139c9068578984306d4af24bc183662f0260ac0ef01d233e2606c16f02c2357a601c5510c552fde026804b1b512fd60b68dd6979703c4a984bc7849e09ea5e0c10b29d92ef613c9156976b0f9c10b4b8582be4f725b5c67b0d02136a5b1c50b08712d5638687070ef929fe0af97fc94f715549ec4a6788ce58da527c3e9042d263e4c78e2d0972388a50fd339143e15342a78d5a943f387c2aa8d5e93ff17b42f88097264602e24d3c051022a28024c7c4bd097e387249ed3df015d217616583cc8da704348c143698a6245ea009c6810e26004c2cb40a78ba606b40b081f48027385c0098d3d014e3c54acc85d71c25029e70b80a706d2384c42e80131a7a1c3438987150e0e463cb178d03118a1b4c69148c5809e339a42ec54b0a9a152470746d39c2e17bc2f886d32c3232ac22f84bf1c1d1b4e70b84b30386263c46285cc8a9317bc2f8970087672f840568c9886d3004c69e81478e1a1c4c38a87070a91029e38687130e2a1c1c8c786d31c22385c0098d3d007e043cacc8e1302de051c1d988b30fd21ffc05380512a6a460c691808d2aed029e70b80a7002634f4087870d0e2635642b5836929c11b4e7088e17002634f438687130e2a1c1c2ea8e130a9356648c7436994aa2e8c5008ce706d2340a1d9ce111c2e004c69e84710afe299c0a3810d1ab1051e70b80131a7a00fc33d86810bde17c42a58a670a9a356470780512cea117cc4a9182814f004c69e803f037e070c6ac8d2300a254d2009c3b31ba253740538013028e06a46814147814e004c5aa94f0814f0ecc6e8812104c209746de83611b21004e2a483b31ba205a40098d59020a051c68186d3024e29fc05346d3876637442f685f306760cf46c88de7057e08c20a3c0131ab204142a48e11076637440b481210cf619d407680a7024e0cec19e8d9106c2535437340a7820a012470883b31ba205a401b85ef0be21fcc3fc87ff238a1184a8284651c1e116c2a5814706e22dac6d340138a9238441d98dd102d2048401b8051134e24f442e87f901e21b4c69180470fa6207c4ff8d91067a55740938d770206004c1088a011a060a746de80a7071128062f985f1007a61324ffc5491c2203c401b89a7076637440b486d31a46011c3e99219127a1fe402881210cf617b433a85f30be201041b089ff0676049c081800d020e00c46bb80971a0602bc14c985d0dcd27fe1d9812106c236f40238dd102d200dc2f685f306ce08c46d38299298d1b4e2a48e1101e224f43fc89a700a20ecc6e88169006e17b42f989ff1b7a28046c880412a6a35dc083812706760d9ca6a82311bce369c70c8299057e271468192190da5) (q (ReplayFast.packedGroup 6 0xc8c4be832f10da24bc4a686a5183e25f4397845514e61f0434c879d1452199c4ac492f8e221cbc3e086990c96346c907486d86f211544a689fd1432312cbcb87030d561a9452d8a3b23ca29f21bbc94d12660de44be872f2e9623e41ee845506ee257453789452f2e0ca4352870312b24d144a5437792660de41bb8949130d0dde4a6845512fa612c1be872f2e960de447c8377183e29bc50a84f78cce280a1bbc3dd0e860a04336979724ca0ca40f1911b0d5621948f6870309ee2154494837711a207bc43648f988aa33c44fe894113d6199e01e8043085202b42d88d311d750de697c890f06f2199c47c89e92e7e4a5247cc97d22124304397894d00f2006c1eb88f92aca4ecc0c081b90d5661dc4b789ed02ae034c0ec466792fa11544a68323065e27a41eb978086f31a4c3c4897d129a1d0c1ee96e92e52466c35186ab06f2199c1978b0923ca281a333c74f0e5e1154285945d0cea1a0c34085bb2d190de64a6874307ba5ca433386692dd24be448790c10d26466c48b898b122a2154449897d12e225341ee87430f520de411a84c316122964b42892e92e311544a6878506460cbc48184f514190de64a683dd0e8625f422a984b06fa0de40df892f142a2834501854f25d924be34984552e7e24bc4c189710b6647224bec97d24c624ce49981ef13391eae86187aa93ab1a64636497d92fa2754515820f08aa1c8c2f2807900f60e3c4eb89409457083c14c8455007e010479b87c12001275e22a894d0f0a00fc02080430e860dfca468f310a1e3f9a4eac9d513c21ca43e0897d08aa253403c807b071e271c1ee89d713be46644929243145618e48e689cc94571154285807900fa1de43bf8a0b8e9e16324ebc74d0c9645b24eac97d0d1e1154391894d0f464be448790c1138e1d0c1ee88d125e23cfc35589df139e192c9b289d713a925f6021897d249227624bec97d1416285c52f81ef12a5285e60f89869417010c9248a0b13ed252622a8a2b0852269401e804312ba1f2c05689e11d3e0f2c197973f24e921ce34a91c888ab11544a48a171a3a21ca50bc043249227da439c94908aa25f44c3898b144e282c4ec894d07ba010c01f954d14ae21cc50a9673121e23dc2d48a5e941725341ee869321c61c8448a919b10aa29cc4f9d87f13c708d42614873929a1e8c03c807700f601f4197984b12a60df42da88f7121e246c86088732d0a46e4206898313c60c2c8bb498b808649224c3c043249229d24bec043249234ea4bbc04914fd252622a80432492291248cc74d0c961dda22ac919007e010c22a872d1a2e25242d0930d1a3a27f24a4c94912ee16849868d1d14d125de021803f0e5a345a4a4c94d008600fcaa6872d12ee252449387cd12fa3474396894d007e010c27d8547249e15142d084e10ae228ac4ae90d303ca28ecb67898a92fb00fc021930d0b42345a4a4c94d008600fcaa6894912ef16fc51784fb1a3a439cc1c8a5a92e71c749514455929a27bc4b98455129125ce4f789191246248442690dd12fa26644bb8973141525f64be981f149525f69328d33041e0c9439293c292ef30543d38a4a92e7499469e4949b05e253248cc94d121e43044a4891913de60bc22aca410b8216fc2e28a2d147e25cc24a8501219a065422a8a0b14920f9c8cc4919921e4304021803f2a9a24644be874d0bde253403c801b02ae0df450b8977008600fcaa680790036055c4c389f2942f2534021890f21820104468836f1f323df432585fb1f4927ce021803f2a9a2534bba8a2e930f00fc00d801d00820fcc68e90930672498c935494992922464021803f2a9a243c86089f312fb253403c8077003e01ec03e912b08b6261c517925112ef25f452985c512ed25f62df85c912f9261e4a687430f4a47544c386ab1471261e4a6874323ea4d7c3d491d5130e0f3c50b828f2c4527ce48c84c3046a1d342f7894d0e86245442a909306460f741ba49198e5a010c01f954d12321f3448790c1129a27c48c089ed13e616fc27d924f09c22504b6781e512dd25264f789491a7b498c4cc4949921e2524392871d1a7e292a4a4c94d0e86243c8848d3d1a7e292cb0e8a0b12920f740f1972924f225cc355830b22ee28b269fd10924ca34ce4e88a0b1a663a3269ec915109a083c192833e9a77498c4cf4d35aac627f2699c9d1077e282a698c7971d7134be27d85449a47010402187370d2e185a690c20f1cfd347601f80430e6613ec2dc85469a2f13ec2a3494d929a2582330c71f0cc1253668b874b129a54440f4892e9a2f1d2ca8881ef1a2d346e1a2879c9a2f078c4be4d1388523aea537c3bf1d1925864b081ef14dd3406729819f1e4533ee220916e99ef285460f8a1899e327dc60f89fc982b0f0460a4ced877a3a32622c693188928ce04780e1127a604a517cced145e16fc5194ced8b82171c5294ceb8e464a9a673c4590add31b63e0980893c748142e38a3693af278c2df89d698870c9c39385af0d225e941cb4c1f8e625a5a60ac2850d425472215c053009e1a1433e8308826f0224043842b085a142c2fa94bf026d2f2e23b97d8976b063419b9682975b00d402394e896d3039caf44b638a4e14dc38c4a4f8e5a1ca45278aff0e1260aa527cb050f7a2c342e086ab0e521cb43958b0b16022c1cbf9890f21821e944e1c74315d11b4e01181328777) (ReplayFast.packedGroup 6 0xb8634b864f27e90b7e0b5854f039a15fc91a88fe853f0064028923a8493039c25c80c8846f157c39a802d08b506be0d1955c825b0dbca94407b906e01e648b879080ef3b2c79c82dd1e85010e75681a91eb901061fb91dc807f0f4437f403d8f361a841e240198f7a0062019c7252699006600c8960803b08ec8b9401b864e4f3a00cc01b003201dc1f0801d04fe1ab418680790c26249441f82df00f60b8c170829906ee62cc01f803d0066010402187c11fca3d1c8148e951b8a42bc12e829f01c2023c0b481a92192127c05887e30fee20843eb812d084e554203dc235098629f411d89fc80f3006c3a189fd0e7e1d0c00e829906ee1a643e0949713f101de00e8019061a0f84356801b00ee1cfc03c8699183e0a641bb98b300821f04a4b8fe5041e29ca03cca7d130e130c9458235106220ec92640778032007414c83773166006c8578613124a20dc9458987183e1f0403c8952803b01dc00d807d134a5ad434d830b035e547436e86e1003a0a2450c401d80fa0064356801b06ee00fc00e804100f60fa411b89e106ba091c4fe837d09861d0cb3e8a7c846f006414183e90d5a006c1939567279e219c39e873f107e4a0c53e407d8d321ca4a9c407780321ab400d8077134a1a6c03e8283293a27f203ec0190d5a006c01e804114320a2467682cb13c20c2c69a4079807e102c741833d1e8d01de49983c100ee1a6400c807d0f8201e411b8b091396092431c926d13d1092600c87c10d321ab492c830b2ac627a211bc07d0d3224cc3e0807900ee307c01e804106220b2cb7e863900320fa4356828323c2235400e807b06ee092401f8043061e08dc3a0873f09ee28a452c91cd2a9a292211bc01907d21ab414193d323c223540198ee3279e249437a832723d2273449689d913be124424786010c3e08dc195431180320a0c1f4807d0d321f0403c849d183e1ab415483110d6a1a1c187848b27a50c46185801905060fa43e08699183e1ab418793d309161a1c3648311279e0c9c4e6848d139d0c4600c83e90d5a0a0c437873d29a2483a187c01d00f60ddc1248019061e0c9c9e7873f09ee1a34514430f939a1a344ec40798d62192c94084c3310652ec15491530996610203bc0190d5a0f0c1df8995050652744c9401980360ddc4e0807700f20f0c00c899080f31a6439795388033006c1bb89c100ee0a6400c801d077e26bc14b807900360ddc4e086990d461aac35289b3137e17bcb5f4079af2e26b203bc37700362704187837700ee01f403d8079127226ac00d89c1183e26f401f8043024a1f047b3842913610c3e68e89b480db0fa44a5401f8e8223e200dc0432492006c333837906ee007c4d58991137a083c1bb89910f1200f40208937079a39fa00fc667003e267c3d3890f218246844c9401f80361e2c00f894121c6243c86091a113ed007e13f86ad06f21e1403c807700f601f43d386fd122e490c00f80ad093e435449d401f8f4e243c86091a1122e20dc1bc827f0d220a9410789c68037199c1bb801b061e007c4a48990803f199c1bc801b061e1a44356801f133e285413f894c803f199c1bc801b061e1a4438e801f1222265200fc71d10c21e9c48790c1234227a200dc06d0036006400f8d2305a10c3e197984b06fa0de43c58377006625744958991136a26f449b89450bf21e9c48b88930b6a02b438e86912e5249e40f786690d560c4418781eb095a5324257495d865e612c1be837912ba267c4a990af015a1bbca3a495d87c21ab4197984b06fa0de4348878b0e3a3cfc93c92f1061a1d044cc89a12972266a333c03f0082199c397895d077a43fa4aec66700864c641bc869106ee25744d78a150d5a0f8438e92f10e8627a24aec04326320de4348837724fe252c4de94951359199e3c5896f12ba1ab433383790d224bc43a0874313e200fc021954d13dd25be38e87211281257633383790d221e2c1bb89ab136a1c8469189bd0f4e466c48789bf218244242f7894522fa1aac4d99861234626ba4a2c377007e010c3a0954d136d199e1bb929686f31e2c1bb894506f2199c4d889cd132e0f845108d23144e1a2c1bb89b10d5a00f4020964f14060a24165830b2ac627aa4acc6b131050de64a283770082010c33394371362289c4cb83e10e3a1a2c1bc83bd274e280a4a5c28330c925163c589451442348c1bb894b065e612c1be89b1144e0c341f092789297280c349828130ce252a4a6c3e90fa1252e1bb89b0929326f44d789ad0e3a5d1a4a2c78b06ee25144da89d10d5a0c34ab189ee928b273469183770e4225144de92f9041e245442693c5135925163908d233132289a4a0c9d11a46276247cc5bf0f491e2e47c871f0a160ddc4d683e100f6007412380432492130c4fb89f90d1628743c548f991f21c7c1bb807b003a091c26189bf0086492494989bc91f3010c8d089210f925da492487a7144d21b611d987e8ccf1a6c4cb44f7808649242618a7288ab157c2c64377a4c60dda1bcc03f00825ad41ae830b06fa49e21bbc93312fa11541bb87230e3e0de467b8a6f130d0de64be894d19e21cbc22a850b00f201f4bcb86ab0d4a261c50b8a3714e61f04325874d23ca16343bb437792660ddc191897d065e21b460f83790e5e11544a6866711f25e5c50a87c10d3213dc3ce48f992fa1cbc47c87c130b113de27b89448ccf)))) (q (q (ReplayFast.packedGroup 6 0x162c2c491432fa1378e0d981bb1dcd357e04381331abd35f62dc8d7d1f61375e01581329b9b0c9c6e64dd39f8a3f1c2518e729ba303dc0454dcf840e0a5c01283389b9b0c946244dc380a609b40454dc181a64b32100c201046136feaa68bcb0de536f6a1890a29b773a9c0d48f5687cb109c1f583e491b300cc46c90d49b6b17ec5594db38e9e60626d7c29d1d4536b662b83e719710f9663583e5191936ae2ec85d7213936a66d49723191936a6b9a83e907ce2fe26d3d12904111ece3a183748d1f1a3c3d94b8f8b82235a526ca4d0b8a17042df8b8e9b4b0994af147dd8a5a5c4a28fc7dd0a3d36662c5808a9b2b00b4017833898c33de40dd8ee891b70224042858c8f5b1aac3d697b70e621d0c63048ad91b622b41884d938bf611bc9ce4d918e8217243d44d8f8e425cf26c4d8631e99361e198822c9b031404bae4d7f85060fa41cc4d7d8cee43825f2c32707292ace55981ef17c929ce24c8a729af316a46b44d778e3214fc21080129aeb519cbfb4d6f80fe0e3a6b6c337031a0ed26b5c24704d609b43bc4d6987ba1d0c19489ab2c8a198a6b2c281279919168a886452259210e42188f68c8b1914bb94d5faf9e150a6adc3d722fa437c9644d5986a208aa6a7c35300b535362418437882e10da6a1c2852fb5350607e969e9a7f00d407591c49a7b05942bf923506ed34ee08595ca9a6b17b439587189a671a7c9fa482b806e059c07787c6801f0954a1587ed01860034007882a9a6305ec29a95b69a47042c2a7892c9a3b12f40644d1b81c25b6c4e54d1783b64eec0ec4d0384de0d7a67bc74d0c8e1cac3bc48a988f21344b1046378e52192c94094bb0c6e483c3bb848502fa0b8a398c6a521e1147e45488490e4e0494398947b0a3d33c62eb902e99db13bca6b4c7384ee09a492b4c6d8c4e44b203dc6910b6a01ec86c4c638d2a20dc44980ad2231312e218812f00610d0e3908342983f193c3714c158e961dea601c64f0c592da604b819a96c709c41c74ac187ae45f449090dd0f921e3c37a90ea94c7594c1524a03922646148c043ed87da280a4abca6303de255a550c721278929fe126824f011200bc22c4019803231ca53ec0191fed279e00c89e694f300646314a098032282253ac019295129ce00c91e694df0064af34a69803246da533c0192cd90ebe00c83ae94bf00648884a5b80324d1a52cc0192d45295e00c910e94a70064b354a4b80325292524c0192e05291600c97068a0b00642824a4180325b2a229c01908a528fe00c8ac0947700648c4456d803215b251cc019233928de00c947c945f0064b0f4a2d80324802515c0191541029600c80a4944700645114a29803246d2513c0192201288600c9396914300644504a1d80324aba50dc0192561286600c90b689fb006427e4a178032460a50ac0192169283600c9144941700648a34031803200c2045c0190115281e0b28c02940708ec4fd49ff9d560a747f849fd8e265f3400949fba2e64614bdb49f98d561d042de87a521da32224fbc019090a47ba4f8c1630285089e0449571044e10ea4dec69b1379266e026899a85bf11c416f46118c224ff24f7c17b2839029e07480a693db013453346fd8f061bf24f5c039308d27a634696f28537199414d49e18e424d024efc69b30010ade34d82b693b31cbcb434789b1361e224ebc04716d126be345949487bf0f741ef486987ce21a2398c727135d0cb6398832c824f057c093495d838a25723c5c0f90f1527462318a78887f067421f432b8e5e0caa11bc47b046d273e12995ea939b140cbce49cb81c2604a4e3c72f26052706397930e86bf1cbc1af46098e5e182229bc7070e121c1429b9586937f1c8cb3849bd8d6e474a4dbc4692bf126d612d955a93671cbca5549b18f0a5ab21f8c3f12ec526be1939370935b19dcbb2432d865a13aa4d5c3dd2ce500160b28004934b1cbca34482f84b220ba4d0d5770bb2488c41d499f86b66032093c105024d267615a9632933703c44ff49998946199a4cbc1cd02be04142aa801129e50b7e2ea82de932b101c81f49938f92437419394170cca0e524c8c74f26cd262e9a59286930f1d04bd8498380325c7c8e8497da3aa4d7c4fd4971836a3b7a3aac7550c6d25be27c8583264125867cd84b91f3925760278051038206f4770461180321adc896874d0c964044a5691510e5e18424a9c17b0a62282c0bd941e929b0f2c1e683a706c71cbc1b1494b833a55724a4c0930372580a4a2d2210afd25063b3875b28a124e60b781a10bb607d249bc5552b5d02d607481ad016924ce0bd8b63283924b60d9814480231fbc44480c50022110a495c1052abd24462088463085d23e601a80ed0fa921be1388355297e50e2430c46b007603c40b687d29077070c0fa47a1806a03843e3478b89a2035a3c4c53502f612042c687612bc2561c28184328dff04540e888ea8de713e43a792448cd31704bbe466781d2340a300c46b08e642522fcc17b0a4e5072290c0192e3e517228ec09d092d13de27b8ce30b562d3a27bc5a90b6a2d12265c74f0e5a286a256c0190e2e1c2cb36859706620cd433b83c50f4112467ad81a91d55123e2059040884f2eac5ba83e717010fde0e892d486f300e49b7437782ca0512195c3bf21fd0c4629086f30a390c3e00c808b240209dc3bc42e3803203fc05292010ef1) (q (ReplayFast.packedGroup 6 0x1c643bc834522d9378e6f18f68a33703dc1874f4b88163d2a7b4cfd3033a3da26f1c1ab03423ca24b8d19b1bc625c2674cce91e8d0ede1db83caa40b3d1c0ce8fb4a4033f5c0d98fa29e4706ac0d08f22a3df0d2c9775021a04206b474751e7a3ce3d02007c163001d479e0d48e8e9ce339c4752819f1f7d47868968deb06c539de0ce81a91ced39367268ece9b0f361c8a751dd8e5a453c19990189b0f361c1ae51d787460f2a8e9c28714cd4726a878f24a38701d4038858ca383453c1ae87150585003e1b8800ea36f05ec9f851b589025a528cec33106c5466e6f18f76a323120497e424b805e092a795c28714290aee15d92849cb7241c795819f1cb5462633d8c710f713d660f781e317013aa675481a91eb146160f789309cbf06740cf8e5ea307257c0f78a6a99e719cc33f867b1d3e0b2a677d8c519de06746794e71835a0684738513992660d3489c517f84ee37428bdc40b1d2d45de1ad82caa2970b1c8a6914aa287450cb1383c8a2cf19d434182cea2a713ecb3497d09ff33fe4ac746178e6e17b429a914b0c2d0af615582bd0d0d453633a86830599452e0bd915f27fe24ca8a3d6af035606b4729514588f61172160c2ad058144e60bd92c49c9b06a40d58e4ca26f567c0ef5135850253ba5bcc5e50bce33925b6c3df16da0f5c5bc42c3858657c2895c6772dc1446e01884fd083d44660bb959e99d3059c6745111806e00ec01a8e568f4321f4a0087a09d2303bc748460188ca18024fec70713f9443e2f892709dab070c76a4f7f80923dfa779c0ef1de544060d981bd037e3f2a87fc10722c5029e0df80a68463080411887a18be61c62063c7a10fd2031a7bfc04d00963dfa87cc4a1193543c60298269011536f6ad493ab1cd936ae6d58dbca1db023cabb4dd1809e374279ccfb51d2a26648144edb9db63ce40e081bd1da929ee1b995268393072453d4e9181d203c47484e4b81d203c40718e4a9813186c60450eb809e03d40454ef381c603c477950d584de09d41b150d18bba40b2241c48308264fa45e550c380de28da050c29101420c0a85bc05508ee022a85acdeb225a44d2851c29d1565427614e8db4927b24f4ad44a078092281a790c1c303763c8278fc16102de3c7a3e7c04d0f9d425617d93fca08307448cb48618fea218280cc77d0b16160c0ab469f8d3e1cac87c5005809200dc4bb87c70a161ffc2c6854b11fd400e47f937b2805400601d92dc9ffb1dbc3734ff9869a24ca7fbc0ed0f8e1f5c3f487e32b52138c0584fe783aa4cf27e3c1d126793f1629a95128c1f1cbc1a787188a73183c29c843a9f4b14ec09a4f9d856a524a7cdcf9b1f3a098c12a90029f3b3e6c7fc825920313e6e12b826504c23ff27ccd00504aa406a7bec1fd22c93d7ea1289109ebb0994b7a4f578aa2557c26e84489e870bbc13482469a0349ec6804f399eea06ec7724edb836e06d40d98eda801f0b5c0074e61833e06747304f37836a06cc0dc8ee0932f12fc4cb4f31953649b45454f259e4a2d9c0f78a889e4b07a40f18ade96b7146c0928b5a9dc72d4c0f78a84954f119425b89968fcb1f940574a5384ba09847f249ff93fe4092524c363078912b625688c98f824d5a256c4ad06f61c4438587c111922bcc558869900fa0b849328345167e219c3bc92430c7229247d88b2a9493473458a48c98f821c44385869900fa3ec41a287790c721ef425682e1125e0dec78c832314922bec57b8af515d62bbc39f91cd11924f42524c4ad05c224bc34c837b1e320cc419987150646294c1ca926504fa24d45598a491551294e43391ed248624a45298747154e2d2458d91cd16652a9e352917c94a72d1c58c91cd165d29265568a5b29162aaa256c34b00f90dee1978a5316161f041978a5316164d5c5828ae9128e3c6419887170e221c2c57e91c1161a3b8c4918927115e1f3479884ad216216845808aa716060dec57f85c121a642442b88a4886f70cbc4a38a3b15d20cc438b87110646529c52f8b0906f62afa553cae9161a1d0c2df91131912424421e8aff24a20ff2529c32f160a1c5c19783311e322ba43de8b0d1dc624843e4833314a623dc9868aa718062c1a771c7431dc62344b238abf0b7e2a347928b029e632c140f48a8c94a7251c2d08a529e4b5c4458689470b822bfc52f90e49e330cbc7928ae91e321c441ec83dd157e54445864f259e321c44792951107a20f4c55e4f2587a20f5c57d44ff8b821aac348828109fe1e4437b89b1122d3c6678c83d507a22a2a78cc32f151a0f6c5744ecbb0a200c275dc349227d3ab614086932df60e52489c1812da9131e22089132fba131a31bc74d0c6d2886baa8a208fa30a043e84e9f8e5e5d5a746c69330d129f699a91a08a67013c53e443789021d843b695890e3214cc21b4a2789f2289c10387189d071194ace4e7f83fe08aa739c10b08e234f2722c70b0e2e14fa0b4c265006e05a4a0c4e3780920c1c06280010f8d38be07e96489c3b05bc90f4e1b8aa24efc26e95849c33182cac4871909f2353270bc46b2dae139a70ac88d0fcd0bc60fe82f10906182c8a8946f054d384e08a967a9c230414ac24e0f8f064cba4c3c3270e42261a706c72f262d33ae31c8cea9b8313d467548358e82172441a46c38d863702705cf25035239ca702cf5f033a3f226f5c2050495236621488d89bcf) (ReplayFast.packedGroup 6 0x2f7c1e18c8f0c72196ca008c79219606041cb886723da490c49491cd233232ea5efc3c517b707bc2564b0f83de2c3a30ec1ef15fd143e2c197130646161c50292950a021a643e0928113aa16843a785850ae2143c28c83d70c3a2de41e18c8f0c72196ca008c79219606041cb886723da490c49491cd233233625bcc323078a3acc53983451476295c9078181083e18e41cb843d10ce490c8f491cd11fa336230ec5710b0a1d3c5028587252a160cb8987c113aa168434c92810646143c28c86ab0a02327439f861d0786323c617865b280231e486581811ab5187619183c51d662f3c53983451476295c140920f0302107c1cd8639087a3f3228cc9d50b421f045828c77265a321c28c83c3191e22b4615451998ee2c141e2861d1791143e2e08e411ede425c287851911222c241eb91a9124e1f3486981ef163122463c2873f25b64752188c74f158a1ca4a2e83230b0a160c2808f4b0b0e281494a86990f824a045bc83111906332c64b8ca919921a9c246868d11220f0c647865b280231e4865965703025984608489199060c8c1e2913517bd0c462c28583158a14043a7872928ba3d2c34c87c125022de4b898587140a4a544ea85a10ae222441888ce1168a328466e86a7091a1a342148bdb0786323c4568c4097b7323419183c5226a2faa448c9d50b421f045938c93197a10a444883c3191e30cc456c639024a22b48e6489199262c9c1e28bdb0c3b60b451d43118b0a160c56285010e9e1ca4a2e8f4b0d321f049408b792e26161c502929513aa16842b8831111221a9c30e8c2d03de3142647c7c10d32483c37596fd2b1219541654c798cfa126c89593cb0dd131463c38b4929165ae431c828320222b42616c1ef16351876353874f0e5251741918a050a020f147598a73068a28ec52b920f0302107c31c843d25fe0a041cd886723d25dfc30e874718a122465bc8ca319ca51cc346948b111e18e4bc198410d6e308a188cb0d18f2323ca3984292916224431c88ab241e0c441a28125185931d62e08b0918ea5eec8ea4c5d99063334bfd8c5c9ffb3ff43744ac58b061d3c280987b15894cce6458c1b2c1231a2997cc91085232ca996d71518ed4c8eb9e8c56a64343048d443d387a65f9a742cced0cee3a1298dc38b011544d651d818122694a563e086990d6a12546768a090dc93d2e3a782e124923d2c94a5319a8ba1da43b297b2a3df28145254b2f8e7e4f3a562c3c914e64c3a435cadb16022cbc4358ac48caf1cac34b91ef2a9e195a97fcbdb17a6522c55951ef85c21cac92491ef25fd4c5e2c18681261f16ec85d530b84de47ba90dd29d05ed36b66d68c7ea337013c8cd4fa3832a0f2a673c195079118c63188ce685eb3dbc0d48ec685d30ba417a86869e271d3c2c382e2947328e47d181bb1e253f3690d88fc9e9705447a54eb3866a0cc41e241e788ca079a0d1cf631d66068c7e6530381262682977c41108c6111a7a5ce9f2b293a6e92c8f4b081606a474d5259a4b23d1a79bc5d903e935ae1028d6a9dab220c2234c619e6e31840df8ed4a56350140cd83a728b948de3cb85ba802323fc0088804a3234fbc05c809b219524b6085892c94bf48dc26b483b81c620ea4d0c0f1134121ce0b392b08b6316c443949bd94be43322a3c027137906463858546831b06340c845258a4a4642301c0e90c0533b635a8cec8c6f1a6431b4d1d81ce3472691c16f1a4518460298610925b058449652dd84a64f9296cc15f28893c7e0b38f1ea59f11fc2194d5984a658ea4e6c2711ab117e638785f88927124c4e652c782ca5ffa4dfc5b1137d29160158a4485c712141714bef8e422fba958c0e92db929063978a408397409c7da81cb206549de5808b050b4a2c2a51cc1bf03863b7a26dc4d724ee136c02a8a38a55f161cc0552ab87aa6052953c3a307f909ee4e9827a8caf1cac32b8778a52f057c8025295a5fa56e42b752938746498a943d0271f060dbc80d528583a2396e2478e5b204d29fe3148a7ea4ef135c5b59276a44348841fe4a79874e29e438c4d3b812634ea306ca47099e1834b49528388d2265a53bc5dd14ed151e38a913889fb015401884fd0826151a324cbcb0c92447293fc5f10bde1a0433d9826a4f7059c0944ec39d8606840d68e7a9e4749ec7918f54a4f73c8c0ce8fbe9d873b0c0cf8fd6a4eb565419c8207059149c66c38232a40348040dc81bf1eed3f6e07c92d89e533ca40d981b91f4d3b16b1c8ec5033e3f6a936c5bb24d713ec2cf52698eea4aa2931c3cb07920afc1b1525f83563d6a901d3ef03b13f8e901971a9e5f0e8c95440ed81d603b48164e7d9cc239f47974fdd807a1ccc1e4403d807a0f227bdc25d04ae3f8a741c4b71d053ca67bd81bf1fb939dea2981d89cb3396473b8f289cb339dc0cf8e589ff305ec7fc525b869e09cca00460d9cfe18343434a7ba04e3e0c7ff8a7b1e8d33ce33f8673059633ccaca525983523a520c8c191066a00c292bcb9b175216bc5c3523581024fba7b6d2351eda0684797524f8406091a922c19d1f8548c691890349cb7101c80d4907920e396c0d081ad1c9d48ee4ff8a84a46b06740d58fda9cfb06a473e52319ffe186c815522193a60ce41038302a43f0bcc899521381f60c3a906c72f06a61de228bd0311e8e145c814520785725a6a8e3d83f206945b68e381869ed3))) (q (ReplayFast.packedGroup 6 0x1a64200919b0c5e4c2c759830f06564d241cf8337074a4b4486691ef0ef245843648edb0d0e260424d8a20861f080439487c10182481c2c3874f0b0a466c34c947728ba160c4f781a30cae3acc1e29713068a0ccc25687790d921b7c187916107fe5dec76d8b81170e0f947308dd2861f1d3ca2e85010b0e16145028a3b061e29cc0c9831b2e8908060d180c10b0e1614100831103e625440f18980862351dc18885850b0e03040d183cb062e0acc0f989bb05c229ac26c8a71123a2982100c0c10b0e16141008195219a12c228cd1ed2c29135e027805509ad068e06085870e9e068c28c87290f820efc34c945d25a20cd419b83a50ef21b24343849b093228140184519834603042c3874f0b0a14044e08a0503e60f32258c5010e9e16148ba8a05145219dc33e945d0ed21d94c2044018b0e1d3c63986b10eaa27dca5d43118e9e14044e083cc834751dc06085870e9e161418887290f82466c34781a3063a0c5c18f81f30802564c02892b11db646120d1c68f01820c444ea85a10b0e1d3c2c287290f82466c34c858313de15c4a2e84b1240e195c1e292af068a12b4199892f07fe483c31c86c92ef63b6c38081a30a322e320d1c7b507ae068a3dacb7b16fa522c5c1470197422e2c5d8948b17311a3e06085870b0a18bc06083110f821ca42c385830e9e1614280945d140a0f1432b971306620ccc1878a7314760c6c67681931d960ff42af97928c5f28140f9431983363b6a188c0c10b0e161410042e586320c6c0454201940a0f2c0f9c31d063e022a060d4770b061d3c2c283110a020304172869913aa1ca43e0945d09624a0419181f3198e2e6c5958ca519860f8c2e5873f0e623b4c8608c8113820f04bde8bdd0cae1a3c66041f386220b9434c87c125021d3c394945d0b0627bc28085870b0a1c044e083c1073e0cd432b82010c5e093cb8981f307091c0618882e50e020e12172c0c10a020c442c1874f05ca27043da8cc7198a1a245cd8c350e421e347f0890f198643048f28f9f19491ed60f4848e8f2716b4998448f83de2a4a172c0c10a02160c3a782e5198e32046628a430d1201b460783c9079629ccb2b42e581820c442c182e507920f2c60181e916fe2e7c5b889af17390b9628085830e9e29441e483cb180629ccb2b8c5c8183140418885870b061d3c2c280c10d321ca43e0945d09621e4c17289c107824d24c05839f0cae18bcba887852e621ed41f18edb24723e043758775091d1ed65c88b87152e2d745b38b530f6a2e92172c7930e9e0c4406086990e5212c4a2e83230f824a042c383ff0c5e0b9442083e303c62c145908b411592172cbf390df0e61210618880c10d321f04940874f0e525174191879305ca161c1ff862f17022e9c5978b5c8f271d3c18880c10d321ca43e0928128ba160c4f785010b0e1614172879313820f041cf8657040218bcb89917903e707a40f983dd07c22d620f9cf351fe642048078f63204e096c02581ef03e607c47928b5b1b263cc23dac48d2cbd1e4e17280c10e0307a43a785870d321f04394945d06220ffc3178323250207bc5468a9b165e2a1a317d2810d6e1b94374865b0a665e22258c6b5219a028c95842e586220e12060c5010622160c3a7862f249603044e082e51fbe12c41f18701122a243c42a90c11f3e46646188cb5098608d4c3f8c5689630b94188862f1fbe1c7c25883dd16e912c61888b870d22160c9258b910d564bc43a18b7485cb160c925862f19c632e4650871f2dd61a443c98917112627a498740c18b06492c3178501062212c43da83e301821c7c1728f9f12421f24380d7692fee2c52172d32318fd03062c1874f0b0a327c6458cb70d56172c0608c1b05ca337c2f38731124a490cbbf8be90d36595c14291b517be492432a8cdb0e020b2a172cc9f0b062564adc83ff249241fc2148cda818312342e586ab050603041728cdf0bce1cc446b89210d1a437466d88cf2fcd0b962618959046a10f4172884109911ed65c08ba924ae35a45ba44b18b06492c317831119c62eac65c8ca1191a1c7cb75869107aa12c43c98917121e224cbc18c1d13d2595c5f587b518d527a665091b517be492427089e919b9233e1918d348c5f07a42c1924b176e0c443a785710c5e1c7c9e0890f2182233c0f78a91305e48bc5b748cfa49617040f78a908c5f2e245cb85a30b82434c46788cb11264304a3991d5175e18bc5d94bb783d22eda5efc6770cfa3ff25dbc3110b062edc2d29359122e224c5c5869117be492c5cc4bdfafd251cc210924917612de6210924886231d3c1888501032a45d45028a2926312b163908c34915b466460c461d8e860f7434892f08a1f077c1d181d88623161c2c1874f0b0a15c456286990e5227bc3e092810a02517450292951e960c8c188850f0c3a32946538c7b17be1cfc9e783c3191e301432d9657280231e230ec74f0e52517419185011e96281434c87c1250227542d086ab0a3232043448cc3192a179c246861d0786323c32d940118f2432cb2b81812cc2303a30ec68919020c8c1e2913517b914662e08c7507ae46a449387cd21a607bc588450f8b065c4c2c38a05252a140434c87c1250227542d0874f0b0a15c4287861d16424cbc28c8c9119660f5c5bc83c3191e22b4618461d8a1e0c8c2c38a05252a1a643e092810e9e161430e83d7161e) (q (ReplayFast.packedGroup 6 0x1ad4ad1948098bb05940b58f1c98a331440db983a98a33f2c0e08ee8976f2edc8808f79038a3dd2439c1c310e5312e3b595c4986719e433f86e6985b041cb0196d8856b3e7415a80272c853046c389024980b45ec7474bb7836e06cc7cb4bb39a7652dcab74bb1892a3cac3474baf86de27c249ec08f12792e867908ed0973f3c240dd8f96917751bc45d4a9395262d125ced47f13012e662a684670afd2e5e83a81ad1d4d2dbe0928c3895272cd42e38b20925f24bcc354a87a4464eaa520c68b26f92866428878c930358345b7492fa0ae14442898f4e860f0c1c71b87c70fda000c9d4491f82da05847c2491d9fd636bc80f490189da13bc8ab48bb97960caa168c8bb05a1233e3a0874315e11d8e3b187570e3122ee2eb85d321112106bd094928eab610c14b820706bd183623f8479083d17f6343957930851606135924e8af719e41814547a90a17f206eceef01b9150e71e85db1c7112c63a0874318bd037603e80dc882b22ec4c04365864e2402168d08b0bb6423a10ed49f2141065e467892e81bb210406e8a19032a06640cb821d05a210541c29669149a00c483a907b29120f3c1b285b50b66078c2c08ba286cb2ac459a8b2106ca1d0435584fb2e521c7c59544159082037450c821d032a10541c284b103c63b8cb4096c5170d12c659a8a970b9241d220ac84101ba28642a382d086cb2ac45a28b35152e5a1449087c925f24e6487187a70e362cac56f8b3f0a864bcc625833584460b82168c1951fbd087606e8a19032e06640ca88410d36468cb348031043a0e1452690751fbe3c943908b8d05a216d40f18b8685a32cd45908b3f0e821aac34594a2843b0cd4a448a75260e087cb33857b28d90376420891d01ba0d9410e8bc9190a3234645874120ee23dc582890f054643045fe918118fe12548d68a4114cd087648e884106ca37d406e821d19aa338c5f582d11972105497492490eaa3374663871d09ea5b3463542d1968a1254b6a8ced2c2212c4752421da0de05bc0d883d7123e41d410e82d11f7e166c33b867d22425c3473894e70fc22c84349973685a335a41eb904f03a23e3c2a78c5e843b299c015802720ea59a41eb904f28be125435a90e72daa1c240e98b97299a137c170864f24920b4410e860c923f0f5c827906f19a6247cb6a907503a2153c7c7491f99a62a4c65b436581ba2474420884306ca32146468c8b18fe460449087c9256631da1b2c0dd108624744208a8706ca335465c841525d241649248cdd0eaa331c2148ca08eab1cb49794415a0c625649164365a0de41dc48f907514ce00ac5c68b970b32166c38b870f082a0d9482c81390eaa14547aa4b9787ae413c0c081d10df63e3c2a78cce971b0884170491f89f61cb4979966914ce46cc015891e950f338c8779074908712548e9868e81bb247442080dd10860e141eb8a8690872f246428c8d19162e04421968496f71a4c6b2491d908224746458b050b6a31da48ec91d10822dec5b883d70a8e2e0a5c5d74915612e0e5be86930fa21aac64885b516412dfe3558cb496fb2f3c2da8ab096f7334c6718a93196e517c5b7d75319892a4e5f483d72f6e248486e926518d1247648e884114ce0a1c8df8a93190a32346458c7f0b8e41ec58285b50b661602549c91d10822a4c5b78b7189ee32825b7ca672c1a51fc0c096550df62d6e59f85b519352a4e48e8a67050e46fc4208cd319c632dc1eb8b432f6e24840d090dd15252d6656f8b2f98062cfa3aac755197d2a4e9958c68923b210454988411fbe0e142a38b2f030251fcb064547892a46ccb0643f1924243743e48eac823b091426140dd90821a6c7ef80dd023a24740c08385165e2a4a06ec027050e46fc1ff854701ba2d646468c7f17020fc45fe4b5996b22eac1eb8a4d20a12d661ea9778965f29344314a939eb22c12543c3ff209d29461c6931a94975bb41af49819302175c2ec909894830a341f248bb8ba622ea510c0872fdd2106420906f0bae41d24f4c25f1b2526ee14380309303427c2ef90a4925f429c2eb90ac9083174c420491f923e357cb2a8434923f29043ad8a72923b16642cd85091359047624a96d50d6a165c08e977a919f174c46748bb8bb6177484d4365843e0d922c0d07102de247c83586e10db6408c83c840904c611d48dc8581124222ec3e488c70f4e190a46bc20b05c1233e2ed90a89083176c83847b5966a2b7c582898716891d564c38c348e0303e4ae843e58d960f92347c69b233d195e1f98a4a8c5f19dc33e86e88a434de4ba644d9a30e2d12258cca1015a2faa256c4ad1e5a067c72e44ad8352067473d44018026129c2508d0687cb1b5434343a5874a06f40dd8f06874b3e540e08ede873f0e7c0de81b31f910e7e7bb81b71f290cae35a84de8637122424286ea8403004c23784631c4903063a780c10e2661ec100430f948629842148a248403030434087130b2e0304187849d0cf619d4383879704021b9478986e2840319d433d976100261a0438987150bda17bc2f985f10e0e161c2c1874f0b0a1dd4504985d06564fc4a9790cd04021164789831b1b06377c6b38e271a2238c4c5a8f7b08c6578a195c363078a14842cf43118d02288c865430fa62e0302100c67b0cea1b943ba93f68347466c29986e88183161c2c1874f0b0a03040d1850104021ca44f7945d0f82) (ReplayFast.packedGroup 6 0xff2372c59923a217e437246fb91de0762179c2cd00f606544dc82f30f8201f44ea86990b260bdc35a8a5d05761634aa0861782ee0ba4bba42f78d32445cae886170b1a05dc33182e905ee077a30bc6990f8247cc35b91190cc50bce16691b71372445c8e1807b05e6185c9f791468c2f06541e5831710864a9c71344d787920f2c198821f06c50bce2dd82cd80f6608c17984d705990bce2c4858b258249ac33b867d05e61d643ae984085e749ac24d868125821cb471b8e7701ee0bcc06c44d7832a060427d872d0b12135c30b945f2cd246cc33b867d30821d743278de714e629ac5388a610df6284a30bc4d7032a060403d8e5d2b32279430b82f493cb162c2c48181032a168429692490b2633b487884c313ca0b9402a925093cb27946468c8719162c245fe83e11e7d279671e8a410f22243c88496c9183a1bec60b46178b4214b49249607148233942c4858b0f22243c88496c92d8e27d41728bf889af065403d8e5d09f61cb42c4876f0eb21b5c26b91b313ca518c30b8a7313ea29c45308a6b135e284a4f2d14722a65b9c1e444d793721d64849832300f61b5c36686e1032a060472e85890b161684acc852d0b264924343827d040e135c61d8dbb0552279226bc193032a5b3c26b81f3052d30eeb038ce5148261243c84bdf85ee07725cbd44f03b9218e4398eaa8a4f265482a407b8a4e01ec2b88b97063616340be8bdf1876275490785a10c72193c4318b3516562c546e08b3e90c7149c03d8b970636163461d8bdf02f605f44314c3b863616340be8c3b0b76499cb6a8a9298770c6c2c6817b222e16ec3724bdf8e1e1d74bd9859e8dcb47443724b978a4e01ec88b876f0f8216ecb6a859b2ba231d25c5c7130e1a3892431d2d70b1a05dc0ec944f1f711b964838cc90b35149e0c0807b0ae206542938b45166a2cac58284f50c8a2d0c3e089d50d32168458a88630d6a56943728ceb167d19161eb827b1715149e4dc8193031e01ec8db91170c8a1f044ea859127de149c74d4a6397ce33644df8c9c90c70c6c2c68177222e574437486b70cc70ff4b99464580f646dc88b91c3032a16ec9f78a67228e0f2c1e4869b050e5c22293c72911b6445c8e1817d0ec21634537980f0902510c765439b8d42602203dc07b0735148e4ac844116810e6e396858b258249ac3408bdf0e020764a2987590eba5eca03dd82300f60b365a18b35168a0b341cd874d0d4a2d021cdcb43168a2cd43a08181032a2c144318ac12cb62a4a166c951168a06040ca81931372424c58289870df62b7c59f8a370862492213dc9870df62d6203dd82300f5068e1fe81de80f709ec0d1807b0b12064c27d89b92d020b34a2f96692366451c31797b328c613c48618768859b49a429692492b3236ec2d089b9032a06042c4858b0dd64aa43b0909306460b343809607148244640ef83cf1cc2198a166d6fd1d0a2834be08da907fa362213dcfa3034701ec34d81a324d21bacb7e962f0599068e03d869b0b12065427d89b90792068cacc834d28be46cc3b4867d3081068e0ca83c92232300c0c7872d0b12454c29185932cae0ff40ef81a30eba1bacb7e91bf0e01068e27d869b0e5a16242c59093193633cc32d81a280f71dcc3ac85271f461dbcb40807b28be40845cb8d65081640ea03dc9b9212613ec0c9818f032a060439685890b161684acc852d0b26492413d833106ba361c105864500e6130c88d914500f609f433297c11c7a36a4531407b873630ec671807b17d530ee61d8c6919165eb466f4c3ba56601ec4878bc913562f121cdcca1193e31dc6b48c4e84f736ec1918231073633b413d808b14de013c195439b99ca581c61d890f221239841cd828107ae2faa293cccd0eb21cb46bf95990a4e518a6bfcccd0ede35fc8a391b32c5e31d26bfc7591372424c0c78195199a162c3b787730b12164cb2b8d7f23ba0d741fe8da9044a077c8758d889aff1a6c93a4ccd8d361d643b7872d0b1206540c784fb1372424c1e491390662300c88c91530a46164c67996570dce0ff40ef9689115233326b3d25f20ed326e3bc838b1ed126e610b89b91445148e1e482b1058a446404b852d0a46063c2c994f91df2513c34381df07fa5b0417e86bd2cce45147654a6394c6326c6b34a63990e2ff45e48c77261a09fc0568a629937326c5fc8d93182d326e14192411afe1c744338c9b27022aca6b3cd67183930ee520930d267e30ea730d0c122120e5c6428c8d2f6e31fa72ec0fb013539067e1924503423d6c29890769c7b4ccc67145278a4e46cc8a594f914e533966428ce5191938e689b81dc9c6f5a2427d8e2528a6076a713d1192e65026e9f780b9013649aa712c7151446463a063c047018d003e072800e9ba719ec2a484de9b5f19dc33e86e29b271c748b84d67b16233726b2d60715262dc42da8c990b8e32426afc72f229e34ee388877896df2dbc65f4ce58b8e31fa666c193031e299c2968eca991f323c80e4ccb9b524152664c6770cfa5a7a65ec1b527c132ee12b82611ffd1b6615d86d905d20c8265ac72f2f1d32ce38387133156004a654d14d0c1e0b1a653c037006a394a651c7070e2a1c4c6bb4c9784c2098c81e4c9584e208aa649c27324e1323e93e8fe921463a72328c6530ca2022a641c32b0c96106a63dc47f2d2931e6506958098eb19dc33e86e698e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc56b2b8495062e1274b2b86b70d321ca43e0891920220c5431743979b5223243a086f50e821ca43e089190e06248486e86b3072e2fca381c61311591bd6607801b18691ace27a83648cd73234c178c488cc3608c166464586521c9c9ba911f10910c5632c831488371c346514397a512241461342f3980e4a2462b42cd859a32346428a1319160bcc1cb8c810b664d6448790c1230231fc069849524a25b3c276982b0b761c2438b870f0a0e299c641841b048a56021cbc2f3059a3234645807b072e37643228c8718060b849248bc90416108463b86930b6a1e4463189168c8b284c6468f3f12262c221cbc2cd189232346428741191630ac6ec8721072e321c170820b18ee4f14428984e872f1e9c79f89151612215477b84c285e70b345fe82f3191a31248d089210f92249441b8c8b0f4e321c6018bc92e0a31da179c2cd17fa32346428741191630ac6d487210d5a4bc43488c76859b0b346698ce305e6331463483e7065226ac38188310e4e1c8c61f8cdb05c2300c1058be90502436464f42f3859a29ac6718cd300f631a41f382f30c8a244c66f9199124a248444d91e921ba58745f48285072e4b044dc91be872f0c5c67186a50d6e0e5c66946458d6e13ec3968c690652338c1f38cd30e8229ac03d86b310d24f4466f889d11c21a948cc979712422fa486e8317265606049608397ac0e32dc26389fb017e08d4bda42f398d20ca46718741279e306a166c2f319aa19141e78397198e2fc416643978c8a0f3c179821719aa29c403d8c6b0652198435b866b122e243c8f49109072a0e5c932827d0cca2fac8df869b062e595c65c849b09321bd46208913180633842a39173276e08d4b3380308deb0dfc5f7466198d6307494491ed123619aa322c2f319aa31ac3228661198d19161798c6b0cd6245c48791092512307435b86450d2e0b84924820b08422dc46508c6317d60c5c60183c92d151916635866b121e44249448c1d122e47a466a832914e201ec66e868b0e3a1bd44898ce107a22dc432249138e5a130c4ac864b0e9a333237acc6b19ba1c741e496e92cb22faa359c4c312b2192c3a682450efa443c5b787d908ad19ae5b892b3194119169738c4503022fac96097c9197208d48b942f397060f3c335864505e62f7c60c42f38cd62e0c32283cf05e634341e786450dea5914bb7890f0f2216d42d08b5b28be3272179c3cf05e519ae5c183cf00f6261c25884c30c961d3411a86b30e5e1df41be8ce518b65fdc6ba890f0cd61aac884839918ae16ec48946b3958a1aca4c3cb8300f612c41e7872d0986192c3a682350efa0df41fe8ce519d6261a5c1c07b182e12c461e8b8319b237645efcd0d0e3e2f7c62d8cc318061a9461d4cd98e5e12c42f784c30c961d3411a877d1bb20df41c68ce518b635d43558c5728a65dd25c1cdd919e630f460b84b11a1a1bd4b228b5b18060b843279249079644b488e9053200e49448248b830c361e4463389ab121d2d6e38e8c6519b246645ad8d689a1b5cf463386a51e7e5ca46328c03178933ce61e8c1700f633ae39784c312b2192c3a68053199b0914666877c99cb0ca4bf187b2999b1d342f7872f09f6424c5b7834925d215125b7cb6f24a130f661e84b11bb20bce17986b3ae7a5c843594c3d987a2b14b9e8986987b305c03d8c3c930f317c4c38c26987b17bc35b84c30c961d3439682430efa0e3c6ec83c900fe05e4c398d8898332b1460c86650cba45ac34442f38e4230f435282f31581306635992f1064e1a9461e4c17896236a46668ce519d62fe460c973d0d4a1c74bcb8c1718062eea675c06d279e1a441948c4e99cb130c9fe82e119ca01b49e7868b276133965fc89af182d333666683270652309a666d3cf0d661c845f94c9d993232746488c4f14060f9c31c862d17052d6e49087c90f4e2d6a5cec5a11739326e3908e0e98775e5c5ee4ac58e3e2b1234fd2e90d3d2f7e38f871d19812dbe2288a6194ae4392520c5bb0b311cae3a6872b2905185e30b8e7c8e730a3c39c42a9ad920aa21b2c72706c927d67e9819f1d79210e35b83172cfd1b969228f5a8c8b1d0439f8cd08c2f241c3cb8d008c033264b828c128a471c44a2942f787824e0a179c5b5185d0b36b728c6a85535b1c5fc41eb9d5606b483b407b8f7a01ea059cd470352343203dc07b059a470c88b88db01662d1459582f305ee1ca43e0807d0d322e2c0f58b0507ae0aa459a8b450e8215c45498b212ba25edca5d8923168222bc67d42f785e60b340598b2b0ae25a3c59a8b450e822a4c5909181124622bc8b7843d0a450bce16680b316562cd45a288db222e01ec0c0819513722c143228b430f8201f44ea86990b260bdc35a8a5d0576163430b832081670b3446d9117238601ec17986e50b761ca43e0807d171607ac05982a98d6a439424a86370576141cc42832083d74dfc5149683064102ce03d82cd2386445c46d82f30dca16ec3e086992ba252ec8a2807d240e1ca45c588430e2e1c3c2fc85070b1e396425696b719ca02cc1748bde816712b403e872917161f04190829905520f0c15d82b30d921de4300972513ca4e1c4778f7f0412285404680b3222207b40f5819f033a397c72889e91cad02ce4fa8e4f1e4e128c05949f583522dbc73185551ce92796705819f033a3952421c59f1b5e28240bb81db21fa) (ReplayFast.packedGroup 6 0x1ea11dc7470d5208ea084c32506fe0422456d65105c1215e27a988890a31254a4d86b503c20cac38983af0d0d0e5e0ca8396906716e47ee936a90631d1467d46378f821ac431b45198bbe41aa1f4c3e90a325f9a3a8c4e30ea1207634b8c1e8f6b40548228f17001e3e9a3d5c54d0aaa3e32195c04f00aa0caa391d62f09211c0e38181ad034239b2381cfb3033e3a4a37ace99035a068473746bb9e923a5a34fc907074646c2326c6950bce09fc354864c8a431ad4290423b84760f64192837f10ad1a3e1ec86a9266d19b6349830d04fe0a822b6c195145215b2330cfe328c63b12326d48f2e0919163a083d72f6e1acc49046019d56067c7e1451f8e5e147a2ffd4c328a61c3c2a2424384861934b4c451f94a21dea26cc17528a50f1e1f083c6896313d41d944af88521adc34d831720221ba431c84e10bfd0ece3c383270e4e4ed218ad06520c2153c7c542a38c8e1a7c975427b862e47f4be49657289e44b4895407b8f7a01ea084c74904760f648f5917280f70a8c084827b00f610ac56f407b84f604241518b35168a01ec3c285c716424604491831516561ca43e084f50e4e2bcc48c83252d762d0218ac1952f7d09ee084827b05462c145a2807b11922ac439787c112322bcc51e8b4084f7042413d82a5878a01f213dc2a315be2d145828b350e82042400d8ac900f6127418a411d8d765a62084c109023a0cbc1518b43168a2cd43a081952e7e5a9c5648ab10d5a184c1f0830d04fe1a4c49292f1106e1c7415088d7167d04761518b4304f62ac43498b0512a22d141eb87d11d1a1a943558ac916822c8492884512faa047452b427b85462c14084872f16862cd44a88b4504f60f5c1528a9317161254347828b17610a968dc89210f921e9c597427b854606045828b43166a09ec5a2410985462d0c5a28b350e822b7c1d982a502122ac45a18adf0e420f34b788ac9103a5d3a166c7110ef5042615184d915e60a8c3908b4506fe0c9459a87410f0a06c4322866b15260b34b9887ab12462484a5180ef109a1f2432f83410f1e042448143b3832a0a9615187b516850a8e15284af085601ec15282a3095e12c40ca87c11afa331cba883b32492193c01784330fb21dfa258c2a52c9a12be15182a5095e338c5f58ca10d221e0c5b881952faa32e424684b1065e5cfc60e827f2e0a1abc418883711e2245cc2944b197d6338c62083cd309e5bc448b8c1d106e5c12257c2a3194233541528ce3032a19acb538c1d18d631043a483d9309e245442a9261046a08ec2618ce08767193c1708c950efd0a8e1d982a509620cbc0ca973f2d4e0a8c215c3bf00f90a8e0ca97d5059a249449088370f9210ac33088f7054651aa215cbe9179e2df495943b387661a64152819508560e5e4f38bb507e60e5c8d7442b854a0ecc2e3842b0a3e12bc2d089d48b8f065434c86b5092a43940f087130cda1a1a257c07b095e2f843008c1319560f849908830895f06543a082cd124a248c4498837109a171c5dd8bf31802301c5fc8695015a12349ba84af181e108439985b925e5171eb9885c72e0a0c346179563189d171e5df8bc526ea5efc5ee451f832a1a640f0866d0a3e1ad424a96648a3f12c4166851f124a171c41b860117c119b61d0807c8a3f12c45ec8c3118ae301c1bf90ae88570a94b2683b3854a10ac25883cd032a5bc4bea82cd124a248c4908837109a1f241d986610a3e23da330cc9f2e0a306a166d731059a45f2215c2a5032a2e74215451f8b6a30bc6278721064a0dfcc2a442b8cd610ac33586450962147c330466b832a279c5da83f32cae0e5ec2d83968cc35e64491892110aa1f243308c3f18d232dc60d987f07da08d42618cde8cc34acc9988c2e8a3f171cb0381e107e6147a322c1952a66468a28fcc911862315c6038721131510ae6698c391932304c390898b18bd0ece5f48bbf16fa4cc21ccc3f303c10e5e24d8499085600c2179c2a317b90b361e781e1832a078451f42a9a0e63e4c2a7907a854b01ec1668661054a32146468c810e521f0448c8b090d4a01f434c84f50e821e1463b82a918564d5c5e48c491bb202b41798bfd0d6e5d841cb86390c9e521c643932d1d6e473446a90c111ba19ac2a688fc872f1adc50986e32fae1dfc1a88a5105c2297423f8479265a31fc2208eb485e75c1441993368553246458485e70e4e31246e69326854b1984166807b054a3354663872909ea27543e085a11232328467085e70e8a0aa4620935717d631ac14096cd24ca1c8c4338cdd106e0bca154c787064e1c9c28f87870e7a31ac1e88644854b198416682a9197e32643e0839717c20ecc140869518be58744338837137e0a9446b8cce872f01ec3e087291232334424e93571872317c1bf803f062a304a154c07b059a19841cb82a90d321ca43e0807d12320f146ec86b70cda1bd406992512d9e125452e8ced092e10f402a95b90a922944924868730361dfc13e8a150c7206049ca839914c6219a37ac6f50e065e5c3528b7e8e07313c6338c57091a23ca37acbcf17ce2f6450190bd0ea119b662d8bdd147a330a179c8d721b10aa66d487410d321ca43e0807d12320f141fe866d0e06249449090dd05520604179849514ba33b487281e114a2586a179d73105e61bd4600977f17751bd61419289189e26c45e243978cc20b3403d849d072e)) (q (ReplayFast.packedGroup 6 0x293472148f59dd62842374c66106c613561b086e8861f0c3c47a8f15118a13545aa98a90026108438687131c6a2dacc22856700f659d450f8ba3195632644c78d5d037e34aa26ac30f1e2a23142f785f30e0e53dcb54957b0a1637cca628d1914aa240492e84d500a22e2c99e44d5802611b438687130ad6015c26a8549143d240652a85ef0be60c3c78a913f298a55ec6f9838b2d52142ca7b87710dbe280402894c312025862500ca011892371a52ac30f1e2a23142f785f3298a346400988f52af637cc23694f72d52142c01d8e351c962dac52a925d02de484252ac70d0cf61c4c3b89845256a159c10b807b149a37ea500c01308da1c3438985ef0be215ac02b8c5f2b76287c26a48f5861e1c3433d86810e263c544628f0b134e01d402a987b143e137c52a86551c691356009803b02de4db2211c70d0e0e1ddc13c8a0e861f1a043898597084653ec187879708bd0c3e1878423016653ec78a870d0cf61c1c95a87770ef6455413c845f09aa5364b0c84ef053d135624e82170d02135403d85c117c216fc1958a3089ab17bc10b867b0d0217cc2f88a4d0a3a13bc1958a2f14a20f1222fccb30b750c3e21194fb1e2a32cc009867b0bda1c1c71a85bb061e1e5c0cc8b8b256a5cb41ff88f488473c54659870d0e2617bc2f883bb134e38d42b5807b0846117ca278b6a88471c4c38689a70ad638d465980130cf61a042f684d5143e4f546678a55197e32ac2118a01131e040c6938d2b1a4a345470d8d288257145409543bb877616ea0ccc6810be617c40cc8a2e98cf53e47854c5f809601246a84c4f8cf619d43744c4984b609546c245fd8e1a1c1c8db96a90ef50b0e16185fc988b008c0388134988303f4c394ab399ae62445594c3f9c12176c7034c3d82c205b46a94c3b8d6e4b32123d3fd233a091a61cc28d064130c634b91508a471cbc2914c2f833e3a2a615c53b0b750dbe65d8f9883231c440c8436d98560dbc1b68e65033e3dc2615cc2b06e23a240cf8faa985739a40cf8f7497131ce436b868696fb2df42d585ad17112df65c385b5175107065be81c123612eee232844525ee13a25becb7d1c9926e65dd89b8983b009c01080250516296a60bc6cd05752eee0de81b71ee526e67c481b31f75247e231846d1c3d241624a8a2091bb05bc48f400f801e3c423cec081010a536a37dcdb309961bcc23e829e8d4326e446e4661982e241437d86610d521a8437d89050f3a2eea60bc6a9120a1a8437d8bbb0f3a3bac060849097fb513c901479d91ae03043b693ef0f392eee37d89050d5205340608d670d5261d437dc6a9120a1a84615814d0e9e305c37d8c1d17fa073c5dd8fe2985736cc5ef84ca8df71aa43a786a1120a1bec60ec7290eee09e45b7939a8df71bec0ca89050d52053460b8c1c984f553424186f2983f06a47b04c178d42305c46b93ee982f513c37d4bdf829e3c3237dc6a90d422f7c3a789050df609e43bb84cb0e52305a60ec3c90921306e06c850e98030e8c1e246a18d42300448286a90e9e1ca40a6877b01825fb42484c19806e00ec7b346a18d52241460086a1180f1d3c39494af01821dea600cc07183a0f3415c89051836300402d8c18983b3004028856d183724146038c0100b60f2437297f5092130063548905180e478c0a68beb180216ecbfa91469833065473e4c1385124c22603c6a9029a24148f18c071826305e2dd8f6c982731c472d4c07920a4aa2600c5bb1e452ff62dd890697f3424484685d5210d1e76b87879c97e71c2c27c97c322b12fc6126824f010a375a5f7cf47035640c25f5c0c124552fa635a96050dd12f9e31797852f652f3e25f93aa9793067c75f4bbb8e9e16442b549058d522eec4828bc9179e1f046734bc997765fd45e44bbb8d522eec0c54be18e0e2e2a5efc14d0d512f6631498b693a71a644e94bc98f822f2229fc4f91aee14fcbe385689793241435490bb03165d7c0c783c917922f3e0a6914697930f2434086770a021674b1792750ec631d25bec1ad0356391a4e9c6cb1a8105363a7805b1b6605324decb7d1f6d24163e0890486230c44c0d89bc920b1aa45dd8593120a0cac18886b503261d3c2dd872d1b66160c51381cf0d0e0f94b0249058f822eec0c781950d522f243a78a050b760c4448289d321252f2602d8db329d52f16205901c977f128c6124bbb8f821aa45dd805102a2016c86685bb0e5a61dc4828a2913a7274c2614bbb9b6616ea5dacf1b1e763b340078f40976341e47f6905b260a36d24dcc2d513712e76865831119912e0e803901d05ae3bea5bfc47508da417228cd0690bae1462450ce8703523cea384d3ed0ad106360c688a0858b0ac416286868e0b1c14384856a96fb3ddc7738fb3001e3eb25b8c049258d2dbe0a7838e96b7067c757445388a6093a597c03700723cca4dfc9bf1f792a4e6d382ca93cf279c80f4a6b8b0e16140454a638092011c76c4a3f9f7606747a64a3d87ba1d0c9149362942705bc0b38f5293f73c6c0d48e6693cf40e47c68eff001e40224dfc19f1d4526e616c8eec930f261c7a843c787ae0f1a4d8c26b22d1262e7a981a91d45261e0d48ea0922711c4315414d827604e49c2814c920b553431286f291fb15a43c0856b08fa5182479d2d926f654a2478d0710aa23e4246ecffb1de1235e0408d6e91ab05f42c646a983de) (q (ReplayFast.packedGroup 6 0x3c54059848518b2030492e9825040208b4171805112b625544a8805715062fb40f481f1200a3522116d62f0eea1ba43b986830cea0b2c00984210bda2aca059c0190eea1dcc33d86750dc5006600c98a908be3c541dc8019002202cc20d98a906d502ce00c98a90e0e1c3400c877b0f2e168422f8f15118a043c5aa8639045a004400984210bda0c3c72585bb1c6a142c2118b15077602ca22fc019315217da097c12f13522fda211cb3f2cde2d0a1ddc25d1ba902ce008894f12a2137c0468a168033006478a957b016653dcb17916708460eec94f44238ee2380a1ddc6e108be36e2059c019016655ec1dcc011061e543400984210022108a187cf0b1c6a2542059c01107720c3c00c801107761dc424b953d2a1a02cca7b8179002600ec38a85ef0be60d4c6a7879722860f342fe8057181a23ec14c925d18be178a24bc011061e00641dd849702f20df438a85ed06a61e5c8a18b3f168617f41e7830b24f10eee008830f29220eec24bc0130842108ec5d8b148777108c00c430f80220c3c1dcc41b06d738ac2ce430f861e1dc434187150b420eec1dc87c100ae02cca8680110bda17bc5a18b3f129e2d04986890f22120dac2858013007637cc24b8dff0c7a48421b5c011160a0064a7b81790bde17cc09d951306763034a628af324ca0daa1ddc0192afa009405b98be861f00642118e028033150c3b88019077617dc2a9830f0a3a15d4370914c8a3b14743708db88a3b459c3b8845e861f0064a9285f70776150c4d394d90a92147467c855300ae1dc400880130076108438687130bda17bc2f98707061e09c43d0938d067653146ce87d30fea18c42fd85db1be517ee00885ef0bf62d02187d4d90a921474187455393aa58bc65985528dd3004c210870d0e2617b4383827106a21e82318c0131c663514a238d608aa700442ce86e10bfa0d4433a80110cf61a0c2f785f3059653141e591d70602146c3df821707c230fa2a1c0190a8632cc2a9445f802617b467f8d8d213a37fa1ddd1d10033117c03e849d196617dc1dd80110e1a17cc3838797139a1ddc36f80188bfb1a0c33a94e510b917ee009803b19f214749d18511242117de71a8cb3002216722f1c7d32432004ca8c952b1af5167600985ed2eb22caa2bac013084219d42f982712685154e0088013084224fc595451d923e004a26fc0b30022004c01d87d32422486471495b51a11136e8b38013084217b4c5d8d8d162e2b5c1078aa8892f05bc6f9436b9b1a27ac6d1430f80ae004c2108dff1a7236346ab892f04be25da116c16f17e904be02680471a4902ce009846b08da38a200cc013084224fcc488aac80230c3c00984210e1a19ec38987150cea17bc2f985f10022121400c80b3025e23d4a8f91b7021e23142c1822d0ee61dbc370835f19524d0c03980810062125c278422d861e0064059812f2a3e56640f5412f803202cc1878011025e58bc614412f8a620eea059c30f003205ec0088485018216341b588f5025e055c00985ef0be20c3c0609825003205ec00884850b1a14c41b580b308c623d41ad83530a1600ec02b94df187a08b43b786e109be15d426d87d310f2244226fcd0f035a38ea26dc0130842365c2fd81ad19e908b600c830f06d623d41a980110e1a483436f93f6816734140d68e208033004400c94fb2c5e540a00cc0191a161c4c059849d0b3902ce1878011090a030400c89fd11aa1c5468591c31306498a00cc30f01820044242867b06d633bc05980190f2e4ad411686750e0e3ec48e18b8a845b085c24e867b0d021c542f686750bde17cc2f88a4d1f6214748e188db11aa28bc1168a4880330c3c06080110d021c1c00c8b8b009e01bc6e995d080330c3c00c877306d602cc67780110e2a136c1b187bd0bde17c418780c1304a19ec3408217149a137c02780f903320c3c24283cb0b7608946cc44db8bde17c418780c1304a19ec34084db042e293426f804f03320f2226dc70d231100661b580b319de004433d92b5042e0c3c06086810e0e006403d8b8b0b7e17040278dd31461006633d92b5042e17bc2f8830f01826094242870d0d021c543838a4d09be013c7ed80f903320f24528877906c61b7c00c436b8bde0c3c0608011090a19ec183d3cb0caa025424b401180220c3c340836b060e547c8db959923650c1e187801106d623d434085fd0e1a1c4c90683070b2d0dae008870d0e261c543838c67231d0c1e2989236802317f4187870d0cf61c4c38a85ef0be617c438380110cc20c1c060987b0b0a53eca81914f14a2269ca6280f509b618c2183c6a900230c3c38687130bde17c400880c10b0a53eca8189a70ade11645b5822f81ea4fba008c30f0cf649fc00880b3149a085c3df92b480230c3c93f85ef0be260942fe870d0cf61c549ea86e90ee63c544d38011042e1eec3dc9293246a1c548a785ed0be608bc8e44011a9be30f402b8013084254142f185ed0bde29346a38e2d1bb6388c71f8d2b1ac612e413281bb060e00442a98b93172a0dac2fb88908dd30c3c33d92b51202085a2fec30f0d021dd4244876f0dd205ec2fe940d0b1917f638687130e2a1c1c8f185fd231d1ba6187876f0eea19ec38a86750dd20c3c3b7867b256a085c4c794fb0166030493f8a4c931f0c3c3b7867b256a085c244870d0e261c1c480987b0b0e484c6274901a4fe) (ReplayFast.packedGroup 6 0xcd4533440d8cc22caa1f7c1810683140453990ca827f0fbc3a187830e420c941bf840d10e24be43d3878d0f1e197432f917d147a248c09f884d10aa240c9e2834130fe078c12d81f9042614343fd927a90e30fbc3a18915121e21548609369037e4d7a206c37f0e42558c206865d294221c2376cc9903de2c4a28dc74f0e5a13e42fd439d9592464c1ce8acf0a36243c376451b957e1ef456883d715924304884919928f2617a1cecabd0f821ef4568874315922afc28d85bf0b822b1c561850123ca439456681810d4a0e746ad914126ae2aea28dcabf0f7a2b4428d83fd07ae42424f7c3490a52254a1e3d433078d26ee2d688f688b750d4ab4845a878f0f1c4f7428b851626ea50bc165020a23fc289954a94230f44b724a07961a0f4457d4a01a5fa34d220dcbb7038a106a4fec69b0c6127be5fd83d117fd23c6a61914e8e471c8c37247ab813a449218ac3150f5623c24f4c74b0f6127761e484ff0795274e1d183a90dd2396a00ecb3d15f62c9c00e8b4c939b1d3c397877b068a224218fc4cb23c609e418f4011802230724e4c01118811b1e00886c68a47004429149c18022305a4d9c011171126a600896f8858b004416249a78022274a26cc01109b117fe00885fe93230044962427b802209ea36cc0110db1263e0088c4a8c1f00443074983802232d2420c01110811d8e0088762857b004415e43e580220f924bbc011237d25560088ff892a7004486742c380220b0a174c01105d10aee00882ba928b004489049418022514a160c011058124fe0088e9e81430044050493d8022360221bc011086d0bc600882f09267004470c492f8022289a493c0111a81247e00889409223004498a42a780220a9a2fcc0110bf12406008893291eb00444a948d380222642462c01113dd227e008987291230044a2e48618022602a42ec011301d1f460088a5a8f9b00448d747b980222912051c01101451eb600896c08f430044b2b47698022468a295c0110a55027e008809e86af00441ab47198022270238ac0112af1133600884cc8e270044a02470d8022573a1a3c011068d1c1e00895868df700448ad46e980222b2a369c011299d016600880588d7b0044a28468780224fca341c01128b51a0600887688cf7004486b46758022424a31ec01122bd18c600891488bfb004434345fb80221c6228fc74f0a3d17de99e8c2687f70fec8d345f38822111a2f8c3e128e117bec178aec8bdb19e433f86e281af056c0ac802500fe035a2f1c6b72fc102ee05d8d008b3b234caec4575805200bc24c8a148aa700dc4234497892e36222a4c7ad0e622c8a2a1c6970dcd14761d18f0289ff1a6c142831722ee4d4a26fc13102fd136e008817925c2312a26ac01113824b12263c01101ee486a24ecf0f038606fc76e4497838a36ea22fc3d715d1051e0a38fe8884706e40df8f7288372edc0dc91011ee9100613691e087d30fa40e28c5087d331440dc81c31dc90eee8be91990e862bda1dcca2914760f221b5cc1f1d610d86008859126910b3638582cc860b4884182435fa89e31840ac94e302b50c7e37d91e2861f1ab41f4430798e61baa171d7ab1365090e0cf8cbc8473038449e422d8d7a090a10bc6a7098d08060238ff683e70cbc53a41f182de25120ccc72d2031051e01c89e8826f119c503412f88c204da05ac4671ead02ce2d484fe80af1a4c3e840459daa1f1a00cc1050376458a009c0ff090a28b2008c199025e1b840cc81f10e2a02cc0f9835f31160a642f685f3271a0064097876f0022014c17180550402004c01d804500a2015c61e87d3028e486410b95991bee100405a8a250bba341a10bc0130076015c61e87d3243208b20f9c0b3033207c400c812f0ede00440a380710da5051e02980510e2a17b41b083632a1e27244ee82391bfd00460cc81f10166004400c821702f6051c8e893f10b1207ca008c12f03321b840cc80b30032085c0bd8011279204cc26d80252a7d051e00c8147042d0b8e171826504b2367a171cddd04ae36c2116c0131bde33fc4cc8d72842f07c40cc80b306c2543c38a83630e0e2e2c79241f38e2a453c1af817b241107c605980190ee6380a0ccc0b3003204bc3b99516825f380c059ceef0032051c3868707016604bc0cc86df0dc21de20ccc1f1003204bc0f987bf0b4213840608797045a121438686810e261c543838217231e16ec2c582e309de0cac0cc808b079608941e442e38e2a1c1c389870d231e5744526806f144508b62b88011045a1efc10b422d8bda08b42f791d5168e2d0459c8b4b0bc21d0438e88cc845b248449387c90f9a1784b9c41f3825e07c4059871506c61e5c00c80c1090a19ec34186750bde0f3418382ca83e302cc9fb412f81661c34383812f0ef21efc059871503e20d841b1870d0e0e04bc3bc80190f2e085c1858011079a0f2418b831f063a146c35685bb0b12162c0f9893b2ac6250a0f8c6750cf604bc37341558206055a097c019016612243b78715045a0d8c0978155018207c424e83c50b72470c0cc41f1b022006438687070b76162c8cd81f0845b19ec33a84d4825f004405980190ede05542f785f10182609409780131c62366c6a58d831bbe0974430955c83e3004c7188e431a5a344423584a3113d05560598155003102ce00c80110e1a17b42f785f10e0e1dcc0be87750dd2)))) (q (q (ReplayFast.packedGroup 6 0x3a5407482711fca00e40408089010a28347ff81f9009609e481a8251036218647c1816106e608f4412882d0f8e201c23a846f2a5240bc81487891e8d18660d88251010202240428a0d04f209c47f28fff03f200e474a902705ba3bd40e78fb5248e18640b78167205e3d1c3c4810d205218cc3f18829047e1cd491846339d2a024407495912a5e40c230cc1b104a202040448085141a09e41388fe51ffe07e401c902705ba3bd481980e9206a186440b81f50bae1764817902d2ba222a425980d30d7e18cc8159231105e16fc6114619809620a43eb9419047e11d48158619046e40ba16ec0e91ffe012c81a808f05ba55d43f6882928ae08fc1b9861924623e0c11b902f02de5f2a53ac8f51e8d05ae7a38461090a11fc23c902f2052601c815816b082212fc2a68443110a1fd4094812b067619820e5cfb50396061a52dc5610ab61c1a52ac0e3150e20ea524c4871b85291613287ce948703a40718e9526f23bd251ec167033a4c0a50bca6f205527665538a228ef356e4814453fab7240aa0d3c0ed034e024425293d7016114f67da839ba06226ac47581c3152e070c4758211073614fc56f807b0e5e152c29e8f47170a3e0c1fb855b0ac2409c78c85fa8a7b5aa447693fb0eea14f48e38b3e8a7f0e6c10888eb2062070c81785db0ef23e0c4ec90330a9e2b7c03d8a170e5e3d1cb548ebb28be14fa4ecd031205e176c475879d83862a5a3bcd031205e176c1cd821111d6070c1fb8779204e152c56f872f1e321b4c8158467152e40c481785db11d6070c0e78ef501c607c228bc0f101c640b42998ef487370cec108839b0a2e3e0c08a879d2f0e24ae06090248f3b084428b8f83227e3d1c818902f0bb6144c3bc896f03051de603d8e128a2f409c108913f1e8e23ac81881c3020a145c47f95290a960dcc46b87d91ffe28340be902f1256176c919902b2052431ca58911c8a2f3d1c0b388eb2062070c3ff881314ee40b4819879d014e3bd474a809d279513f60608c1087370cec819821107ee3e0c89f8f4711d6070c46b87d9073623fc2a5854f0aaa40bc815817d0eea1db43b095ab16c61c4cac18c790a2e18548e38029005e13f4596439b84220fdc7c18f4702ce23ac81887ff10261e74053824f9dea513c74a42118422396c19d92a918020e6c63842119cb623ac0e192a904222a24988872f07465b44397901b1516465c7c183710e9630547ff877912aa093632584008423396c95483a3203605b447590310386074c0e88ef51f0640cc071879d0ba6204c40a87f5103e049c7a38a3d15e64beca13810f03a23e0c1c183711ffe4ff45f8824f049a3f941a681f713b20844858829923ad28f63f4903307fa0b4c4e58d1d01863a54816808d279523ae8188bef034206b48128fb51d2a55ec0878a3d11d6396a51ed031204a06847da8bef2af628f47c18fc71cb528f65f7903103423ed4812957b027a40cc2e98beb00f5070e0e18f83037e40ca518c25f04b23f9484a8ffe838706c481981c30372071477a8fb5204e0454969809d1e5e066a517d33d289e4962513c16102ce3e0c99e8f469447513c77a4a1faa424a943d0937880234f2cb1f86550d36004249cc66106a640923cec5d31075129e0d081810a1609dc13c901b02da09cc7f2803904da3ffc0258251010202fc07189390f3a02f4253479d834209dc13c901b02da09cc7f2826d1ffe07e414c8a1f04a2539c0fa8e95102a1e7440f833b0421287e13b89ab8ba640ca49ccef51f6a024c7a3833d1859129e74a84a7205214d481785db127226ac409902b0fd2104c5e58dbd0966592a4d5c467026e574c3158f830362152cb3a496192c23b824b8cec70bae3b02481c6990f9921ce4b883a31e0121c61b397b4909f2be45a78b3b164a0fb45a54835818247c23ddc4a50fc112c60498105102620543f487ff10161fd4aa188ff030a049ca01874909611ec689681fd22d257523a9c10b06e6050a100c08f008e03a401a82012ba51b0683686898bb241ea32fc6bd22c117de25e88728a1b1d3c6d98357245510363a7872d0a361af42fb83eba5a65bb219ac6bd02b50bce38887bb0f6100ce945884f0065060e206818319020cd45cd807b165619841798cc5065e0efcb5242f3866a2e6c0c18c81032a0cd45cd81831902316c3a18b2b0cc20fac60796a705e50fae1f58b2b0cc2078c5cd43eb8306320428683bf07d5143632f8cc703063204662850d17ba0cbc39783ef2e7e32fc5cd968512421f244c088f68cbf060c64083f587ea1b04c0b450d830632041de83ebacf22e6c19ac1e31655060e20683eb18b626bc6608183066a2e6a1f5c3eb186a331434c87c10c6e52bc9ab8cc317ba1034352850d0cbb03044e6450d965632fc03d8835173510363de8cc687d70cec2068cc707ae2cac3308b9b263e47b449483ea881b197419d850d081a2e6a286c6890cbe3314a0b890f0a1a1efc663465f8f760f5466383eb0ea6248232ec65f17360e4432e886510aa316c0a0975b197d1d4e86e865c8cbf0cec206465da63e2caa1f7c74f11210fae8cc9821198632948f28d91197d060e1f586890a1a243c3c885a1030647b44948f9f2d0a32948748cbe8307060c8624335866a243c88483ef198e14364d58c5a87df290c03d87532e22303cab396c907de30d219ac68914861e343c88ac50b42) (ReplayFast.packedGroup 6 0x11549d587e911de204c81992a903ea28f42eb902d205e05ac0bb85598182163222acf4702ce0604902943b0a1612c47c180e3036215640fa9033147a12fc2eb902d205640bc23c817708a915667a38181240a041c04981b122d912c67a38181240a038c05f81b11b8a04f40eb83cf0ab2204c3ff84b102e115667a3810702ce0604902809301c606c40fa85590c2b203c0c345599e8e059c0c0920503621fdc401943b2db224b40b8850b0ae60cec1bf854b205e406c29bc17d0fb2163215fc299057e546c74a44a786e205c2108d52f19e240ca0e5c17916c506be0c08661240a0d6c812417182c24eba076c661073902f62a785d51ce5002e44380ed1e8e072c05e902f02e2002c7da81b103a2074c7c190331dea153c2eb80e305be384481687ff2c5e204c92c81f481db02f4817800b1f6a094404281b1110e07440e98f8320660e6c77a854f0bae4fc429d80e30a1640a42368b70817b072c1be86330a4a002c7da81d31dea038c81980bd1f06072c1be82112b323d1c0d8807b11b6142c2ec902d2c5e3a5492c808f2a4e502c1bf85bd170902f60058fb5035e045439a400b830206bc0e58251010202240d880ed00163bd40b680e3017a13c426784b31d2a491cad49033006a29543f687eb0ba6175c3eb9031205e23d425340bd81c605b40c08251010a0204044902d0a6e156405c80bd004a12cc9d587ed0fd21f5c409803700761afc7a38fa52051156674a9247040102f6816816d012602f405c802908ae152c2ac8f830abe40cc8178dab2aee48942bf455981c6042ca7088052826409415f8fe4899f1954267889e8a6f11cc2358471206a40a481786492b721564296859881db06bc454902d0396021404080730362190ca278181248e05b44548e9501da00d481687e103ea253c25188171eba40a481a86511795129eb128f472052041cae34243809a09443e791c5206a119c231902f2052194c3ee41c98aaa40ca0d7c1b1011201cc040808504a2072c81586151f6a263474a92470392090c77a80e9006a013481984a7206a09cc3288fe5035e119c231902f0fba40a20d7c0e9006a05b4ae991c50bae1fe481781af14e9129e0e5804d06fa09440428089036211a43a9902f1cb623d40ea8618848703a401a816d048640b42788a090966572481a424388ca08020e4c98d1d2a03a401a8615248e072c0b68fb520560944042808100e602240d8903103923bd44ff902d09e212cc12193ab2c5a1fb48149419206a129c32894868393263474a86151f6a024492381cb02da40ac29b8f83039240ca29bc1cb06fa14da4c6c9ed131927fe35f92232bc927b60e5816d0c2a3ed4815804d04a20204039808903620044a2780b9173a40b477a8ef3004a01ec23295e50bbe1fb481787d727b6236c2968c18931b23ac81881cb02da18547da902b009a094404481b12daa195481690d108ca03c435f95d31026202cb18461587361854815808127de3a5481980e9006a3e0c0e582510362155444381d31dea12fcad487ed100627b4708902f2b323d1a443c1cb0c670df472d461583960df4942453783aa396a292c0c12551072e0d8901b03961494319902b205a03c413c830704e23f9401c8081011202145068fff00960944443903111d64344ae9816102de059c7c1902f1e8e04343c485372052471c30a90f8910f094404093ef1f6a221c0b0816f02ce3e0c817952f1e8d221e078803900961f1c3f4882f9842288a319d01b0a4a40b4078827903960c1c1388fe5007202040448085141a3ffc0258251036218cc8e287d31032207c35f93ef1f6a20bcadc853b0a1633a2417d0351fca40a4b1e829901791afe81888eb14ed190e2ec90328c6705840b781671f0640bc4c68f468a4b072c04486552036072c1b481b1096609c413c91c7060e020481a82510d6a485cb088a4326f23ed477a93ab0fda221c32143699c5e1ad44e44307a06a11cc2378469205a40a48158e2f08260c1a0e5d01b05ba072c81942dda4b2491cabd90248397406c74a80e904e23f9401c8081011202145068fff009609e481a825103621d4c81781cb08de11a4814902b0a4a104c16e96250b310b76044958d0735072e0d88251203609e481a8081011202145068fff009609c47f280391d2a03a43a9902f03960b741e791c50fa6574c3fc88112432174c81883691f6a0744acc86199f064a5c7a343699d2a406c048951b13fe0da47a38107087e494c0c242dd80ce05840b781671f0640bc7a383f703aa04343c490331f6a491ca6187351dea40a42a5902b246218cc25f8e150891072e74a80e904e23f9401c8081011202145068fff03f2012c13c903504a206c481382dd1dea186435f8f83039e40cc7da924701221d4c8178a7b105e059c7a387892052471c31987e30fbe20844059551067654bc87990310a1650bc0e54a7b88e611bc234902d205240ac26884130abe5682417c2dd1dea03a47ff804b0f8e574c41285d907b2090481688a924611d4e0b784750bae574a35fc1b1010202240428a0d04f209c47f28fff1d2a409c074903502c20dcc35f902f2aaa20140a4854f20651afe0b0813d204e3a540748279206a02040448085141a3ffc13882510d7e496453d850b1822030446a46bf9fca00e40258789205211bc8e287d3100a207c3a9963d1f6a55ec4ff4619a04e)) (q (ReplayFast.packedGroup 6 0x70c0fb88db11aa406c10884a71ffe1f742198cf7049508ae3f187f706fe10fa108c10b01222004406818683ef0054495902e8393069c00581c3206223ac54b85a3151d06be00580f101d2038c8168e95143e3bd20d3c00b0386069c4758a97034e26ac81841a7802a40bc0d381c3001614c42478182834f06049028f47020e50ec3f9880b034e0244049824e834f070c0c3418987060f4480d902714621dd481a416b858e48ea057d44b275500560059033002a152c2a78f832cea02bc90292591c26409437f8e5a815f002c81985d70f39005681985d70386002c54b81c32066175c0058ba30ae200547c1850d1e8e481492c944f2c5e3bd416f902c802b070c0058a2f267a3bd49029259022a58bc5b49025205a0e8c3249026801702bc77a816b205a22a4005902f002a40cc2eb856900f505ae005902f002a3e0c0d8816b1f6a02f4819416b801640bc23885df02d63a5407480151f0606c4819854f03e20b741b781af203505ae0578a2281eb153c0a4400b81ea506c0578ef5001614cc0bd817d2036396c7a380af1dea074c7da9205206622a40578ef501f200547c1800b036240ac2aa88ff170a201c400833b067a20b490c90251fca0afca568233045639fc7ff8cbb004e07dc1b88241080a48c41698607099a036207ac0151f0602bc77a800b036203d4816853302f605f47a3816b115223fc0e4902a82d73d1c80d80af1dea1ffc409816b01d208420b5c0151f0602bc77a84072b9a409c0e98fb481eb00547c18161015e3bd400581b101e205ac7a390330312074c8138407203605f430c88ff0ffe204c0fa925901ea276450b4189a06600547c1816b1e8e041407881b11f6a48149a891632aa624dcad7850b2056152c23d88d506fe406a0b5d03302d63ed4acc839a82d705ec00a8f8302c206c40b58e950c061f842a584a31a6240a20b5c0151f0602bc77a800b01ea43ac5378481205640a42aa9601025f13744964015815e3bd400581b1206605ac7a381730472145c299902d0bb254bc818801511d603d48758a6f08c21204244902b205212dc20884a11c2e139c40d91c7114605b443d901b06aa04ba00ac0af1dea40cc0e78fb503aa05ac7a3823902e6002c299902d0bb254bc8188517204e06c474a92470f7612940d3806702da199c00a901b0fc61f7c3f3878910f6202c45388bf2052062427385b7085a0e4c25d84b50df908e60b58f47015e3bd481981cf1f6a06c4817816f0bae08e4258902d08e20c7c74a92470f761f840f8903109461534814902b0a7656e218fd02f015e3bd481985d702d63d1c07a807b063e544a258c239015e3bd481985d702d63d1c0b981cf009e002c0d880f90116118423c902b0a9a07c4a859246847302bc11c8ef482d702bc77a816b047303c4074902d0423542c74a416b82d602bc77a81cf1f6a06740b3903303aa002c0d881f51cb6175c2ec8175205e14cc816416b82ce04840578ef52066073c7da8815102e1fd445b943b0a1605ac81798070bae2e6429f416b815e3bd481981d5001605dc299902d0bb213f403d40af82d63ed411c80af1f06074460840afa06608e40b58fb5015e0e6cacc8f470422038c00581b1255205f4258876d0eea1d8481a928320565894814846f252e097c12c8fe51ffe07f443e8591068d12c6230847b132e40aa11cc0af018202bc0b58fb5047244647c14239a06604f403d816b1f6a02bc1cd95991e8e084405f81b10bb2143c816962f1d2a02c425984bf0b7a17048158b3d25f64512058d5a904721fb414c87f7078a0cec09340afa06640bc0b782110bae20ec40b88b7015e11c425840af842240bc0b785d71076205c45b88152432204c3f4816b1f6a0e6c2d080e3036237246e2902d2c5e3a5404780b1015e346cad4869504fe1abc88a846d096318642bf421182d63ed40d882111f0607448139033096240bc2eb807b0a961924816962f05ba396a324c5d702de12f4238857f116622dc46086338e76173a258c16b1f6a08447c1903303a2409c02886610e5e23ac05f952f24b258bc812902d0bb212f403d85610ab65c7452f8a791b590846330872f11d605ac7da80e30422406c16e962f205a12c481795991e8e40941a29033154e176442e902b0aba01ea258c16b1f6a084480d82dd2c5e40b40b086610362177c238807b0a9615fc45987ff11fe3d1cb548ebb11a508460b0866111d605ac7da80e3008e06c40d782112b3240bc1b7902d204a0d6c7f28a53096220140a481ef0c33152c03d44b1a826551c23390292a8a40aa1b7c1610362177c238807b0a9648f40a4421182d63ed40d7837d02c2198419d81b11e8e496401b95292c5e2004402902d0fea1fbc96c850b05fa08441b742fd9336275c3bc902a842305ac7da92592c5e40b4330800b0362091c1698d1d206506be1be813d0cc223ac0058371250e3ffc0d79259048e0bf481296810b260b120d7d03311d6566481785d70a1a01ea0b5c0bf030207640b59513035e05ac0c080e328fe142c819810d02e606c4298853b205e40a40ab85d708da152c70e41af82d60434071804711d606bc49c951304224f6c29d8fe52036142c03d902f02da40a401c825d0a9611b43154455869a17ea0b5c1811e8e4814083816b129240ca0b5c4b11f063d1c083816703024814071800b036250ecb6c850b0676) (q (ReplayFast.packedGroup 6 0x2cd4579926523da24a44f48b450b921cc431b8b40806700f403d803315be0efc17181c8806700f40c48b350f8200cc8068b450b920a3c57983db0282215449186990c6e1eb42a441c9807a062459a87c1006640345a285c9237a2bca019c03d00f61f04564803322ba52cc95b840280671f04a5e8ab1061a09fc5798adf064a0dfc11d803316822cfc3a686470d3a4a4201ec03d0b721f0401e87330d321e6a01ec7c10e5207dc0e485a10f3e197401e41f78e520fbc19187c1162a14043a7818309d61c645798ab115be0dfc34c928f11b22cfa0e4c7c103921ca40c181f700fa2c141f78323162a1d3c03c8b4507c603043bb89cd0c722b7c1e28727041a2f941e9866f15924a342578b3e841b219c92191cd251a2cfa0fbc1c90f821ca4b8e893d23760eb417941c98f7a2d140e48ac90e9e1ca43e089510d3201f431b8c0701821ddc32c8279139a0c445b7972683931d3c39487c100fa18dc0608b410eee18e453e8af28387527457941af83663e420d3c65f0ac24ca203cc0790f7a2eaa03cc079034e070c5d181af0ed22e445d48a97230224843e48b7d25662e1a0d7c1a717522e040d78b6718062e944d78b748387069c5d4874f0a02070c6018719174a2dd44d78b808387069c5d48b670e42070c3b48b910d562dd430e8b868387069c0d7cb8117521c84b9e8b74834f1a6c3d1807d0c6e1f04b26842707862e9c5c08b670bce1cfc35298230306356c0c081a702462e8a0d3c4f50c8a0ecc5c897df16b9048e3a78c07018214042b387d9121901e603c89d50b72069c5c0807d077e1f040d78b5d12061adc091818316ce2d4c54b8ba50f962e1a0d7c07d077e2d9c31b8ba716a609fc186823b16e9048e9248c7b103901e60d78ba516a62a5c5d4807903064b0c48b8837112616cc349897f12f62e1c2dd80ad247e60f42d884290956083414d848b091a60dc239920b2cd2165c0ae812308721c3c37d8f64835f2d4c54b8ba900f2060c96189170b6606ba03ccb5317521a4c54b8b7d03922e940e1807883932a5c5be8b531752069c5c0930d122e490c0fb81c9174507de3a784f90b0636cc28d8719022e0fac9b08b6683932d4c54b8ba916fa4c3448790c10bea1cb40d38b8123022e4427d92c1092a14842cb8b8703920d8438c82311a422d9a0e4ca9716fa2ea4986890f21822dd43a69879174d070e54b81afa4920b84210820b18c62e1a0d3cb53034e2ea454b8b752c3a47b448d8b7d11ed069e4ea85b9030618dc5d386a5072201f41e287c10d322d4c3c28a97170e02b40d3848d17221ad452e8945035e2e94ba08d12835f4924170843306b65acc73e41a78d2a179c54b82810c9a19c43ed8b5d1072225435b96b10b620c2cad28ba4831301ec54b41858c160d3c307852b1a9905c60d095ae82d7043452d815682d33d7c09440b18d9e1b6204ec0c1222d02261aa94ac8033513c300401585f607f4971400b802a40b40b4800b038605c200ac01502d2070c0058a8e802b005481780891f6a0624acc8f47090a061474a80e9006a05a40058a270386006477a804f013a03e406a878b254a1e84819902b01623e0c082855529c22e14402833b0486022c0be92a913a60f12058c00b01123ed400a9421205d00660448fb5002a40bc00580191f06134c0b585248033061474a8015205e02247da81892b323d1c0b481c3003224ac242858d11aa288425992a91cb60e8c0584019830a3a540478015205e02247da81892b323d1c2d084e101d205a40e18dc91b8a142c29680192806400c3f290290fe61a5424f87e9018a272c2de912330050626044853c830b05a40448fb50386002cb17902d02e3190c54b416981123ed400a902f0016070c475959924b258bca279033205a3bd425e85d917d22e42044c015205e06040e48089248e48149ed88f5004a5582044c1a70a1605a40b58f830216012400a902f02fa02240d7800b144e070c3ba9035060e05c446a854b028a20141bc8fe504e243ac0e38ef482e3005418d902e82d70054817800b042105a600a902f001605a47c192a901824ca20b4d01b011206bc00a902f0016289c0248169090a1204244847b205a40a481a902b00763d743f6882e82d306bc80d80490112072400a902f0016289c0e188f51e8e00dc54b944f00223bd4816816902e24dcc87b8805070e13948e24169806e069c285800b144e0dfc1c196d905fa1fe2044c1a70a160054817800b1d2a05a40bd933d1f06022480d816b03ee16320b5c015205e11842428489205a369481a4089801600548178169267a3e0c74a823301121184242848908f640b481a95e304be09647f287b11ffd05a60b58e950122060400a902f0016289c0e18f47020e05a47c1822b04661184242847b205a40ac79c95e30fc61f7c40187e91016050cab9818503123bd2119c015205e069c28581f711a908ae0b48f831e8e041c0b590291d2a024401a81af034e002c51381c3203608acadf84250c2a012408387f710061f5c21f8381028508ae3f1822b100605c20b4cf4702d6069c2858015205e002c0bb8211203605a4292858c82d306bc0c08015205e1214244847b205a40d48158f3902d21f8a108c1770eda21820b5ce950392069c2858015205e070c005848104223e0c0bb858d01824aa40b585bb224e10da108c015205e12040e481a70a16) (ReplayFast.packedGroup 6 0x1f43e088c9167222b4376926f15ba1cfc8cc8b37113e006c492868d0e4a0e74921901126aa0eaa1d6cb3b0dda2c0c5788d7916690c3e18783d7119218dc5578b390bce1bb41408b1f0d2a2e3c59a430f87222c7c3d18add061e0e7435b87c113aa01f42d083c5115a4d3c59b86ed09161c94257883316510c3e59e830f0b822cd20f9d1ab03e50eae18b82852ee108f611e882d11f10cd619a9329267a50a2038c3ab00e10e9e327854286f70dec1f741e983d208821d1c4ef06110e6e8e58e0480e701cc2b74395915e20c21c9c32f0e5e0fba1c7c50105ba4c3a1b0c07d0f821972196cb1103de060a147c161243a0522110ca8b04422a743de8a9f051e60d41b0428f851e2a6c3de8a9f065a2a442e08078865b1ef454f91e5152a16fc03c428f84422a741b0890f21821ef454f9833233108863de8221153e0e3c5448079073a0a3c54885c106590a3e110839d071e2a243de8a9f051e0cb61968a8d061f0c9c187432d865a5934542432d8f7a2a7c110839d0d5a0e3c544830d2ac62a2a147c0790f7a2a7c2df8a9523ca1ef454f8a9b04420e741c78a8930624664491885510da2a2a110c28f04420e3c152428f84421ef41ff863704f508861478a8507260f0489386b712060c5c9a9832d134e513c1108c752e2e29b4bda4393851e2a141e0838f0d6e240c18b9353282a513c438428f851e0e3c54487bd153e0e5454c8725041e2a2c9e288490d3243049b186ab07250e563e086b712060de492490b118f50e4e3d68a90871f0e3c4648a84871f1ef454f8a8b08562a34140949d0c6e1a9454d43798f8220721b0ca8f0d221e442d4807884230ca41ca4021804208421a0c02106810a2e010828a869f00841dc434d804215d2009c02100250cae010851e831b00840c6431f804229aa18dc0210ad90c660108a608623008432b430b80425e7a184c02114a1037601080dc85cb008417243078042484a17fc02122350bf6010892e85ef008463742f3804227da171c02117790b7e0108a0883e700840f942dd804229ca16dc02114d10afe0108a66853700848c5427180420eba127c0210fa1090e0108a5883cb00844d641e18042295a0e0c021147505060108a36824b008451640bb804228aa052c0210149022e0108a2880eb00848c6407380422872038c021143501be0108a1480ab00848ab4031804200c2029c02101150146028908b0bbe4212028c5d72105013e33a85ba807f1cbc2dd867509f60d342a240239202453a010c03f00a600842da85ad14490086010803f140a07bc03b402180e601c402780511472164c19580bb004600840d8819b00de0154027805100ea13c4092896103c206ec28e4125807e079451a40bb8b8a172c51a40738f7a00fc0f78a7080e301c4127804f00a2318403c4071807e093c3de807100de01cc03a80bb03ca1eda05dc125079e02ec01f80530b5a093c39f86a5271245f449087c90f2623dc0f2898512d6300c4b24125817600fc02985ad049e1ef4038806f009e014403980751db61edc50289790b7e475449087c90f264c344b58985180623dc4b240bb849e0154027805101763b6c4ac89888177093c3de8053007e01544ac8a81131217144be89210f92100c12189bb134501de03d807880a7460c4ea8021007e01bc05c802300a601dc0cd85b9188a185a03bc05313aa16e4502807b23861f04037805500ea5a243de8dab07fa49442784053809e0144029819503b1014ea7c8053077e52d434c8e0d004642fc03b89a505125db4b5386cd0b260a9a03bc32f1c1a0efc01f8023217e31144d280bb138e16443ad834680a753e43e0803f053609c40388023026601bc34c804f00ea47647d8814100a607042c985910656125c27883a70dd6263c72d4053809e014c17f8071004600fc099896b12ca25d44b48125061a01da14dc27100e2008c01f813300de008417b912f0c2d09c60388023007e04cc037802100fa1f04a5e83a3225e39f2125d1070f49090e14283170d6e4a620f0c04f00a225745cf414180de01cc39c832100a6013c35b8308807f00fc125807d12bd00fe0f08243128e05041e7824b12be01c4037804f00a201cc03a8943053624d41e1893b06fe00fc138892121ba4b240c081d8807f050435c83f912b600fc1ce429b9286078412189470282499443391ed107e24a413886b907f2256c347839c84e305041e7805512c625648cc895a84870504125895f00e201bc02a807300ea0fcc1e083bf073a250c49a893b061a09fc11d824283c30504011802122620144498804f18c105060a080230042013c0289689063224c20a0c14103c224c20a0c07100de013c028807300ea050449d8943071e0dfc76b4141849605044af424f809e01440ec424b92a2092c0f4893084971ef44b1804f00a2092c0ec968912b606041e7873f0d4a45f449090dd0f9243140ca8946849701544ac424392b2256a120c6ab16f508e634897f10f2908ceb97907a8463105403d422b8d520e72108c72f146e17ea106d0230bae407a0fbc6910d561e0c2d485c12546245c487889311364304882927323524c743d28a3305b61bdcbbb41c990ce24949d9414183d2078c0e4403d87c63132019c7c1007a062459a8033160a0f540e48adf15e61d240a088530d6620cc0c141c980661f049ab8ab1007a062458283d500f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc2f485e70a960f4c223844b1bfa01a425f82791a3e3684136853282ab019c0d881f5102a1fd4409888302ee17a42f391632876040c6b88157039e152c6fc8d1f097e112a040c0011be205dc23f87350abe08dc08c81172821000623f80751b6e020419a800102aa05d417b433d83720882022c5e90bce119c0224155a67a34dc100805323ee03e46b881551a3d0cd601b80351a6e33f40b9818581fa014a000c0011bfa11d403a8db704c606c404080ef08fe019c2128de9082637e42eb81850a96053c02980fd01f233f468f8bad1172109a0c2c0672986577469b8d1f0402011cae9400180ea36dc19a80011b420b546f48185084a098412d8dcb1b1605d40fe860918da24cc4a041858bce00dc01c8957067a34dc6c58627005e06149d04425809a03bc03385e90bce1f1c44184470a9a37e219ec03908490b5620986230c0a0b52000c25500010cd60d880751b6e03bc033806908ce37a420986230c0a37e42eb82d51b4209e44138825103e204c0fa840b040219846e583351a6d0b56ae0862904064a842fe42798bd6179c16a408180ea36dc040833d1bfa09e417b42d5847e0b5416b8de103aa347a19ec25108ea00046d0826b05ef102c6e54001836203bc033800104e7347c0ea81a588123782000c04b0bd6179c16b823f104a20a43e387ed0002030a040c251010a020423f80751b6e17ac2f491f702a6056499e8d71004a040c08b854b1a6e069401b8dcb05ee28346fe8da108ea012c139882b1a3e024c3e142738bd61e2c4db8de8834b34dc01282510bce17940d28dfd04e629246c58da1067a503c16982d701aa347a0d2cd37004a152c6b8847f0bd2179c23a83f511ce23a444187f5103e111c0d283f91bd237d46c585390f71123e0ab84398e1a380203ac075086f1b84700442780ce15fa212d4071b1508562a580ff00ce05cc18580a500a6372c6fe825104de362c10a8df1082311d42ce83f4840306a40ce81b599fa58bc6b840758402372c03a8411036a34dc0d4819d19fa5fd46b841b5aa2614ec6fa81a11ae23f1c0da44119bda37c42ef803284ef0bc46d041b5880e37820aac1b5044101d61008dcb1bda05dc24081551bfa09dc8bf80751a3e03ec67e84110d0e055a208c5e90a96157c6fc8de921da1fc4af6415582ee03c403385eb0bd2099423984111b1609bc0298dd101f6347c67e8047006a510404783db02aa1f0a208c26500720f6c88c94c31ae234dc1fc87fb1295085601c85e70bca0f4c1ed8c47111508060ba827504020bdc14f90b71bfa12046f48df104ea0a7c2308ded0bd617a42f385e501e2177c2088d37267a530c2a583fb088e0cec1aa88851b16207c12f8214882337c46f685df01e209d414f846102ea17a42f3841119fa109468f84b9177510962f58095084a0564a90854b05de26dc6d044259be237b42ef80f10362073c6fc8d710a9a06740f844119be237b42ef81a9006508066f680670bd617a406f80f701f6347c67e8047011e00d42138df108e2104421287c71a6e1f0c0d4810313b60802213c175084e34dc29a816a884f023c03381a9134237e2212c06901f633f407b8d1f011e037c6f685df082234dc2fb8df88823177c2f485e7267a530c0d8854b07f61cbc1a486d31bd2111c3f8957287f706c487986610a1638721fcc5eb0bca0cf410a43f58bce179413284750c7d0fce2f485e50a2a10ba1f8c0f11e6d0f8e242858c87b7157c6f4804d00ce0f4c23495d684d303c40778ded1b6e09a417943d38bd2179c2a5855f1bd211a4223406782c235540b38d37021a05b46e5816f1be2019c0ae85e90bce1794a61816b0e6a152c28585351bd255ac6f240af897e02ba1e8d44f19f90efe2f385e50c7d0ebe3b98e00866b17ac2f2833b06aa08546c541c39cfa00ca09fc07903c600ce0c483af00662c141ea87bd168a04fc558824116f62c843528b4123ca2cd41f89684827f06243de8b4500662c141ea83af03860e7414289771642608449087c913261e9c5ac403383860e741fa81c3073a00cc24a89110d2e2cfc0c483af168a0f8c79f87a71682243c8f290c12d0a2cd2019c3af03860e7458a86b7031206c4590848d006602fc09f8b4507c6608435585cb124a248444d87c90f4e131459f84e10d2e131c1d3413f83860fd41ce403383860e741fa8b15031206c401983af168a0f8cc1085cb12421f24bb48183027e2ac497c90e311ee1c6c56f85a1065e234c19a8b9f18c2475c7c3413f83860e7435b8189075e1a6c14d813e838706243de8b45075e070c09fcadf027e2bca0e1c1c3077e2cfa0e1c3af03121ef45a281c3160a0cbc39783ef166a5a14492883718060b84558820b0cd90efe1d781890f7a2d140e18b05065e1cbc1f78b352d0a630449041c383860e44169818903620fea0e1c283168a1ab40e1418980f20624280874f0f7a2d141df8db302a2053c57983d105c2193c0cc834716c50f46396874f075e2cfc6df89af09aa2c121e0c72d0e9e478c265928d09b636fa1dfc079031214040198a41032a2c14b0781890e9e01e40c480330a0229040ca8b050302060c1d78b15071e310c56f43b980f207bc11043b3832a022a188c31104410ebe0198b42875b4e7c10a430f80361ef459e401b9606006c5578281075a18dc59c86a5293a2bc200dcb03075a0c3c35a83d70c6e) (ReplayFast.packedGroup 6 0x4b62ef807901e211c40008d550092019c6fc854f017a15fc6b8807706de22cc45c87ff2b0a000c8e283831b9601d66d996a8802b005403a8df10bca17a4236842f0a2237d428581028257557c26e81a4820701f42dd40c3800201a46aa407580ea0ebc6e5407580ea37b420584371b6d01d601d80011aaa012403385e70bca01d46e580f11c021dbc6fe82652bed01d606180f102fa17a42f2801508d610b42518cfd007600046aa804900ce179c31c95f704a20964131825f1b4236dc6c580fb14de1ec2034c1bf1bf1018e3b78e00802b00ec0008d5510fe21dc440882d0fd21ff400a846100d211b4235846f08c637c46f68dfd1bd2018c6db80751a6e02bc07c80fd1a3e33f40dd89cb2b520b4c16b84b314fe368203ac7ff0002355402485eb0bd2041403a87c3036206ec046878b1a3d02be0008d550bd6179c0bd82e31b86372cc378da080eb00046aa82012a52049c1bf87751b95018e00a846f1bfa11ac36f8dec802b21dc3ff887f1046220401d80011aaa02bc6f8801500c634dc0bd807501be03bc078826902d236dc6f68da11ae2004c2538dca80eb00ec44080af1be200046aa804900ce01ac03a81031b6d01d60008d550092019c440803b00d609440578df100c634dc0bd887905e637b403a8d1f1ba212246fe89c504be36846c582ef27f901d60578df100c634dc0bd887b0fc621dc441803b024a37a403a80fb19fa26640478d712b6a56640d68df4824b17a42f381bc80c700ec4408015015e37c443b87ff110600046aa804900ce17ac2f485e7020a1f0c031806b0256040c68f8db7011e33f407d812d1b96004c0928ded08f637a40dec4b9088904b60008d5504ba095c0968d8b1b423df46f0406391021ff443f88230002355403180ef01d203c46db8cfd1bda080400981271b960cec1fc82b51b1504ae0008d55002a23fc2a595290ffa0124033806b020636dc0958de111c635c421f943b06760e0428585371b9504ae07b80011aaa54a40828baf06e6372c6d082ef14164ff46fe825f1b15040e13082631b96030e3ba8dfc802b00046aa804900ce06cc0dd81bd1ae2347c6f088e31b6e03bc035825504c6096c6d08dfd002a362a057c8810ffa00046aa8067015e34dc082812b0a2a49eca1e833b040233f43308ded289e177c68f81bb00f102be2f380011aaa21dc44181a51bd200ec44080af1ae21ffc3f4887f118e208c0248067020601fc0bc8dcb07ea37f40b4806b04ba095c1308d8b1b4236dc0fe862917b223ec16982ef1bc2347c0de8baf001a030a0d2c55125dd05a62f585e500c603bc0748db719fa58444ce82990426362a0aac54f1bf1040e43b80af0206142c43c88b5000235540338df9037e175c2bc854b00ed040e9f88d70815f1ffc0008d551a4637e203ac88110fe00046aa804900ce179c2f2847b14de094403580e701e6347c6db917f188e37f2023cda11b964b746c540019bf2000402385d71be238040bb870d02ad00060578d37008e01d40008de50bce152c0a88df90bb2175c6f68df11c021cd46f4804d08c617cc44186e10ede36dc6fe8263105502be6fc80470bae174c6f8952f1be9011e03a80471ae207446f08df9020634dca6180af0a9606946f4410380ea00046f281031be211b4033851507e621e445a86190af1011e0008de5020637c423680471a6e14541f994252875011e0008de5020637c4236807500ce179ca61854b008e347c0ea8de1015e37a40aa85f2815f530c05780ef01e236dc6f68479042902bea61854b000237940818df108da01d41fd872f0da60d242038dca808f530c2a58df9000237940818df108da01d40d8803b00ce17ac2f485e5008e038c1fd833b0e5e02bc6f485650ac61b4c30783491b16372c12e83ac820737e40bb82492b3e35c4a618d37033a055c081802d00ea06c40008de500ce05a46f4988108f612cc52a8d1f03aa034c6f08d6d08b60f1a0b4c0670bd2179c2f2846302d2142c1f18ded07e212dca968812849301d40d880011bca179c2a5855f1bf237a423185f310ea1fb446181a51ae2092468f85cd1bd212cc25b87011bd909260718bce834b00046f284630bce17cc43a88c300ea06c40e781d11a3e378425f863280eb4cf469b80751be250846b88df9033a0cf203ac075267a34dc0008de500ce11b428a83f310f2220445a87fd0af250ec2a591971ae101d603a8df1022b175c6fc407588724582000c00100ea36dc2058dcb1c02247c969400180ea36dc00081d1034900066fc8d71000237b408a8df10baa11c40d880751b6e03cc033824903aa347c51e84bd012634dc06294c30fda152c45b857e849306946db4155910622cc2bf4115822a35c40aa826c822b06c40008ded00ea36dc2f4811530da44640e78df90e6a37842a58d1f1bd20b64af687f10491055603a8db702aa024c1394155820e067401b81b100ea36dc0008ded01e6019c2f585e91bf217641f891631026142c3e1804d010356e46f44001800237c40409421267a35c46fc8d37037208041104081800237c40bb8155091e020403a8db701de00046f885e70ac237e42e98e011bea1dcc3b787dd0eca37f464b863512ae0f6a0aac0011be20554136cfc51a6d05560d880811bd201d46db80ef000237c40bb8067040207d44098883104a05542858df904da055c01692ce84db)) (q (ReplayFast.packedGroup 6 0x5b40b3903f02d63d6a040c1b1003241ec0fa88131182173202ccf5b1f86041c3728187011a02449e58eaa8033016400c80af00f5006602c801920f602042ec85c320da1c8c1104081a0f601e40dc91971f850166259907b00b2020483985d700f25cbc0e281b920aa3f0c90f83f725510206259907b0abe419c25b84bf012641b202cd07b00b202042e9810320ed020602c814f036200647ad8167006e41ec0c180b50abe02048338f05096e073c83686e500c2030e07c853303ea094416f88190f9e41f205ac74f09665cac05a8a470c4a431c98040b5a0f6419c2b384b70a064b3c83640598a160164057c4b320f617642eb906d20e60204049c7011e0901660d8854b003241ec0499073015e41b425e80591e0a073c37240af80321c8c0194093836200647ad80811e0a073c7e186e500c243fa00cc01900b5018607480e300c23aaa02cc0f108e207c200cd4c32a26006402c90668033024c019933d20f612fc78281cf0031024e086907b0ba6175c83b93db20e5023eb018128810341ec25984bf3102419a02ad03f04ba0152034c037207e102c812816f242240fc12b825d20163fc40fe91650a4d015602a8ff080cf3904a8986e480cb1f7429691270b75018e008860080c3513c782405f8bb258bc836405d8a9641cc02e857f255a03f48c8405d88c211c4008906c80af40fc0b680370fa61fd43e387ff02ee3e4c08281271f2640fc0b692a9132a0dfc82a814311c65c6202ad03f04ae0984132900b204a0bc483e404783424fc47e1404588fe5204afe8432802f07e401c82550096039400b8845108e20844148d590c7608fa00bc25f01ca0b5c189401595ee2bec55286a500ad000606185e90bd600046aa80451a6e041402a8049008e37c40be837710021f1400b85e7002a12cc05a8de909a237e468f805f012606d200ac5e90bd600046aa80451a6e041402a80490f8a00546f2801708fe38bc67e808f2c42347a023c01700ba011c3808d1e80bb01846f480011aaa011469b85e90bce12cc6fc8555089622344048e10808f00046aa8055008a34dc082804719fa01846f48df901c212fc02e4061808e33f40008d55008a34dc0828055002a379402485eb0bd2104c6fc805f2b42152c0308d1f011e073490a4061802a37940238cfd002e37e402f80f92c910176024805c80bf00046aa80451a6e041402a8017009212cc2688d1f01c2017604781cd0259011e00a8de506d2005a022c0151bca005c23f85eb0bca01140bd853500ba011c67e80fd00d24b3c21d80531b1600b4ab89691053218b410993e7015d011e02380151bca011429a805f1bfa11a46f4957f1189017e0318044808f0174022805500023554024806700be20940238db701d61f54463806100c637f2030c05d077d011e022817b002a379400b847f000235542f3801301fe0bcc878826f008d017e02e805500023554024806701d21f1a02ec0151bca011429a817b002e09441798db704c2098c12d8dcb1bfa362c305886e808b005c00a8de5000235540338df102fa017467e80451bea55146f4846702d2220c45981150afd017602e817d002e00546f280011aaa56e4b178de91ae2119c0978168808b01740228d8b00be01740228d8b00c200546f280011aaa17ac2f38dcb00ca37f4a04860b005e105c209925b0c1237a42fd846702d231b44458da1105a61ba032c17d00ce176c2084061802a379402f8dcb04ca098412b8dfd04ee36da02fc3552275011600a8de5002e11fc022825b04ba36dc6e580ff0615011602285d11bf101160be8067008a37f423a84111b96576402a80151bca005c23f80011aaa012403391c51a7e037c1858db6808b017c6e5817d00aa005c00a8de5000235540248067018603a40d68045051e37a41b882d51b41017e02e817d00aa00546f2801708fe00046aa804900ce0b8c06f8045010101760be80151bca019c285853b1bea017467e80c30bb603a40d681f5102e22dc2bb405d802a379429d8df50a1605f400b80011aaa58bc6b885db02e201945e04055802e00546f280011aaa00dc01c803500be018402e8d371b1633f406180691be20154285853b1bea176c0aa8b7080ab00546f28017006e34dc01c8d8b006a33f403480fd0bce255c23f822708760154395406981fa11fc0bd8535044e014a00bc0151bca179c0348df1002e00dc4ab8d370a6a1d3446240179bda03c400a8de50002355403385e9024a33f40618df90bb2005c69b81050352458c0fa850b1026220c7418080802f039c00b4125802e08bc00b80011aaa347c0dd80e71a6e06946fa81ab024906960348df11bda00546f280011aaa14b4adc8de9034a15546fc4125800235540828d1f037637b407880151bca019c2ee8a772a92204c28588830ffe53842a58125037a37a2092c465024906f6aff92e881cf01a46f8801527f6379200bcded000235546b8810b0366005c68f809301cd005e6b88017011a0244a268cfc802f00046aa81b3021601242f585e9002e20441e8819f030d06962f485e703cd05f600081551aa9039e07380151bca00046aa804900ce17ac2f487c5025a200425984b9028a37a42a592e8825b17ac2f4862080d337b423880011aaa177c0348d371bf2153c0df80011aaa23fc4048067117a15fa034c0011aaa01a40968dec82d317a42f38551088d) (q (ReplayFast.packedGroup 6 0x14d40084013920e0444089802500b61984762812101aa0b4c4a9800902160e7c61786610dea0db44f88b65100e20b44e7840503f60d0c3e08b768023067c75c400d833e3a02004c19f1cd5001e2a78fd68007002483980030bae41ea001c009000e0aa40198011001241cc0038f9300063d6c0828d3d000e0034b8c4011801241cc00184710e4641b2006c003002500260038f93003200240038f9300063d6c006848108f6419c00888ff0aaa41ea008d05f20da001c7c988051112580483d400d80223f0c004906d01e2001c7c980031eb604140af800d092241ec02f807700f2152c33081450e5e161c3a78805060e22949548c110eea074c83e8f0508e612f4274401180063d6c0ce800d801241b43448032801300347e1848500223aac0488063000e3e4c0018f5b020a057c0d980090a16023a004c103090a00340318008801b000c391800d0a96001c7c980031eb604140af802d028a1ffc40990030a1601f4b178eab20f6029cba1402d800e3e4c00cc1bf20f5003600187230012019482f80332c5e3aac83d80071f26000c7ad810502be003400c81bf20ce16f4016850b02521fcc3f495a911523c12016d62520be58bc75580e9090a0f8c46a903f005a41f420586df001500b681f80031eb6001c7c9804908de099402b401981d2001c7c981bf090a000c7ad810502be00dc024958520062e143ff850b11aa40fc95483870dbe1f1c237907c801b03a40038f93037e12140018f5b020a057c01b85552b0a400c402850b11aa40fc9548a450dbe41f2004d07b20ee174c0194003a0f6000c2ec85d30bae41b483b9073090a23d2001c0071f2641ec0df800300f20024298803300f619840f590bb01365fb415f867701f64c1a004c0071f2641ec0df8079000601ec3a788c48007001c15490731f2641ec0df8161009201e4019807b0ad21c14004800320da11e4aa2801100c6417c755803b08da03a42bf88b311721ffc8e2800d0291000e0038f9320f606fc03c9073055201ec0b080491ce60dbc07884711f8615fc45988b90ffe0ddc00191c5001b0e0c03a903e801341cc01980071f2606fc0b0804920ee07ac0d08fc3012e00249e5847720da03c4238857f116622e43f487ff06ee000c00691c52aee094402a8f0502f243aa004d07720e6417c97285110305001e0038009003201ecb3a40198012001c00c86e5007208cc03b40198066002683d85d320ee175c83985d920da121400381770b1a14c47ad81670a5a30643968061001244640ab89411f8600b434387612876562c83e903f0ff229148334009800e41ec28580090bb2175c836907302ee0f8a004c00920e6018400c805902ee001ca61911902ae620411b8f5b1f8600b4012811702321a1c3a6811d26a234d4a2a802106ce259a00cc061001241cc02c80470a160064833804d20da119404681f510322294274404d80c2002483980590a1602340264059800e41ec0d881b909a63f0a026c00920e6011c00381f51026202ca61911900b1011e003911900cd00260b785710a16001c00c907b29865cac004906708ce15345cc88b31172220c4528443081e4b3c0234009a5d2447486393e329620472003c007009a419c2b2856300120174285972b21e6043439787070ef50176003907302de152c83d85d70012417c236857f1172229400c805d008f011c836405d80ba0134833847901fa133a02ed07b000e41cc2eb816f0a96002482f846d0afe22cc3f4804d20ce006475580e9177e41b402e84d101f22c8495f860080bb006478282332b5100260269067082611dc2b2800720e605bc83d85d70a9600645e584330e6e142c35e805d20da03c42388c250afe22cc45a88b701021fd440b944f08e203c4285816f20f6175c75584a520ee14ec7ad8491287a0fc400481b125a601a202ec04d20ce11dc209843317961cdc893800720e605bc83d85d711523c140408813116620ec391805d185607aa040d07b000e41cc2eb823300f23c14071804d20ce15942a580190fd223049d580c90b9e3f0c16987a303a20634665404d800e41cc0b7907b0bae152c00c843d08ce15fc459888313a2110c82f840f009a41b423f86f3086501362a58019000e41cc233816f20f6175c2bf88b9114a011e07884e88073073c99e8013a89e1242003c5830abe419c2ad85610a9641ec01c808d008e17642e9906d20ee0204030800708c6019482f400782ee001c83e8775014a4aa2003c1b1090a01340bb8019012640fc0b580131eb6002c131882b000e1fa460880c503aa3c12049c265009a0064035840b111a409422480ff21e2186c8054081a0f6023402385d320ee069c39485ba808f0184040906d02ee006483d804700ce157c83385610ab600e404981b11f8629540618f04808f024c040906d003241ec0e78f0501c6011c83b95992c5e218c7ad4093a0f601e40dc94211f8502062c285610ab600e42af906702ee152c00c907b01e20204128809300f25cbc0e281b91ba241547e1800b0d060fdc64b40938032152c2af90670ac2156c01c80f10102094418f84e1036259dc0498c5700ce19843de81d10e3232e482a83e718fd00e601b80391eb63fc430790f281031194026806b111a0202049c01920f60fc44098883010357bcad8905f081e5ada023c177008e152c0468080808f011c391408d82ee) (ReplayFast.packedGroup 6 0x27543cb804d010200fc2e3872f221a04bc3bd80e909b2164468b412f93aa0134040803f00f6171c397910d025a345c2c88bdb0bf504b60bb89408253021471c403d87be2db41ea803c809b031419d866102520e7495d84950d321ef4428812d073a1ab435a803313aa01f43e0804d0c6e16841e282bb061e21acb3f85730b7e1d04270824a825b0cec599804d0c6e2d343938b0d0f0e0c9cab38857061d04a619d84952f5e0e641524127961e3242092c0912dde024a08ed49d01b504563e0807d0d321ca43a780c1180e2f7c3bb411387ce587486f88d0820f00ac012871300dd027e0ec90fd013d02b6a11844f015900fe01f87970cb900fe060874f0b7600fc37980ad08622f2a056c501219a064c0104035806a02b442341038d422e0a07ed0370812405a07acc6101e9019e35b86e72c6a30c403340f583b20882078c72f08a903ae29885f9148103a639783450bf5005e16b801680471d643b9802281cf0d3493580e5893600c2071c52311e103862df931281bf2f9c2cf40db95ea07bc63240d58d8a1b442fe4047a54a03e43e6804681a31efc60a40c98636031605e80c383c60ee205ec1e9006502d65268384816709d468140af9b5601ea053c17b01b902961e580028127281c1ee845e81230e742f883d915f5023e27a890b088215cc44c408d922a248c97a405785da5b4c17393fd00ad0206330804a80eb034c068829680d71cbc3be874d23c101a6500843a80cf19cc2bd40659e8a3cf416b8ece80c71d3489640618b76037202fcf211d9206fc5d0405da27e4b2c08883b480b707741f4807880af1a6c1674055841e5a72025c04b00aa275457240558f7a2b9c019802d00aa012c8748add15ae16a402b404b805a1ef457385a100962b94019805500b2015c56e40598e5a1ad424a874f219a146c2c1814d1b6636fc38986970c9e17f405182fd07d5015e27d87bd15ce00b42df805715c61d34261895908a219d411a820506460c6411087bd15ce2b4cc19982f244e473a02bc7bd15ce16fc3a0802d0d4a4754560892115aa1f243b488f7154500b60168ae513aa012e2dc804a805b015c56e8ad90f7a2b9c3c28ad7091a1a44016803315c2179438e897303ee245c48780b32246226c8608ad5073a4c74188402d8d221ef457386ab005a1d3c92480330b0610842e085a928465fa421e888f112e130202bcad90f7a2b9c0199181124a248444987c915ae1a442d489732fd22de457040558d6a00cc56d871f0b4a00b456e85730e8216fc466849521f6138456b92ed15c21a5c2fe82e1074e07fc1539642805b012c56d802d24962b62016c03315ca2b5c016842108524924570404b8e521f04025874f00fa03043bb8639251a2b8456d8033009a2b64a458ad6809b1f043a7807d01824a3439486990d6a5d0424a90cd092617f44d4871305160f12025c63715c627542d08adb00662b742b987450f7a2b9c35285bf0f4a092c49184e1115622bc4188ad90d6a0de456b90b915c1011e06d86b50cf500ee01d80e52be900ee77880eb1c9100e63858d3a806f1c2c6b5402d8b5e08e2014c69f228d006636b884080270b1c5d84011858e323a006c2871525002616291c0800f16242c58052800b513c4838009000a06c43308e7106b60d4c7d48fb702da001c7f38f7703de01ec2058fb301ee152c12e833b001a0524403885f071100361b88fad2da60ef43de92bc800f002448380050cc239c41a98fb7080e3f22002c0050012241c738800706a63edc2058fb301ee0bbc06a80271e85001600489071ce2001c1a98fb706b63ea419d8e7901d24cf47bb8161009200d47d6837103f200147ea817b12aa003425980111fa613447eb92011fa21554aab81491fb2201c052801880230044230846508d63f447e784132b15004612e80e9006a01ac4f588a703de02b4273400d83f23ddc1b8825d01d2058402487011fa60034232846b1fa23f3c2ae92e8800b3ddc7d6837104ba39e40748161009200140088fd324720b4c42d89ce802307e412e8471001b08f44da82d322663eca002ce7901d23ddc0b08049006a12cc0028fd109a23f4c7eb9201002203d2003c0091cf203a47388907267a3ddc01a800d00520094965813302723edc043817b0a163f54009802d1f5a0dc4003933d1eee058402496211fa6177c48981370a96115c7e8402d920e0024006802525963edc0138f4308161c0a003c4b3000e00147e984d11fa1004e12b825d04c23eb47d4899f1f6500360048e7901d2241c99e8f77006a0034965813302723edc03f817b0a1603547ea801304ae09847d682ef1f65004e0038fd30f163f5c7e885d7026d001e0b0804908e2177c003862a801b5af4483400980262f24483800d1fce3b0c900800913ea00b42eb8076805b3f9c454856880130024761920101790066aac8702801b39c4006890716b6006420386f4803309ac50740139d8a39c448381910eb22402008c471100a03c48e2400d801a241c008800928fe544a008c13d03b5003648380111ce20d4c37a835b001a097419d933d073e00241b6810b2b590046483866100b60e7c004801102f605e45e486f506da05345b9854f1d850046483805b0012042c617804b073e1984762813b0266044c088801301be03e407b89f50e0609544a986f502c60db40a1896d100a1ffcaf496411792)))) (q (q (ReplayFast.packedGroup 6 0x1efc3b9803d25a21b5c03081750bfa1eb42c9859501ba4fac3c0403d8d6e5124180826b1bd600f2030c7d911ae4b4418581751372340404980610311015e008802700e21adc3ec88d7008e1efc3ad877307fe5b3c03486d705d20c5ca4980572a76130c885942301ba164c04f40698f7e0ffc02e80710d6e011c3b88c75007a1c5c18281d30b3d00f600587bf0eb61d9c3b98891009e0372008c05d00e21adc3ec80470f7e1d6c3b8833912a619d403485070192492401885fd14ca1b5c00883ff2d9e033c8fc830312b25312008d1fb019e025401e801080e301743ec80470f7e1d6c3b387730ee20ff41e3904b20a641342388071203a03cc13180790672254c448850709b23e240248165013258d41d38435192a051c82340998d6a1ac44d891f9200e412430d89570c8101e6829904b0fb2235c017802700f2026435a86b101b24c9422c8efb200e040c82484b9181102661d3912f086a53040084079804e414c80e8263209603cc82684710fb2235c14c869b2c6a25dc16482190d6203640e5912d053e298c78f8f4d0206154a038c7bf07fa1dcc1e3904d008e412c02e87d911ae4b4436686d706165aac0ba85fd1e9a25dc7c4849b03ca04142ef80d9171a615ca378079208e1984919405d91ae011c3b88c3304ea01c402e8287187101c6023877118664b440ba815d0d0a19fc3df875b0ece1dcc389850912a601c41fe83c71b9e26e4825904d1f760a6415e85df29ce3a72038c6850cf20ba417589b903ae01e401e8061a096177c826405d84ea235c19c89530a0e0a2c01882910641011e3df875b0ece1dcc36586d5022a17f402e804700e201840c780dd303a2172030c0710d961b540308115008e06c43b3875b00ba13642fe86e10f7e1dcc3b880e509f61424283809904060a34219958107fa0f1c8239053209a3e248038fbb2092186c085812a81330a2c0188c9505220264170843307fa0f1c00840e5822a167a038c6cb0daa045402385fd032a01be14a829300dd011e3b9805d0f7e03743b3875b09b21b5436581150bfa01843708047007a0ffc826901d1f1203bc03889530b22039482885d700f101c61ff803d040e0ce409181110236195450f8a3f1f7612cc5d98efa808f002c3b9805d0f7e03742d087670eb6136436a86cb022a17f4370837d0c621f3414a8293008e3254201858105c25e6c08180310a0e254c19183b113722d5c5af8b5113c22d8202ec8d70daa1b2c08a85fd0f7e1d6c3b387730a960fbca11820700e2017438a878b182600f419c83ff1df64134088811b022e317451f8fbb038e3e22038d0cb22ea36540f0405d840e048c03883370762017496980fc82470ce41ff81110236045c07ec9b901f90456030849511ae13c2030c75b0f7e1dcc23c94230ee61d9c3ad808708fe002c4c88d2f00c103f6680822081cb03940e281b91f75039682881b71f8102de00580b7057202641db40c9883a142407240b180160f32056c873074902961de80c8813b31841f487af1305023e00580a480fb0cbc2d0807d2e7e031203ec32f0cea1d3439e851b2d4e01f420182da80fb01ec960800b03de0e74427807d11ee245c48791e92182184c00e407d80fa2abc55c8ab50ea22aaa026c5c1009901f63768bcd17722f445e183ed17a500b603f8083079e0f1c35b82e52f21006e07e84071789002e062872900fa002c1f78361018204549c9400b80fa18dcc11809d005a0f5c1c8808f018a002c05681230162006c656866123320f0c4908bd721ba499462a40b1801600b4047809d304618dc03e80ad02460f5c06285bf0e821ea449090dd024e13d41b281ef01020f0c058926515d9049e016808f0b7e02741eb87410f52248486e800b304618dc03e80ad0246031458e866107862f549328c5282470f5c1c885c10d5607240f7889b003613044fc8c36815b18dcc11809d005a0f5c047800b065a1bb42df87410ae607bc09387a916320e54491409d8d32023c01680c5001602b404e8195072e0e74215804b2c9a608c3e0807d0c6e048c058987d15d62bbc57689f915e102c65578aa9155a27e4555409d815a0274047802d0016608c1b08b0115fe2bf44fc801a813b02b4047802d018a002c57f8afd304601f458089f90036140404e40ad83de023a016c02d011f0314019807b06c21982016d82303de1ef4062800b164e2ccc58d802d15f601f431b8b4d0e8e023c187850106c202763a780c1022a15aa047c0e1011d00b60f787bd15f607bc3de802d2c9a2ae2016c1ef018a1a641cb839d085609fc18681ef0f7a002c016823b0c6e2d32026c5bd17c500fe2c782dc8017002c06240178bae3a8a007c74f0159002e03e804d13aa02042dc8495007e1e643cb83c3025e1c3c872818f00161d7446d809d06b21ad494d86e301625dd4190400b825e1c3c872818f009a275404083c32d021d3401f807b0f2e171c0d8910d0b7202bc094807f01f203fcacf81351c720ff492895b9227a003c1e1875f06a23c7c0058971002e175c96f883d05ea2ab200bcff520263c44855829d002d04a64ea8797009a020401f910d0b8e04bc3a6870f21ca02bc03d879902521b7c52e83090efd04a60d884950252074c1fe904124a21eb4c42844d05f20c24007c00b0f6a175c8218fa1001e404a094c133078e034c09486c2826742342eb9090825f) (q (ReplayFast.packedGroup 6 0x492487a872b000e160c27792e8800303bc0008033003e01c455286f904821a4c5769365061e233c2df80231936012a011c72f005e008c2b88323232a4f42038c0331ad216842d48aa90226171415f822080db01643df805b073a024c019801f00be02643a183292ede21a49e888cb11622154039864b098608d43d9987f06fa012c03680ad022617042df806126ca0c3a036c64b0e5e1df42b88959087a01643df805f0e8600cc03685e3106a138418785bf22de155c2f0807109e6168416e91b280e7026402c87bf00be016c1ce801f00d21a94a4e979704fa02b403c803d00b21efc02d839d0132007c02f80690d4a5e5c056869b01261adc0398235225a242405d83aa80e701643df805b073a026402f801f0d4a5e5c0568317293a19bc3a1832901264f444708869113a1adc01997c92cce5ed41ff80bf01a6033c0ea80610b82132410b843d00e60c3a03cc3170d360b2489682b680db1a6c9a986b701b9016e00f828300b6007c036928923da246c49491a116360414959406d803e2bec036869115d5016604787bd00b20e74001c01f00f2000c01e8c03011a2d24b2e8afa811b0a0c03686ad0d16047203cc28300b7017c04c86ad2939016635b808f0d36210c3d080a3124e4d4c01e893f043e032200fc033003e1ef4586401f80b2007c57f405980f22bf4348808d0b521aac2e087a5124a248444987c92fd225cc2109249160d007e02d8a4f003e0c3c1bd8058803f041c48790c100b613ec04687a30b7e007c8ea87a90d5a2c241ce84c312b2091422892ab06320882083c07925722bf2046c05b149e1cf43a0873f061e2c242c1864b005d016e02d8b01020e0c3c2df89c300f21c7c08d808d115e444c21e88cd21f61384644949915fd041e4e18107121e430402e90e90cd22bfa083cb0100f25da402d40f5932624849d991df21b503ae09d859a81d31cbc0d340e3a546438c55440a38d6e1a6c42189270755025e57d86b70d36025c34d805f16361a4418b86b705121c84051878d122a21349e2820b2ee20376493864b0bc5028e34d828901ba1eb405140dd91ca216446f884b062e2d343a3805f04f60f3c06e8235225a4984b3183bd0095037615b89df077a082c550804a81470c5c35b8b4d0e8e2c9c353805f01ba5f24bda959b26a60ef4025832506fe2c6c34880a281bb0c5c35b869b051208d4896861f2ee202ee31c80ab924e178a051c72113be082c50c833e812f0a6c0254081a022023a02dcc7703de2bf2017c77d00221dda015d4c3229e038c0bb96ec80530c94b71400bab32002a012d629058e4d74bca97a9090e0612008c7bf002200943ad87670ee600a40748351077a1404284850709b20a2c4bb802f007e16443d083e500560ff41e3805129ea016a017c5070a120a2c27d85010d3600bc33e859500ee105437089272ee101de091920100ed00be2cd83e5005608c45b4402980221d6c3b9802901ba140416e85968053004401282990eb61d9c3b98771007e041c3d0802f00520cbc0f94029807e041c1fe83c7209a414c82885d708ea00a2017c011071a27bc09a402980660f1c1fe904d02de0cec6c48a3f012e16445b48021068e01ec0f6802f1fd2508c22989eb200d0096008838b06761d6c3b387730ee200a428584fb0cea1c6416e834701d20d245978a130a8a49acb4082e1179636fc4ac84d9216a0c547bf830f0dda3aa44c589fb114211d4012857d26da22d405587f525b2394a014c05d0051015e0778518809313b41d14047884606bc7e040298ee61d9c3ad80110f7e011c02480290316166c0e085992daa241c26c80dd0d0a126c064803301ea0d440888415224a0bec1044029acd2011c02b841500663dac8a380e901de140401481c500ed015e36586d501460084280859501ba0f941d480ee80931dcc3b3875b00221efc023877126f20064b1f8c75186610542cd8597020e025c280807b00ee066c26c8048808f0d4c31e87070a020372008c011008e031407580bb11ae14042849787079e015c38b9683008219840588081073a050cb6a859b0936306a0a1c5010b42163c3b489fd0d461ac409c87210f1e245c48791e921820eec00e40eb818a011c1d989528017002c075404f8016013a09ec00b071d04ee005926c8273002c427413780162772097c00b23fd04ae005834e8253002c26b412780162902091c00b1301046e0059276822b002c931411180160eda085c00b1299041600584f68207002c60540fd80165e32079c00b1fbd03be00583ca81cb002c65740ad80162ada04cc00b15f102560058b3a80f3002c585407180162cc2034c00b169501860058b2480bf002c5a7405d801616ea02bc00b19cd0126056849d00be144c1f284150305011e00583c9002100f600583c880572704bb8402780165f52012c25904a63fba008c7bf0ee6235c0088027004a4fbc12140278fb2235c96886cd04ea26cc0ba8243093212542c985950e120372012c011008e1dcc3b88025032a44fc96a8f1f1d22009c75489fb23ce262c28c8dbb194e098c024854f2dfd009e28c8032804b090c008c75b00221d9c3b880470f7e01742848953004a009c63a8106804f1af4389802b0d9a1b5c2fe8123092a027a012c02511ae02e2008c8d7008e1dc403886b70022009c01e97e1225d00f602b801100e21adc02e87d9008e) (ReplayFast.packedGroup 6 0x542788f7f1f360c544df8faf08c215f445c8d3f180900a633081c10f7a0014005872f0682463c01f94c30a52036cb0d94610db600a2031c1d901b6032c1fe40618c5e1d5c63a403d802202a43754005800a062ca6196c3008d001602380050cc239c41a981d92a26530c08680d2802b00f43304005800a51fc00a405f878e0ff40994059832a031202ac07b027d012e3be80631495009e01380de807b5bbc09b403380a2015c3d083c6805301ec008802304e2065406a9461024d008e02b87a107f9001e63e80e518aa01646584001800e03cc00080070132001c06e805f00520cbcb9f839d07c2033c0818023015a00cc03085c126b6249441f924d046a1a3c26180688053008c058804b00520e740ca96f08053001c06e805f004602b4c3e8098804700040038023005203ca011c0070f7a017c3b48061012a46044918855017a60a4335804b073a02644f98138800f0314003803300aa000401180cf163e1aac2e088cf0f4a24843e492b90dd9008e01980070b7e00040678023121e43048c085ee804700040ca80810066001c2df87410f464ae43d393c100462aa4025869325f223dcb7781250de216841ce803d219209fc186883909160a84870820b05c22cb2040c033000e16fc3a080010f4619ac04887a91246248442a87c90066001c02a80013052012c39092a30cd60e7406787a715d62c5c43682a316310156062800100530234040401d882a01dc2a04007818a0004014832f0e5e1ef40528ab9000e23dc48b883f23d20654067973f07de0494593839d0d5e00744f1924c80530314025872100020154043804115f6022c48a884d278a00a4105812105c25d7c6df805c81170004019804100961c849518b1a80ab1ef40258ab90e4200cc0118915109a01545a482e104165a7202ac915109a0152043c04b00021a6c0208b3d0066022c0498b4d010e2562049c00100821a6c0458b27012e0e740848afa811721440004087887a000404b839d167a2c9c97480e10d5e49245a487a7122e226c2608b1a80ef24142fe407193f622845da837111e5013e077914e808f03ac03880470a025a8402380fd00e212542064047812612541dc8047009e035c00f83e9013a0ffa023c09300e2021c24a83b901b6318490f8047025631d43b184fb0b1e105403b407189360d34045801f028201c2045c08b00e3125405a80ab0772024c630875900e24a72055c0b51b6603f2049c093015602d602780e9003d02ae79483b881270ee479481050232049c08b8087267a0ee4049851b0155024e6d581c2810f125495280ec809f041408c81270b32013c05d807c809f090c0828119024e16640498117267a125433e83b90e5a146c02788610a8a1d2c0438a2128de02ac05a84ad006636ac07a87631a660accb1a4105a67a12540ad9161014203f207ac0b1048503b61dc8a2118c2054c51083b918c2056407e81170a35038e09482be81bb02ec00040db8836076c1dc40d38e9e160c379872d0332034c972847d0c9e22ea069c74f0b06146c379819909063912061cbf300b9007e000801f0185033e0ca8026817f08ac1c980ec802b005409140bb80820312054c76b015102dec0880b6806f1c4401b40ab83620d7a054c75f09b5028e3a788fc81431d3c3968c27005d024e29781a6811b0ecc28d4081832a03f203cc91d0bae4c12039d1b71b5501c633a911680db1a14bd1405b85660d8a02cc5ad1ad100f648d892921b5007e3308000802b16ac2d3832c800f041458d40038d361b5402b4001802a007c019800300da017c000874f0e9a1d5c187809900b601a42df91f5073a248486e9265015a178c00387a109c2018424592548007016400a805f007a023c07980010e9a01a4001839d01020a1418b80710c72184450197c100c100f6187874f000100c6043807f0b0e0caa00ac06d002a1a6c00087110e1e1d3402d839d0d6e0c5c3d080c500e244b4bda97c90142074c0ea8073124e4d4c09b803d023e087c24c803080e70c5c35b88430eae58d2038c6b70d36028c1d58757015501b63a58000802b00543df808e802b007c000870f0e9a024c00a8079220601c202cc74b00b1008e39080e28003016401987bf003e024c0368001004601e40398afb15da2bdc2e08f3f01ea036c601804a80e701643df806d0002008c03c80930066007c194808d1b1e1d0c039804b1242300c3e496450f4e519458b408d803e01643df806d0002008c03c805b073a00cc046890f2212476cb638665030202a428585a5142203f418740a980b21efc02d839d00da00040118079011a245c44d8893164e2d345998b1b0e5a00cc082890b220a138c254830f0152108427c858326a604dc2a2408d8f4e2d241708c03225a00f415b4079812600cc00f801500e216a45548281042247b44948b1b00e747d48cc85c11645008e000806d00b21efc02d839d012600cc00f8023002a01c42d081e9092a43a4b34988480e335a49dc8ab8804701643df805b000f001c1ce400192b201643df805b073a192c00085e308f21a6c35b802323ca47e43d0892705ba00f49a940238bc611e4003845708321e82003c28512ed00064ac843d00b21efc02d839d0986091411a822d0c9601b435b8093003e000455c8afb05021a4c93296e90652219c432871b0dde1c7438f883710aa0dd45a48b3306fa))) (q (ReplayFast.packedGroup 6 0x1400a810f026a13ec1e0959f0e5e24642cb853b249200240628193010603e407f845d05fe0c5414680070d8e0c0c3bf8089001f004c03c804c801b000c002810f002a04d427d85970a7600243de80c50326007c39780110db60f943be91f10e9a0034278845d01f20bfc9d68e38801b007c23c860d05fe0a2c14680ef0ea900260028003021e005409a87bd018a007c397849528be33b4acc82df001e00bc03d87110e9a002c27680490012014c3bf80ef026e0d6c18e86d5001a2f1a005c0230065002600f872f000a000c062810f002a04d4a2f9599092a33b416f802f0e22003c03d959f0a7612cc0c9850b036213b402480530efe012c52588dd04a2086c05983e5044a078414b8075081e298c4f3803b041a0b4c5bf8009002e3a9a004c035018e400477e40038f7a000c002800b0d6e009400493ef01f65a04008967e8013009400580c50032002402e96cf0b060282004c019003e0094004896f02790066062807b00161ef40018019004a0044360402580161ef400180052c5e006400887228033007c07783510755002e3de8003018a005400f872f000a0f1c1fe800b00921eacb178e39236236243a7834510b9002e3de8003018a007c397801100160fbc32e8331006e0afc2618019001e030a00cc7bd07fa0f1c00f800307161dd418f8d8901f61baa005c7bd000600441fe83c7003e0e2c0628015000a567c03d8bf90eea38e437585ed01ee0c844bb979280131ef400180c50eb61d3c3b080ae800700940018009059a1b74b764009803e00ac0274003804a009c26180c5001201ec00280152b3e007c0058029005a0b7c00c877f2dda000c1b1914f0dce03bc15697c9099a1eaa016c0f9005a0142014c0c5004a002403d800b000a005489b400b804e00140e9800a804f007c013865b04ce5bb41b14027803e4784325806a80170ff435b801f06065ed4047800b00ae453c36d96ec8013007c39780050e9e47c43bd86d10c96100436286dd00120ff40e881d300da1412004c01f0e5e47c43a7877b0db61b74362864b002a0b7c36880052f22009c0e781010a020b74161800902160d72013c01f0e5e47c400a82df0c96077c06680a2804b031401280c1000a0054acf80ef0d3604a400f8027022a0ac438887170666093c16e87a107fa53d40ef4027818a0094060807b000a005409480ef004e07842c98591234a1e842ac83c707fa14b471c836b083e22a42ec8042804f03140718025803e453c19882bf002a00142c9805d0b06567c0129681289e1e840d14025800a005402e85832b3e06c403d801f229e0cc429683330b26064c17f85890a1600941ae833b0d7636ec01388a903be0ff4172935322a201c2013c5d9130d0096924852d00b9005600f8005010a01fc1c6802501de584400a8d87229e193cb76858b00ba451a00ac01f0262017400f838d004a03bc0bd872f01a2031400a80a6804b1ef40138317078e4af400f838d004a1b24014817b0eba00ac38b82dd00120aec6c44029804e009436e8005003e00c436f838d059a00ac098807300a900963de8027003e0e3401496ed005605cc012402b86c60acc8a74029803e009c18b80292252599c1c6817b005600e402d8d5e80571ef40628317078e4af400f86cd000a078424c89c100123622014c01f071a021439784c30c961d34a9b8246804f1a6c3de8085004e130c32586b11a8601dcb1a4027804e162c02e8027003e02141c6817b23c2599c15f80c4804f031400f838d010a001400a807b004a073c0e894c318760f1c02f805105a21b2c36d85932dda00ac1608362804b031400a807b003e0e3403f84df02fe031400f8005032600941e383fd00ba0b42012c0b909fd006606286b70d6a198a00ac74f029e4e6a002c019008e198439780150d36009400280290bfa009cbb682cb120e0d2c10f822900ba0324073834d007e047c0a581510a8e17fc3ac8e7c804f005402380270d36009401485fd003219840028927289e18bc63a97c50ee20932013c7bd002a011c33096a7004e0ff45cb40298f7a005402386612d4e19f435b813b0051006600a80470cc25a9c18b8018805300141e383fd073500663de8015000a4af401383c7016e28fa00ac00500320054023866101de01040148906802b011c03186610032001407d812f065e5a0c00a406380c60064077975f00c601ec032963f002208743ba86ea80cb01ec330801900ce03bc19782d300c6001439781b126f20d8c9fe963f1bc601a42ee8065082a1d640964065800a01940ce89bc80d300147b640678cc2006407796ef017d018e00c866101de0104014c07d00b90066002801900221b9200cc0051a024de4b1f802500524cec1ae80631abe1efc00c806707fa0f1c51f40638c9e324a014c661008d009600286790cfe009401489451a0100a6012868500de03ba012c6850cfe27f43d0802505621ef4013c00507fa0f1c4f240258d0a19fc4fe801f000a340415582af001227241c680250ee258d200ad0d50641002e1d083fd050a03ba002c0470cc2002c1a480050e5e00548c7852906ad0056002870f00ba198400587bd0e9e01f43ad94c300c6036c1fe90fd004d002e014870f0b3e126c33e8677024e1984098850b21ca07043de800500161cbc1f7874d00fa530c859806303b2036c46e8bfd013e0b7c06c8c7505f6) (q (ReplayFast.packedGroup 3 0x3ec01e800b0f420ff471c874f01e2006a003c009000d002e03082dc80130014001810f002a04d400484fb018a064c00f95990b120afcb3491b30662008433b867d0d021d64c204007800a000c0878015026a13ec062801f0e5e001c03d874f078236cc16e802f001a073c16f86dd0201001e0028003021e005409a84fb018a007c00386770d0a19f42c9849905ba007415f8197082a1d5c02282232901001e3de800b000600140878015026a13ec2cb853b249200243de80c50326007c00683c100be567c27f813700220b7c278877f08f223b417f8315051a001c374800e8023007c00187bd001a017c27f81370d6e) (ReplayFast.packedGroup 1 0x800300b20012001c003000a001c0878015026a13ec3de80c5003e026cb17944f2d02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36968 : (runProg 6 (evenMask 217) (s36968,get4 s36968 0) p36968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s36968 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z7580,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4368 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u96 96),(R (R Z5251 u102 102) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2582,(R (R Z6565 u30 30) u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z169 68),Z3641,(R Z7775 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),Z4708,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R Z5544 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6802,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3835,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1177,(R Z4816 u78 78),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5994,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2928 57),(R Z6997 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,(R Z4096 u112 112),Z599,Z599⟩,⟨Z1396,(R Z4972 u112 112),Z1396,Z1396⟩,⟨(R Z2268 u60 60),Z6286,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3104 124),Z7229,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,(R Z7648 u30 30),(R u65 Z24 65)⟩,⟨Z897,(R Z4474 u102 102),Z897,Z897⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨Z2639,Z6638,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3690,(R Z7839 u64 64),(R u65 Z214 65)⟩,⟨(R Z1098 u30 30),(R Z4751 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1935,(R (R Z5692 u102 102) u112 112),Z1935,Z1935⟩,⟨(R u117 Z2788 117),(R Z6842 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨(R Z1229 u96 96),(R (R Z4852 u78 78) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2162,(R Z6062 u30 30),Z2162,Z2162⟩,⟨(R u57 Z2953 57),(R Z7050 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z656 16),Z4170,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1475,Z5020,Z1475,Z1475⟩,⟨Z2348,(R Z6409 u30 30),Z2348,Z2348⟩,⟨(R Z3209 u125 125),(R Z7286 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3542,(R Z7704 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,(R Z4562 u112 112),Z941,Z941⟩,⟨Z1782,(R Z5402 u112 112),Z1782,Z1782⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z6705 u64 64) u111 111),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z301,Z3750,Z301,Z301⟩,⟨Z1120,(R (R Z4772 u78 78) u102 102),Z1120,Z1120⟩,⟨Z1998,(R Z5768 u112 112),Z1998,Z1998⟩,⟨(R u117 Z2847 117),(R Z6877 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z512,(R (R Z3990 u78 78) u91 91),Z512,Z512⟩,⟨(R Z1311 u30 30),(R (R Z4884 u78 78) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2184,Z6146,Z2184,Z2184⟩,⟨(R u57 Z3011 57),(R Z7108 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 Z713 16),Z4246,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1535,Z5087,Z1535,Z1535⟩,⟨Z2409,Z6478,Z2409,Z2409⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R Z7359 u30 30) u111 111),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3589,(R Z7749 u30 30),(R u4 Z151 4)⟩,⟨(R u4 Z987 4),(R Z4652 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R Z5476 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2723 53),(R Z6747 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3787,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1153,(R Z4793 u78 78),Z1153,Z1153⟩,⟨Z2030,(R Z5846 u112 112),Z2030,Z2030⟩,⟨(R u120 Z2905 120),(R Z6914 u111 111),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4046 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1337,Z4935,Z1337,Z1337⟩,⟨Z2225,Z6218,Z2225,Z2225⟩,⟨(R u124 Z3088 124),(R Z7142 u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z757 u111 111),Z4306,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1562 32),(R Z5158 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2475 u64 64),(R Z6533 u30 30),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3373,Z7492,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3430,(R Z7592 u30 30),(R u1 Z9 1)⟩,⟨Z859,Z4380,Z859,Z859⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5263,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2601,Z6586,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z173 68),Z3647,Z7787,(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R Z4735 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R Z5567 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6809,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z396 1),Z3861,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1181,(R Z4821 u78 78),Z1181,Z1181⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6010,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2933 121),(R Z7006 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z622 u45 45),Z4104,(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R Z1418 u60 60),(R Z5000 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2282 124),Z6358,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3158,(R Z7248 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R Z7666 u64 64),(R u65 Z30 65)⟩,⟨Z908,(R Z4494 u102 102),Z908,Z908⟩,⟨Z1729,(R Z5326 u91 91),Z1729,Z1729⟩,⟨Z2649,Z6654,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3707,(R (R Z7847 u64 64) u111 111),Z228⟩,⟨Z1104,(R (R Z4756 u78 78) u102 102),Z1104,Z1104⟩,⟨Z1945,Z5716,Z1945,Z1945⟩,⟨(R u53 Z2819 53),(R Z6846 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,⟨(R u57 Z1248 57),(R Z4859 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2169,Z6082,Z2169,Z2169⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7062,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u16 Z663 16),Z4188,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1481,(R Z5040 u112 112),Z1481,Z1481⟩,⟨Z2362,Z6422,Z2362,Z2362⟩,⟨(R Z3234 u64 64),Z7316,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3563,(R Z7734 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,Z4570,Z966,Z966⟩,⟨Z1790,(R (R Z5424 u91 91) u112 112),Z1790,Z1790⟩,⟨Z2696,(R Z6721 u30 30),Z2696,Z2696⟩⟩,⟨⟨Z306,Z3757,Z306,Z306⟩,⟨Z1124,(R (R Z4777 u78 78) u112 112),Z1124,Z1124⟩,⟨Z2003,Z5778,Z2003,Z2003⟩,⟨(R u120 Z2892 120),Z6884,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z518,(R Z4010 u78 78),Z518,Z518⟩,⟨Z1317,(R Z4893 u78 78),Z1317,Z1317⟩,⟨Z2188,Z6162,Z2188,Z2188⟩,⟨(R u57 Z3015 57),(R Z7118 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z718,(R Z4256 u91 91),Z718,Z718⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5108 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2420,(R Z6491 u64 64),Z2420,Z2420⟩,⟨Z3331,Z7366,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,(R Z7754 u30 30),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R Z4666 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R (R Z5492 u91 91) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z6755,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3794,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1157,(R (R Z4799 u78 78) u91 91),Z1157,Z1157⟩,⟨(R Z2055 u56 56),Z5868,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2909 120),(R Z6929 u111 111),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4056,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1343,Z4946,Z1343,Z1343⟩,⟨(R Z2237 u111 111),Z6238,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3092 124),Z7159,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4314 u91 91),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1568,(R Z5176 u112 112),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6541 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,(R Z7522 u30 30),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3446,(R Z7611 u64 64),(R u1 Z14 1)⟩,⟨Z885,(R Z4394 u112 112),Z885,Z885⟩,⟨(R u1 Z1663 1),Z5276,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6606,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z180 1),Z3674,(R (R Z7795 u64 64) u111 111),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R Z4740 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1881 53),(R (R Z5656 u102 102) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2761 53),Z6823,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3874,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1196 32),(R (R Z4839 u78 78) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2147,(R Z6026 u64 64),Z2147,Z2147⟩,⟨(R u121 Z2938 121),(R Z7030 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z639,Z4122,Z639,Z639⟩,⟨Z1447,(R Z5005 u112 112),Z1447,Z1447⟩,⟨(R u109 Z2328 109),Z6370,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7254 u30 30) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R Z7684 u64 64),(R u65 Z34 65)⟩,⟨Z915,Z4520,Z915,Z915⟩,⟨Z1746,(R Z5366 u112 112),Z1746,Z1746⟩,⟨Z2661,(R Z6670 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z250,Z3722,Z250,Z250⟩,⟨Z1110,(R (R Z4761 u78 78) u112 112),Z1110,Z1110⟩,⟨Z1950,Z5724,Z1950,Z1950⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6853 u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z482,(R Z3976 u78 78),Z482,Z482⟩,⟨(R u121 Z1270 121),(R Z4866 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,Z6114,Z2175,Z2175⟩,⟨(R u121 Z2977 121),Z7084,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,(R Z4206 u102 102),Z705,Z705⟩,⟨Z1490,Z5046,Z1490,Z1490⟩,⟨Z2366,Z6442,Z2366,Z2366⟩,⟨(R (R Z3258 u111 111) u125 125),Z7334,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,(R (R Z7738 u30 30) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,Z4588,Z970,Z970⟩,⟨Z1803,(R (R Z5453 u91 91) u102 102),Z1803,Z1803⟩,⟨(R u120 Z2704 120),Z6734,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z322,Z3762,Z322,Z322⟩,⟨Z1128,(R Z4783 u78 78),Z1128,Z1128⟩,⟨Z2010,(R Z5797 u112 112),Z2010,Z2010⟩,⟨(R u120 Z2896 120),(R Z6898 u111 111),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z532,(R (R Z4024 u78 78) u112 112),Z532,Z532⟩,⟨Z1325,Z4904,Z1325,Z1325⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨(R u121 Z3036 121),(R Z7131 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z743,Z4274,Z743,Z743⟩,⟨(R u32 Z1554 32),(R Z5133 u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2455,Z6502,Z2455,Z2455⟩,⟨Z3341,Z7379,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3615,(R (R Z7760 u30 30) u111 111),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R Z4672 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R Z5502 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z6769 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3801,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1162,(R (R Z4804 u78 78) u91 91),Z1162,Z1162⟩,⟨(R (R Z2078 u102 102) u112 112),Z5962,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z2916 57),(R Z6972 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4074 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R Z4956 u91 91),Z1349,Z1349⟩,⟨Z2242,(R Z6253 u30 30),Z2242,Z2242⟩,⟨(R u124 Z3096 124),Z7175,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4334 u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1573,Z5192,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6549 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R (R Z7530 u30 30) u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,Z7641,(R u65 Z20 65)⟩,⟨Z891,Z4414,Z891,Z891⟩,⟨(R u65 Z1698 65),(R Z5293 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6622,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3683,Z7833,(R u65 Z207 65)⟩,⟨Z1076,(R Z4745 u78 78),Z1076,Z1076⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5673 u102 102) u112 112),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6835,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1215 120),(R (R Z4844 u78 78) u102 102),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7036 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u109 Z645 109),Z4150,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1471 u30 30),Z5011,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6394,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3204,(R Z7269 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3534,(R Z7692 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨Z926,Z4534,Z926,Z926⟩,⟨(R Z1763 u102 102),(R Z5383 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2666,(R Z6686 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3729,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1116,(R Z4767 u78 78),Z1116,Z1116⟩,⟨Z1984,(R Z5737 u112 112),Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z6859,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z491 u78 78),(R Z3984 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1282 u91 91),(R Z4871 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2179,(R Z6130 u30 30),Z2179,Z2179⟩,⟨(R u121 Z2981 121),Z7095,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z709 16),(R Z4226 u112 112),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R Z1498 u125 125),(R Z5061 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2380 109),(R Z6454 u30 30),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7352 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3579,(R Z7744 u30 30),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),Z4602,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R Z5463 u91 91),Z1814,Z1814⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6742,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z330,Z3780,Z330,Z330⟩,⟨Z1137,(R Z4788 u78 78),Z1137,Z1137⟩,⟨Z2026,(R Z5838 u112 112),Z2026,Z2026⟩,⟨(R u120 Z2901 120),(R Z6907 u30 30),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4030 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1330,(R Z4922 u91 91),Z1330,Z1330⟩,⟨Z2217,Z6202,Z2217,Z2217⟩,⟨(R u124 Z3084 124),(R Z7135 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z4290,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u32 Z1558 32),(R Z5141 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u16 Z2463 16),Z6518,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3355,Z7393,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,(R (R Z7766 u30 30) u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),Z4691,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),(R Z5531 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6775,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3809,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1166,(R (R Z4811 u78 78) u91 91),Z1166,Z1166⟩,⟨(R u121 Z2112 121),Z5982,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),(R Z6991 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4088,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1366,(R Z4965 u91 91),Z1366,Z1366⟩,⟨Z2264,Z6266,Z2264,Z2264⟩,⟨(R u124 Z3100 124),(R Z7185 u111 111),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4350 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,(R (R Z5215 u91 91) u112 112),Z1599,Z1599⟩,⟨Z2575,(R (R Z6557 u30 30) u111 111),Z2575,Z2575⟩,⟨Z3417,Z7567,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,Z7586,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4374 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5257 u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2585,(R (R Z6566 u30 30) u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z170 68),Z3642,Z7782,(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z4732,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5550,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R Z6805 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨Z1178,(R Z4817 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R (R Z6998 u30 30) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z602,Z4098,Z602,Z602⟩,⟨(R u32 Z1399 32),Z4973,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2271 124),(R Z6290 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7649 u30 30) u111 111),(R u65 Z25 65)⟩,⟨Z899,(R (R Z4486 u102 102) u112 112),Z899,Z899⟩,⟨Z1720,Z5306,Z1720,Z1720⟩,⟨Z2645,(R Z6642 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),Z3691,(R (R Z7841 u64 64) u111 111),(R u65 Z218 65)⟩,⟨(R Z1100 u30 30),(R Z4752 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1937,(R Z5701 u102 102),Z1937,Z1937⟩,⟨Z2806,(R Z6843 u30 30),Z2806,Z2806⟩⟩,⟨⟨Z453,Z3883,Z453,Z453⟩,⟨Z1235,(R Z4854 u78 78),Z1235,Z1235⟩,⟨Z2163,Z6070,Z2163,Z2163⟩,⟨(R u57 Z2954 57),(R Z7058 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z657,Z4172,Z657,Z657⟩,⟨Z1476,(R Z5022 u112 112),Z1476,Z1476⟩,⟨Z2359,(R Z6410 u30 30),Z2359,Z2359⟩,⟨Z3211,(R Z7287 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3543,(R Z7726 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z950,(R Z4564 u112 112),Z950,Z950⟩,⟨Z1787,Z5407,Z1787,Z1787⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z6706 u64 64) u111 111),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z302,Z3753,Z302,Z302⟩,⟨Z1121,(R Z4773 u78 78),Z1121,Z1121⟩,⟨Z2000,(R Z5769 u112 112),Z2000,Z2000⟩,⟨(R u117 Z2848 117),(R Z6878 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z514,(R (R Z3992 u78 78) u91 91),Z514,Z514⟩,⟨(R Z1313 u30 30),(R (R Z4887 u78 78) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2185,Z6150,Z2185,Z2185⟩,⟨(R u57 Z3012 57),Z7109,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u16 Z714 16),Z4250,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1544,(R (R Z5090 u91 91) u102 102),Z1544,Z1544⟩,⟨Z2410,Z6486,Z2410,Z2410⟩,⟨Z3317,(R (R Z7361 u30 30) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3591,(R Z7750 u30 30),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R Z4653 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5480 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6748,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3789,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1154,(R Z4794 u78 78),Z1154,Z1154⟩,⟨Z2032,(R Z5852 u112 112),Z2032,Z2032⟩,⟨(R u120 Z2906 120),(R Z6916 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4048 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,Z4936,Z1338,Z1338⟩,⟨Z2230,(R Z6222 u111 111),Z2230,Z2230⟩,⟨(R u124 Z3089 124),(R Z7144 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4310,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u32 Z1563 32),Z5164,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2507,(R Z6534 u30 30),Z2507,Z2507⟩,⟨Z3375,(R Z7500 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R (R Z7596 u30 30) u64 64),(R u1 Z11 1)⟩,⟨Z864,Z4382,Z864,Z864⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5266,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2602,Z6594,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3649,(R Z7788 u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R (R Z4736 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z5570 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6814,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z4824 u78 78),Z1182,Z1182⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R u121 Z2934 121),(R Z7015 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z623 u45 45),Z4114,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u124 Z1435 124),(R Z5001 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2284 124),(R Z6361 u30 30),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3179 u64 64),(R Z7250 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R Z7672 u64 64),(R u65 Z31 65)⟩,⟨Z911,(R Z4506 u102 102),Z911,Z911⟩,⟨Z1734,(R Z5333 u112 112),Z1734,Z1734⟩,⟨Z2658,Z6658,Z2658,Z2658⟩⟩,⟨⟨Z243,Z3710,(R Z7848 u64 64),Z243⟩,⟨Z1105,(R Z4757 u78 78),Z1105,Z1105⟩,⟨Z1946,(R Z5718 u112 112),Z1946,Z1946⟩,⟨(R u53 Z2820 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z464,Z3907,Z464,Z464⟩,⟨(R u57 Z1253 57),(R (R Z4861 u78 78) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2171,(R Z6090 u111 111),Z2171,Z2171⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7064,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u16 Z665 16),Z4190,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1484,(R Z5041 u112 112),Z1484,Z1484⟩,⟨Z2363,Z6426,Z2363,Z2363⟩,⟨(R Z3235 u64 64),Z7323,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3564,(R Z7735 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),Z4582,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1791,(R Z5429 u91 91),Z1791,Z1791⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6725,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z315,Z3758,Z315,Z315⟩,⟨Z1125,(R Z4778 u78 78),Z1125,Z1125⟩,⟨Z2004,Z5782,Z2004,Z2004⟩,⟨(R u120 Z2893 120),Z6889,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z520,(R Z4014 u78 78),Z520,Z520⟩,⟨Z1319,(R Z4896 u78 78),Z1319,Z1319⟩,⟨Z2189,(R Z6166 u64 64),Z2189,Z2189⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7127 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z721,Z4258,Z721,Z721⟩,⟨(R (R Z1550 u78 78) u96 96),Z5114,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2421,(R Z6493 u30 30),Z2421,Z2421⟩,⟨Z3333,(R Z7367 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,(R (R Z7756 u30 30) u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4668 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R (R Z5493 u91 91) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6760,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3795,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1158,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1158,Z1158⟩,⟨(R Z2056 u56 56),Z5935,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2910 120),(R Z6958 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4060,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1344,Z4951,Z1344,Z1344⟩,⟨(R Z2238 u111 111),Z6242,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3093 124),(R Z7167 u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4322 u91 91) u102 102),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1569,(R Z5177 u112 112),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3384,(R Z7526 u30 30),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R Z7626 u64 64),(R u1 Z15 1)⟩,⟨Z887,(R Z4396 u112 112),Z887,Z887⟩,⟨(R u65 Z1689 65),(R Z5278 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6610,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z186 1),Z3675,(R Z7796 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R Z4741 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z5662 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z6825,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3875,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R (R Z4840 u78 78) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2149,Z6030,Z2149,Z2149⟩,⟨(R u121 Z2942 121),(R Z7031 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4130 u91 91),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1461,Z5006,Z1461,Z1461⟩,⟨(R u109 Z2330 109),Z6374,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3183 u30 30),(R (R Z7256 u30 30) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R (R Z7686 u64 64) u111 111),Z35⟩,⟨Z916,(R Z4526 u112 112),Z916,Z916⟩,⟨(R Z1760 u102 102),Z5372,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2662,Z6674,Z2662,Z2662⟩⟩,⟨⟨Z251,Z3725,Z251,Z251⟩,⟨Z1113,(R Z4762 u78 78),Z1113,Z1113⟩,⟨Z1977,(R Z5732 u112 112),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6855 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3978 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),(R Z4867 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨(R u121 Z2978 121),(R Z7085 u30 30),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z706 16),Z4210,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R Z1495 u125 125),Z5049,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2367,(R Z6446 u64 64),Z2367,Z2367⟩,⟨(R Z3259 u125 125),Z7339,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3574,(R Z7739 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),(R Z4594 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z5454 u91 91),Z1805,Z1805⟩,⟨(R u120 Z2705 120),(R Z6738 u30 30),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z327,Z3763,Z327,Z327⟩,⟨Z1129,(R (R Z4784 u78 78) u91 91),Z1129,Z1129⟩,⟨Z2013,(R Z5800 u112 112),Z2013,Z2013⟩,⟨(R u120 Z2897 120),(R Z6900 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4026 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1326,(R Z4914 u112 112),Z1326,Z1326⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨(R u121 Z3037 121),(R Z7132 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z745,Z4275,Z745,Z745⟩,⟨(R u32 Z1555 32),(R Z5137 u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u16 Z2458 16),Z6506,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3351,Z7384,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3619,(R (R Z7762 u30 30) u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),Z4674,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R Z5508 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),Z6770,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3803,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1163,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1163,Z1163⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6976,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4082,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,(R Z4957 u91 91),Z1358,Z1358⟩,⟨Z2243,(R Z6254 u30 30),Z2243,Z2243⟩,⟨(R u124 Z3097 124),(R Z7178 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4342 u91 91) u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1593,(R Z5201 u112 112),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6550 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,(R Z7538 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R Z7642 u64 64),(R u65 Z21 65)⟩,⟨Z892,Z4416,Z892,Z892⟩,⟨(R u65 Z1700 65),(R Z5296 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6626 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3684,(R Z7834 u111 111),(R u65 Z208 65)⟩,⟨Z1082,(R Z4746 u78 78),Z1082,Z1082⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5687 u102 102) u112 112),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6838 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1218 120),(R (R Z4848 u78 78) u102 102),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2157,Z6054,Z2157,Z2157⟩,⟨Z2946,(R Z7043 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z646 u78 78),Z4154,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1472 u30 30),(R Z5014 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6398 u64 64),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3205 u125 125),(R Z7275 u111 111),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3536,(R Z7693 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z935,Z4546,Z935,Z935⟩,⟨(R Z1764 u102 102),(R Z5397 u112 112),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2669,Z6694,Z2669,Z2669⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3730,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1117,(R Z4768 u78 78),Z1117,Z1117⟩,⟨Z1985,Z5738,Z1985,Z1985⟩,⟨(R u117 Z2844 117),(R Z6862 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z492 u78 78),(R Z3986 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨Z2180,Z6134,Z2180,Z2180⟩,⟨(R u121 Z2982 121),(R Z7097 u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4228 u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R Z1499 u125 125),(R Z5066 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z6458,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨(R u124 Z3291 124),(R Z7353 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3581,(R (R Z7745 u30 30) u111 111),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),Z4614,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R (R Z5466 u91 91) u112 112),Z1815,Z1815⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6744,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z332,Z3782,Z332,Z332⟩,⟨Z1143,(R Z4789 u78 78),Z1143,Z1143⟩,⟨(R Z2027 u111 111),(R Z5841 u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u120 Z2902 120),Z6908,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4032 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1331,Z4927,Z1331,Z1331⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨(R u124 Z3085 124),(R (R Z7136 u30 30) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4291,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u32 Z1559 32),Z5147,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u16 Z2467 16),(R Z6522 u111 111),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3357,(R Z7394 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u68 Z166 68)⟩,⟨Z1018,Z4692,Z1018,Z1018⟩,⟨(R u68 Z1853 68),Z5532,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z6776 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3823,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1172,(R (R Z4812 u78 78) u91 91),Z1172,Z1172⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5986,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2922 57),(R Z6992 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4093 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1367,(R Z4967 u102 102),Z1367,Z1367⟩,⟨(R Z2265 u60 60),Z6270,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3101 124),(R Z7187 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4352 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5221 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2576,(R (R Z6558 u30 30) u111 111),Z2576,Z2576⟩,⟨Z3418,(R Z7568 u30 30),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R Z7587 u64 64),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4376 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1611 32),Z5258,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2598,Z6570,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z171 68),Z3644,(R Z7784 u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R Z4733 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z5552 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z6806,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1179,(R (R Z4819 u78 78) u112 112),Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z620,Z4100,Z620,Z620⟩,⟨(R u32 Z1400 32),Z4978,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2276 124),Z6350,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7243,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R (R Z7651 u30 30) u64 64),(R u65 Z28 65)⟩,⟨Z901,(R (R Z4488 u102 102) u112 112),Z901,Z901⟩,⟨Z1723,Z5312,Z1723,Z1723⟩,⟨Z2646,Z6646,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3692,(R Z7843 u111 111),(R u65 Z219 65)⟩,⟨(R Z1101 u30 30),(R (R Z4753 u78 78) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1939,(R Z5710 u112 112),Z1939,Z1939⟩,⟨(R u53 Z2817 53),(R Z6844 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z4857 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z6074,Z2164,Z2164⟩,⟨(R u57 Z2955 57),Z7059,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z659,Z4182,Z659,Z659⟩,⟨Z1478,(R Z5036 u112 112),Z1478,Z1478⟩,⟨Z2360,Z6414,Z2360,Z2360⟩,⟨(R Z3232 u64 64),(R Z7290 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3547,(R (R Z7731 u64 64) u111 111),Z88⟩,⟨Z956,Z4566,Z956,Z956⟩,⟨Z1788,Z5411,Z1788,Z1788⟩,⟨(R u120 Z2693 120),(R Z6710 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z303,Z3754,Z303,Z303⟩,⟨Z1122,(R Z4774 u78 78),Z1122,Z1122⟩,⟨Z2001,(R Z5772 u112 112),Z2001,Z2001⟩,⟨(R u120 Z2890 120),(R Z6880 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z515,(R Z3994 u78 78),Z515,Z515⟩,⟨Z1315,(R (R Z4888 u78 78) u112 112),Z1315,Z1315⟩,⟨Z2186,Z6154,Z2186,Z2186⟩,⟨(R u57 Z3013 57),Z7114,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 Z715 16),Z4252,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5095 u91 91) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2411,(R Z6489 u64 64),Z2411,Z2411⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,(R (R Z7751 u30 30) u111 111),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z4654 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R (R Z5488 u91 91) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6751,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3792,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1155,(R Z4797 u78 78),Z1155,Z1155⟩,⟨Z2035,Z5856,Z2035,Z2035⟩,⟨(R u120 Z2907 120),Z6923,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4052,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1339,(R Z4937 u91 91),Z1339,Z1339⟩,⟨Z2235,Z6226,Z2235,Z2235⟩,⟨(R u124 Z3090 124),Z7148,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u16 Z762 16),Z4311,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1565,(R Z5172 u112 112),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6537 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z7511 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,Z7597,(R u1 Z12 1)⟩,⟨Z877,Z4386,Z877,Z877⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5267,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2605,(R Z6598 u64 64),Z2605,Z2605⟩⟩,⟨⟨Z175,Z3651,(R Z7790 u64 64),Z175⟩,⟨(R u117 Z1062 117),(R Z4737 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z5571 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z6817 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1184 32),(R Z4825 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2143,(R Z6018 u111 111),Z2143,Z2143⟩,⟨(R u121 Z2936 121),(R Z7021 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z637,Z4118,Z637,Z637⟩,⟨(R u124 Z1436 124),Z5002,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2290 u112 112),(R Z6362 u30 30),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7252 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R Z7677 u64 64),(R u65 Z32 65)⟩,⟨Z913,Z4514,Z913,Z913⟩,⟨Z1735,Z5339,Z1735,Z1735⟩,⟨Z2659,(R Z6662 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z248,Z3713,(R (R Z7850 u64 64) u111 111),Z248⟩,⟨Z1107,(R Z4758 u78 78),Z1107,Z1107⟩,⟨Z1948,Z5720,Z1948,Z1948⟩,⟨(R u53 Z2821 53),Z6850,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z466,Z3911,Z466,Z466⟩,⟨(R u57 Z1254 57),(R Z4862 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2173,(R Z6098 u64 64),Z2173,Z2173⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7065 u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u16 Z667 16),(R Z4194 u91 91),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1485,Z5042,Z1485,Z1485⟩,⟨Z2364,Z6430,Z2364,Z2364⟩,⟨Z3237,Z7328,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,(R Z7736 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),Z4583,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1792,(R Z5430 u91 91),Z1792,Z1792⟩,⟨(R u124 Z2701 124),Z6727,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z316,Z3759,Z316,Z316⟩,⟨Z1126,(R Z4779 u78 78),Z1126,Z1126⟩,⟨Z2007,Z5788,Z2007,Z2007⟩,⟨(R u120 Z2894 120),(R Z6891 u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z523,(R (R Z4022 u78 78) u112 112),Z523,Z523⟩,⟨Z1320,(R Z4897 u78 78),Z1320,Z1320⟩,⟨Z2194,Z6170,Z2194,Z2194⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7128 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z723,(R Z4266 u102 102),Z723,Z723⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5127 u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2423 u45 45),(R Z6494 u30 30),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3337,(R Z7369 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3613,(R (R Z7758 u30 30) u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),(R Z4669 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),(R Z5494 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z6767,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3797,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1160,(R (R Z4802 u78 78) u91 91),Z1160,Z1160⟩,⟨(R u120 Z2062 120),Z5954,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2911 120),(R Z6961 u30 30),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4061 u91 91),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1346,(R Z4952 u91 91),Z1346,Z1346⟩,⟨(R Z2240 u111 111),Z6246,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3094 124),(R Z7169 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4326 u91 91),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1571,Z5182,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6545 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R (R Z7528 u30 30) u111 111),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R (R Z7631 u64 64) u111 111),(R u1 Z16 1)⟩,⟨Z888,Z4398,Z888,Z888⟩,⟨(R u65 Z1692 65),Z5284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6614,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z202 65),Z3677,Z7801,(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R Z4742 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5665 u102 102) u112 112),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2763 53),(R Z6828 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,(R (R (R Z4842 u78 78) u102 102) u112 112),Z1211,Z1211⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨(R u121 Z2943 121),(R Z7033 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4134,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1469 u30 30),Z5007,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2339 109),Z6382,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7261,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R Z7687 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4528 u112 112),Z917,Z917⟩,⟨(R Z1761 u102 102),(R Z5375 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2663,(R Z6678 u111 111),Z2663,Z2663⟩⟩,⟨⟨Z254,Z3726,Z254,Z254⟩,⟨Z1114,(R Z4763 u78 78),Z1114,Z1114⟩,⟨Z1979,(R Z5733 u112 112),Z1979,Z1979⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6856,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z488 u78 78),(R Z3980 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4869 u78 78) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6126,Z2177,Z2177⟩,⟨(R u121 Z2979 121),Z7087,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z707 16),Z4214,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R Z1496 u125 125),Z5050,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2368,Z6450,Z2368,Z2368⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7342 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3575,(R (R Z7740 u30 30) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),(R Z4596 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,(R Z5455 u91 91),Z1808,Z1808⟩,⟨(R u124 Z2706 124),Z6739,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z328,Z3775,Z328,Z328⟩,⟨Z1134,(R Z4785 u78 78),Z1134,Z1134⟩,⟨(R Z2024 u111 111),(R Z5801 u112 112),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2899 120),Z6901,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z541,(R Z4028 u78 78),Z541,Z541⟩,⟨Z1328,Z4920,Z1328,Z1328⟩,⟨Z2207,(R Z6193 u30 30),Z2207,Z2207⟩,⟨(R u121 Z3039 121),(R Z7133 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z748,Z4278,Z748,Z748⟩,⟨(R u32 Z1556 32),Z5138,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2459,Z6510,Z2459,Z2459⟩,⟨Z3352,Z7388,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R (R Z7763 u30 30) u111 111),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),Z4686,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),(R Z5522 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z6772,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3806,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1164,(R (R Z4807 u78 78) u91 91),Z1164,Z1164⟩,⟨(R u57 Z2086 57),Z5974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),(R Z6981 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4084,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,(R (R Z4959 u91 91) u112 112),Z1363,Z1363⟩,⟨Z2255,Z6258,Z2255,Z2255⟩,⟨(R u124 Z3098 124),Z7179,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4344 u91 91) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1594,Z5207,Z1594,Z1594⟩,⟨Z2560,(R Z6553 u30 30),Z2560,Z2560⟩,⟨Z3413,(R Z7560 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z7643 u30 30),(R u65 Z22 65)⟩,⟨Z894,Z4418,Z894,Z894⟩,⟨(R u65 Z1703 65),(R Z5297 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6630,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3686,(R Z7836 u64 64),(R u65 Z212 65)⟩,⟨Z1088,(R Z4749 u78 78),Z1088,Z1088⟩,⟨Z1925,(R (R Z5688 u102 102) u112 112),Z1925,Z1925⟩,⟨(R u117 Z2784 117),(R Z6839 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1221 120),(R Z4849 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2158,Z6058,Z2158,Z2158⟩,⟨(R u57 Z2951 57),Z7044,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z653 16),(R Z4162 u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1473,Z5015,Z1473,Z1473⟩,⟨(R (R u109 Z2346 109) u125 125),Z6402,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3206 u125 125),(R Z7280 u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3538,(R Z7695 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨Z938,Z4550,Z938,Z938⟩,⟨Z1765,(R Z5398 u112 112),Z1765,Z1765⟩,⟨Z2670,(R Z6698 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3732,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1118,(R (R Z4769 u78 78) u91 91),Z1118,Z1118⟩,⟨Z1986,Z5742,Z1986,Z1986⟩,⟨(R u117 Z2845 117),Z6870,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,(R Z3987 u78 78),Z493,Z493⟩,⟨Z1302,(R Z4875 u78 78),Z1302,Z1302⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨Z2999,Z7103,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z711 16),Z4230,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1531,Z5072,Z1531,Z1531⟩,⟨Z2406,Z6462,Z2406,Z2406⟩,⟨(R u120 Z3292 120),(R Z7357 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3585,(R Z7746 u30 30),(R u4 Z148 4)⟩,⟨(R u4 Z984 4),Z4618,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,(R Z5472 u91 91),Z1816,Z1816⟩,⟨(R u53 Z2721 53),(R Z6745 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z333,Z3784,Z333,Z333⟩,⟨Z1146,(R Z4790 u78 78),Z1146,Z1146⟩,⟨(R Z2028 u111 111),(R Z5842 u112 112),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u120 Z2903 120),Z6912,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z546,(R Z4042 u78 78),Z546,Z546⟩,⟨Z1335,(R Z4930 u112 112),Z1335,Z1335⟩,⟨Z2223,Z6210,Z2223,Z2223⟩,⟨(R u124 Z3086 124),Z7139,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4292,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 Z1560 32),(R Z5150 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u16 Z2469 16),Z6526,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3359,(R (R Z7396 u64 64) u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,(R (R Z7768 u30 30) u64 64),(R u68 Z167 68)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5533,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z6778 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3830,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1173,(R (R Z4814 u78 78) u102 102),Z1173,Z1173⟩,⟨(R u121 Z2117 121),(R Z5989 u30 30),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),(R Z6993 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4094 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z4968,Z1394,Z1394⟩,⟨(R Z2266 u60 60),Z6274,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3102 124),(R Z7212 u111 111),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4362 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5228 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2580,(R Z6561 u30 30),Z2580,Z2580⟩,⟨Z3420,Z7576,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,(R Z7588 u30 30),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),Z4378,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5261 u112 112),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2599,Z6582,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z172 68),Z3645,(R Z7786 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4734 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R Z5566 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6808 u30 30),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1180,(R Z4820 u78 78),Z1180,Z1180⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6006,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2932 121),Z7005,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4102,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u32 Z1405 32),(R (R Z4995 u102 102) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2278 124),Z6354,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7245 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z7659 u64 64),(R u65 Z29 65)⟩,⟨Z903,(R Z4490 u102 102),Z903,Z903⟩,⟨Z1726,(R (R Z5320 u91 91) u112 112),Z1726,Z1726⟩,⟨Z2648,(R Z6650 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z225,Z3696,(R Z7845 u64 64),Z225⟩,⟨Z1103,(R Z4754 u78 78),Z1103,Z1103⟩,⟨Z1942,Z5712,Z1942,Z1942⟩,⟨(R u53 Z2818 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z461,Z3885,Z461,Z461⟩,⟨(R u57 Z1242 57),(R Z4858 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6078,Z2166,Z2166⟩,⟨(R u57 Z2956 57),Z7060,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z661,Z4186,Z661,Z661⟩,⟨Z1479,(R Z5037 u112 112),Z1479,Z1479⟩,⟨Z2361,Z6418,Z2361,Z2361⟩,⟨(R Z3233 u64 64),(R (R Z7291 u64 64) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,(R Z7733 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),Z4567,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1789,Z5417,Z1789,Z1789⟩,⟨(R u124 Z2694 124),Z6713,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z304,Z3756,Z304,Z304⟩,⟨Z1123,(R Z4775 u78 78),Z1123,Z1123⟩,⟨Z2002,(R Z5773 u112 112),Z2002,Z2002⟩,⟨(R u120 Z2891 120),(R (R Z6882 u64 64) u111 111),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z517,(R Z3996 u78 78),Z517,Z517⟩,⟨Z1316,(R Z4889 u78 78),Z1316,Z1316⟩,⟨Z2187,(R Z6158 u111 111),Z2187,Z2187⟩,⟨(R u57 Z3014 57),(R Z7117 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z716,(R Z4254 u91 91),Z716,Z716⟩,⟨(R Z1548 u96 96),(R Z5101 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2418,(R Z6490 u64 64),Z2418,Z2418⟩,⟨Z3323,Z7364,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,(R (R Z7753 u30 30) u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z4656 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R (R Z5489 u91 91) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z6754 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3793,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1156,(R Z4798 u78 78),Z1156,Z1156⟩,⟨Z2052,Z5862,Z2052,Z2052⟩,⟨(R u120 Z2908 120),Z6928,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4054,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1340,(R Z4945 u112 112),Z1340,Z1340⟩,⟨(R Z2236 u111 111),(R Z6230 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3091 124),(R Z7151 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z4312,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1566,(R Z5173 u112 112),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,Z7514,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,(R Z7604 u64 64),(R u1 Z13 1)⟩,⟨Z882,Z4388,Z882,Z882⟩,⟨Z1659,(R Z5270 u112 112),Z1659,Z1659⟩,⟨Z2606,Z6602,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z176 1),Z3671,(R Z7791 u111 111),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R (R Z4739 u78 78) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1877 53),Z5576,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2760 53),(R Z6819 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1193 32),(R (R Z4838 u78 78) u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2145,Z6022,Z2145,Z2145⟩,⟨(R u121 Z2937 121),(R Z7028 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u109 Z638 109),Z4120,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5003,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7253 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3506,(R Z7681 u64 64),(R u65 Z33 65)⟩,⟨Z914,Z4518,Z914,Z914⟩,⟨Z1736,(R (R Z5356 u102 102) u112 112),Z1736,Z1736⟩,⟨Z2660,Z6666,Z2660,Z2660⟩⟩,⟨⟨Z249,Z3719,Z249,Z249⟩,⟨Z1108,(R Z4759 u78 78),Z1108,Z1108⟩,⟨Z1949,Z5723,Z1949,Z1949⟩,⟨(R u53 Z2822 53),Z6852,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z476,(R Z3974 u78 78),Z476,Z476⟩,⟨(R u121 Z1268 121),(R Z4863 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2174,Z6106,Z2174,Z2174⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7067 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z670,Z4198,Z670,Z670⟩,⟨Z1487,Z5045,Z1487,Z1487⟩,⟨Z2365,(R Z6438 u111 111),Z2365,Z2365⟩,⟨Z3244,(R Z7333 u30 30),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3568,(R Z7737 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),Z4586,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1802,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1802,Z1802⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6732,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z321,Z3761,Z321,Z321⟩,⟨Z1127,(R Z4782 u78 78),Z1127,Z1127⟩,⟨Z2009,(R Z5796 u112 112),Z2009,Z2009⟩,⟨(R u120 Z2895 120),Z6897,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z526,(R (R Z4023 u78 78) u112 112),Z526,Z526⟩,⟨Z1322,(R Z4903 u78 78),Z1322,Z1322⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7129 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z742,Z4270,Z742,Z742⟩,⟨Z1553,(R (R Z5131 u102 102) u112 112),Z1553,Z1553⟩,⟨Z2426,Z6498,Z2426,Z2426⟩,⟨Z3339,Z7373,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3614,(R Z7759 u30 30),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4670 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R Z5498 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z6768,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3799,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1161,(R (R Z4803 u78 78) u91 91),Z1161,Z1161⟩,⟨(R u120 Z2066 120),Z5958,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2914 57),(R Z6970 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4062 u91 91),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1347,(R (R Z4954 u91 91) u102 102),Z1347,Z1347⟩,⟨(R Z2241 u111 111),Z6250,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3095 124),(R (R Z7171 u64 64) u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4330 u91 91),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1572,Z5186,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R Z7529 u30 30),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R Z7633 u30 30),(R u1 Z18 1)⟩,⟨Z890,Z4402,Z890,Z890⟩,⟨(R u65 Z1694 65),(R Z5292 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6618 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z206 65),Z3680,(R (R Z7816 u64 64) u111 111),(R u65 Z206 65)⟩,⟨Z1070,(R (R Z4744 u78 78) u112 112),Z1070,Z1070⟩,⟨(R u117 Z1913 117),(R Z5671 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6829 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R (R Z4843 u78 78) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2154,Z6038,Z2154,Z2154⟩,⟨(R u121 Z2944 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4142 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1470 u30 30),Z5010,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6386,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3200,(R Z7262 u111 111),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R Z7688 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨Z924,Z4530,Z924,Z924⟩,⟨Z1762,Z5381,Z1762,Z1762⟩,⟨Z2665,Z6682,Z2665,Z2665⟩⟩,⟨⟨(R Z275 u78 78),Z3727,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1115,(R Z4766 u78 78),Z1115,Z1115⟩,⟨Z1982,(R Z5736 u112 112),Z1982,Z1982⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6858,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z490,(R Z3982 u78 78),Z490,Z490⟩,⟨(R u121 Z1280 121),(R Z4870 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,(R Z6129 u30 30),Z2178,Z2178⟩,⟨(R u121 Z2980 121),(R Z7094 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z708 16),Z4218,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R Z1497 u125 125),Z5056,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2372 u45 45),(R Z6453 u30 30),(R Z2372 u45 45),(R Z2372 u45 45)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7349,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3577,(R Z7743 u30 30),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),Z4598,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,(R (R Z5457 u91 91) u112 112),Z1813,Z1813⟩,⟨(R u124 Z2707 124),Z6740,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z329,Z3778,Z329,Z329⟩,⟨Z1135,(R (R Z4787 u78 78) u102 102),Z1135,Z1135⟩,⟨(R Z2025 u111 111),Z5810,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2900 120),Z6906,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4029 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1329,Z4921,Z1329,Z1329⟩,⟨Z2210,(R Z6194 u30 30),Z2210,Z2210⟩,⟨(R u124 Z3083 124),(R (R Z7134 u30 30) u111 111),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4286 u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1557 32),Z5139,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u16 Z2461 16),Z6514,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3353,(R Z7392 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,(R (R Z7765 u30 30) u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),Z4690,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R (R Z5525 u102 102) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6773,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3808,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1165,(R (R Z4808 u78 78) u91 91),Z1165,Z1165⟩,⟨(R u57 Z2093 57),Z5978,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2920 57),(R Z6989 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4086,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,(R Z4964 u91 91),Z1364,Z1364⟩,⟨(R Z2263 u60 60),Z6262,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3099 124),Z7184,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z811,(R Z4346 u91 91),Z811,Z811⟩,⟨Z1595,(R Z5208 u91 91),Z1595,Z1595⟩,⟨Z2574,(R Z6554 u30 30),Z2574,Z2574⟩,⟨Z3415,(R (R Z7565 u64 64) u111 111),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7647 u30 30),(R u65 Z23 65)⟩,⟨Z895,Z4420,Z895,Z895⟩,⟨Z1706,Z5298,Z1706,Z1706⟩,⟨Z2635,Z6634,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3689,(R Z7837 u111 111),(R u65 Z213 65)⟩,⟨Z1095,(R Z4750 u78 78),Z1095,Z1095⟩,⟨Z1931,(R (R Z5691 u102 102) u112 112),Z1931,Z1931⟩,⟨(R u117 Z2786 117),(R Z6840 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u120 Z1224 120),(R Z4850 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2159,(R Z6061 u30 30),Z2159,Z2159⟩,⟨(R u57 Z2952 57),Z7048,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z654 16),Z4166,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1474,Z5019,Z1474,Z1474⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6406,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3207 u125 125),(R Z7284 u111 111),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,(R (R Z7696 u30 30) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,Z4554,Z940,Z940⟩,⟨Z1773,(R Z5401 u112 112),Z1773,Z1773⟩,⟨(R Z2690 u60 60),(R Z6702 u111 111),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z281,Z3749,Z281,Z281⟩,⟨Z1119,(R Z4770 u78 78),Z1119,Z1119⟩,⟨Z1995,(R Z5754 u112 112),Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z6874,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z505,(R Z3988 u78 78),Z505,Z505⟩,⟨(R Z1310 u30 30),(R (R Z4883 u78 78) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2183,Z6142,Z2183,Z2183⟩,⟨(R u57 Z3010 57),(R Z7106 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 Z712 16),Z4234,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1533,(R Z5081 u112 112),Z1533,Z1533⟩,⟨Z2407,Z6470,Z2407,Z2407⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7358 u30 30),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3586,(R (R Z7747 u30 30) u64 64),(R u4 Z150 4)⟩,⟨(R u4 Z986 4),(R Z4650 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,(R (R Z5474 u91 91) u112 112),Z1817,Z1817⟩,⟨(R u53 Z2722 53),Z6746,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,⟨Z1151,(R (R Z4792 u78 78) u112 112),Z1151,Z1151⟩,⟨(R Z2029 u111 111),(R Z5845 u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2904 120),Z6913,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4044 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,Z4931,Z1336,Z1336⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u124 Z3087 124),Z7141,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4294,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 Z1561 32),Z5156,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u16 Z2472 16),(R Z6530 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3639,(R Z7773 u111 111),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),Z4706,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R Z5535 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z6796 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3833,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1176,(R Z4815 u78 78),Z1176,Z1176⟩,⟨(R u121 Z2119 121),(R Z5990 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),(R Z6996 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4095 u112 112),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 Z1395 32),Z4969,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2267 u60 60),Z6278,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3103 124),Z7220,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4366 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5234,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2581,(R Z6562 u30 30),Z2581,Z2581⟩,⟨Z3422,(R Z7577 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36968 ok36968)
