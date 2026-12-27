import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29941 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 90117) (lf 90117)) (node (lf 12416589993) (lf 126455380754476) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 1044959919260631078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726957799) (lf 855787287454646294) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1646737) (lf 3506533) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 117661435084876) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551566) (lf 15235530972) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194637) (lf 6936804530807277813808) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422773267) (lf 12483338298) (lf 3422773267) (lf 3422773267)) (node (lf 103915996881045) (lf 125359358771296) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623764) (lf 990910674673270796) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056437)) (node (node (lf 516119) (lf 1080962874132037660) (lf 516119) (lf 516119)) (node (lf 103916399665325) (lf 1022418280415428628) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956382669815962) (lf 1044916484389912596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056411))) (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 125356003328046) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1022431476971077688) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 122060286918678) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 97318524526761) (lf 119860592590926) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191291231262545068174) (lf 7231790286609372577804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 7010609525898806263864) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 1008923973335646294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135252279705766) (lf 9372063008604333998182) (lf 135252279705766) (lf 135252279705766)) (node (lf 122609976631495) (lf 855761998686896142) (lf 122609976631495) (lf 122609976631495)) (lf 8121131109)) (node (node (lf 11208532131) (lf 1008919572671741980) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 124806381305878) (lf 17114325167) (lf 17114325167)) (node (lf 1008928926708973774) (lf 6936768486617095995412) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 1974497))) (node (node (node (lf 1220741) (lf 3408207) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 8486529193584326639668) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 122058407960636) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579048063144) (lf 990896381961420826) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959840803) (lf 1080989262411497556) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573325) (lf 990876589812301836) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762097385646) (lf 999907981678657598) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416393365) (lf 1117018059967332359) (lf 12416393365) (lf 12416393365)) (node (lf 2039993) (lf 1022425976460066828) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 6936768483318561112078) (lf 66526963769417) (lf 66526963769417)) (lf 7986798679)) (node (node (lf 125906229502117) (lf 14362001436) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 846761398985261082) (lf 14161600707) (lf 14161600707)) (node (lf 15101272273) (lf 8560136008302017871892) (lf 15101272273) (lf 15101272273)) (lf 3260685))) (node (node (node (lf 335889) (lf 3342681) (lf 335889) (lf 335889)) (node (lf 8707709974640019669132) (lf 1144016568389894202) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 124809469526084) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 999895885305741348) (lf 1958125) (lf 1958125))) (node (node (lf 139277) (lf 1105948) (lf 139277) (lf 139277)) (node (lf 33538930286629) (lf 125358687682646) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906933904) (lf 990893082486964236) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175145169) (lf 999917878491414608) (lf 16175145169) (lf 16175145169))) (node (node (lf 119859250946194) (lf 16644104312) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399648923) (lf 846754801915494414) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558312547387064394) (lf 999903580410855438) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 13872496542763149099064)) (node (node (lf 3288670247) (lf 1117024657037197340) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 1022421580024102948) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 846761396367736854) (lf 130307766132933) (lf 130307766132933)) (lf 3195173)))) (node (node (node (node (lf 155655) (lf 3227955) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 846773495223779376) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 936853181466918934) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 9150611993433217990732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945543) (lf 5682236762817187397644) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315497005) (lf 7305757426680649449520) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 1080976068271767559) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 136354475212896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 666610811652964366) (lf 1761367) (lf 1761367)) (lf 2056439)) (node (node (lf 4228046863) (lf 12482723868) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 1022424877485293588) (lf 4228341807) (lf 4228341807)) (node (lf 123160135155916) (lf 7674539170375017906196) (lf 123160135155916) (lf 123160135155916)) (lf 14093884496544902529086))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 131953073193006) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638077641) (lf 1044959920468590648) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 6936768489915630878746) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 131955220676686) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 999880490532110348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 1044956072177893432) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838659603) (lf 1117010363385823237) (lf 5838659603) (lf 5838659603)) (node (lf 66524279119913) (lf 139654620758136) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568621101266) (lf 120955808694286) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 7852564533)) (node (node (lf 12013854883) (lf 13825064988) (lf 12013854883) (lf 12013854883)) (node (lf 1564857) (lf 124807723646998) (lf 1564857) (lf 1564857)) (node (lf 1144036915530088654) (lf 6936804515414115024916) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3416479))) (node (node (node (lf 122887) (lf 3342673) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 8855473082258443518004) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 1022424880303865918) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 7969930273233320935450) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5301985295) (lf 3408255) (lf 5301985295) (lf 5301985295)) (node (lf 12550840499) (lf 1117019159478976596) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595529) (lf 6936714439023520940044) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 990910678028714046) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 124809469067276) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509769) (lf 999895883829346318) (lf 123709622509769) (lf 123709622509769)) (lf 17114783975)) (node (node (lf 8412526040113556504708) (lf 1117012562409111580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1022425977399590938) (lf 55531042054213) (lf 55531042054213)) (node (lf 811075) (lf 8560145015501272629268) (lf 811075) (lf 811075)) (lf 3227925))) (node (node (node (lf 598057) (lf 3473755) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 119859250413626) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 124809335324742) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 8560118002699601379364) (lf 1941675) (lf 1941675))) (node (node (lf 663569) (lf 1080958476085460999) (lf 663569) (lf 663569)) (node (lf 93091568025198314593337364) (lf 131955757547606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 7969840193544191967244) (lf 6107619411) (lf 6107619411)) (node (lf 8892402629997261095088) (lf 122060556402776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4093878299) (lf 17046757502) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029098) (lf 1022431474152505358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 990906276760911886) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16712114393)) (node (node (lf 3825541157) (lf 1144050653250650140) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 1022435873675477028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 120956614033430) (lf 128108474179749) (lf 128108474179749)) (lf 3211559)))) (node (node (node (node (lf 286731) (lf 3211577) (lf 286731) (lf 286731)) (node (lf 3959775243) (lf 112161863598126) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 1022424879364341808) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 1044939574134423574) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5033271307) (lf 3391851) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 126457528238156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 999877191997177868) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 999902483180912688) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 1008919575289135182) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 9371981942711529554020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 7305577264003856629774) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056419)) (node (node (lf 794653) (lf 1008918473160097820) (lf 794653) (lf 794653)) (node (lf 1564859) (lf 1022435872601735188) (lf 1564859) (lf 1564859)) (node (lf 123710025195727) (lf 8559982885914686996500) (lf 123710025195727) (lf 123710025195727)) (lf 17114718431))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 102266661453876) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 891816086956720188) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 8560081968405024210970) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686381) (lf 1035945568885194836) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192783) (lf 122055186104332) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 990900782289698876) (lf 16175194319) (lf 16175194319))) (node (node (lf 204823) (lf 14362402902) (lf 204823) (lf 204823)) (node (lf 1405189058262794264) (lf 124803965173772) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1777753) (lf 6493947546356924235790) (lf 1777753) (lf 1777753)) (lf 16443547829)) (node (node (lf 55528894308389) (lf 126450682986524) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548465) (lf 15235514390) (lf 1548465) (lf 1548465)) (node (lf 123710025212121) (lf 990893083023835156) (lf 123710025212121) (lf 123710025212121)) (lf 3178761))) (node (node (node (lf 1171591) (lf 3473749) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 131953475846196) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 124809335259198) (lf 44535388921869) (lf 44535388921869)) (node (lf 909411) (lf 999917874867535898) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 3539327) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466531) (lf 16643981396) (lf 1466531) (lf 1466531)) (node (lf 123709085556937) (lf 6789194529629104635916) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 7969930296323065118788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6107127827) (lf 15436144742) (lf 6107127827) (lf 6107127827)) (node (lf 34638710399003) (lf 124804099391502) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 999900281875922958) (lf 136903762043033) (lf 136903762043033)) (lf 2023655)) (node (node (lf 10847144907794660253702) (lf 1144037459110920220) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681115941660810297348) (lf 138003474497562) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 999913476418306068) (lf 1859779) (lf 1859779)) (lf 3162391))) (node (node (node (lf 1384583) (lf 3375457) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 131953878499386) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 124809335406672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 990906278237306916) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 1080959575597105159) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995749) (lf 125358956118106) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 7674701295563557027852) (lf 14430134419) (lf 14430134419)) (lf 974947)) (node (node (lf 1946329101) (lf 11543085084) (lf 1946329101) (lf 1946329101)) (node (lf 9224227823600260169882) (lf 124809469083662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 1044956069359321102) (lf 121510733373595) (lf 121510733373595)) (lf 16712016057)) (node (node (lf 7046897705) (lf 102266124582956) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 1022413883576811558) (lf 118211393151171) (lf 118211393151171)) (node (lf 8707908163813707907236) (lf 122056931065878) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 846777891659677752) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 122059078811670) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 139651667968076) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609439662223) (lf 6493920523659648335884) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 990906279042613296) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840616371656237060) (lf 136347495596039) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16577454247) (lf 139653278580836) (lf 16577454247) (lf 16577454247)) (node (lf 119311441748167) (lf 693632409685639182) (lf 119311441748167) (lf 119311441748167)) (lf 1859763)) (node (node (lf 2617548835) (lf 1117004865827602460) (lf 2617548835) (lf 2617548835)) (node (lf 2089151) (lf 124804904730646) (lf 2089151) (lf 2089151)) (node (lf 122610245099727) (lf 7231862348601457147924) (lf 122610245099727) (lf 122610245099727)) (lf 2089201))) (node (node (node (lf 172037) (lf 3375437) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 12080283700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 1022435875286089788) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 990895282449776666) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8855234388183685070992) (lf 1026943867054456916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901283135817486237712) (lf 6789095450437302304780) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 999917877149237308) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 15033171975) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 1022418279878557708) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332425) (lf 990876589946519566) (lf 53332287332425) (lf 53332287332425)) (lf 8121147495)) (node (node (lf 125905692565667) (lf 1008923970718318620) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570617411) (lf 1022407285701640218) (lf 5570617411) (lf 5570617411)) (node (lf 15101321425) (lf 7674692292762348781588) (lf 15101321425) (lf 15101321425)) (lf 3293449))) (node (node (node (lf 139271) (lf 3473751) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 112162668904506) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386380) (lf 1022425980218163268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 1044957169676255258) (lf 811083) (lf 811083))) (node (node (lf 1187857) (lf 136347495137287) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 990888684440387596) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856689) (lf 8560262135479863541828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073868947) (lf 1144046255204073479) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 1022407284896333838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117012018962432152) (lf 999902480899211278) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 66527500640313)) (node (node (lf 15503581351) (lf 15301640220) (lf 15503581351) (lf 15503581351)) (node (lf 918844288368394372) (lf 1022408385884373028) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 1044956069761974292) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490079))) (node (node (node (lf 1384581) (lf 3375461) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 963882476215369804) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 124809335472216) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 6936768496512700645414) (lf 1663147) (lf 1663147))) (node (node (lf 936845489248256140) (lf 12080685108) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447573) (lf 136354072559706) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369429) (lf 999906878811570188) (lf 48933972369429) (lf 48933972369429)) (lf 811059)) (node (node (lf 221207) (lf 11677319196) (lf 221207) (lf 221207)) (node (lf 33539064438813) (lf 1022401787740766228) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675210) (lf 936830091722407956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1040507)) (node (node (lf 15637749927) (lf 123156845821996) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 1022421580158320678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 855785088431357974) (lf 57731273252903) (lf 57731273252903)) (lf 3440943))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 131952938975276) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 1022418282294476848) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 936852081955274774) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1384601) (lf 3539301) (lf 1384601) (lf 1384601)) (node (lf 131403384938639) (lf 8412697194487219961932) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758518798) (lf 16846143708) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194605) (lf 8560118009296671146032) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 8855473106447699329120) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974708232082422267924) (lf 999917873928011788) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007267)) (node (node (lf 516111) (lf 1116991671687872540) (lf 516111) (lf 516111)) (node (lf 12685058221) (lf 846758100450377748) (lf 12685058221) (lf 12685058221)) (node (lf 123709890977997) (lf 6493947549655459119124) (lf 123709890977997) (lf 123709890977997)) (lf 2056379))) (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 8855473078959908634670) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1022435875017654328) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 14899970070) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 11879702701) (lf 123159127523406) (lf 11879702701) (lf 11879702701)) (node (lf 8781587041621250719886) (lf 7674512144379207122956) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 7674701319752812838968) (lf 7449927759) (lf 7449927759))) (node (node (lf 98966046916740) (lf 1026938371845161046) (lf 98966046916740) (lf 98966046916740)) (node (lf 135252682408102) (lf 139653412798566) (lf 135252682408102) (lf 135252682408102)) (node (lf 135804653068487) (lf 891790796242731022) (lf 135804653068487) (lf 135804653068487)) (lf 8121131093)) (node (node (lf 11476967587) (lf 1026933971449659420) (lf 11476967587) (lf 11476967587)) (node (lf 12819341489) (lf 124806918242326) (lf 12819341489) (lf 12819341489)) (node (lf 1144037465621479638) (lf 7010555462912068419604) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 139654621692128))) (node (node (node (lf 1351813) (lf 3440975) (lf 1351813) (lf 1351813)) (node (lf 103915460059277) (lf 8855464075059188760628) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 124809469460540) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 999903581216161818) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 1117018059967332436) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595533) (lf 999883789067042828) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 990906279982137406) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 15301640197) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 1022431474018287628) (lf 16711622825) (lf 16711622825)) (node (lf 103971162662587912732344344) (lf 7010555459613533536270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16712130791)) (node (node (lf 6641602578041397330052) (lf 1144031961552699420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 1022420479841370138) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 7674701299961603538964) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293453))) (node (node (node (lf 598033) (lf 3359067) (lf 598033) (lf 598033)) (node (lf 8707709976289488437388) (lf 9150548933142830039098) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1044959921273897028) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 8560081973902582349860) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 918828887084204039) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 8855473100950141190230) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609772716176) (lf 999900281741705228) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145137) (lf 8560262142076933308496) (lf 16175145137) (lf 16175145137))) (node (node (lf 119859250946186) (lf 17046683653) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399583387) (lf 1022421578547707918) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558312547387064346) (lf 8560145012202737745934) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 16712130793)) (node (node (lf 3825541159) (lf 16107044892) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1022424878559035428) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 855768595756695574) (lf 130307766132901) (lf 130307766132901)) (lf 3227941)))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 3154485291) (lf 9371756733043346669614) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 1130506872374657072) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 972881979022753814) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 125358016593996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 6493893502061884063756) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 7674692308155511570480) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 13691297868) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 139653010145376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 5682263785514463297550) (lf 48934106587207) (lf 48934106587207)) (lf 2023651)) (node (node (lf 1288063580033433614) (lf 1144016568389681180) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 69823216705583) (lf 1022425976996937748) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832845004) (lf 7969687075554907602964) (lf 14832845004) (lf 14832845004)) (lf 1720444884832141374))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 136351119769646) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 855787289937690684) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 7010555466210603302938) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 3424627) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 136353267253326) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 8559955859918876213260) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 990896384243122236) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256777027746147745798) (lf 1117010364392734806) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119897) (lf 138001326563388) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004270019068102) (lf 122055320322062) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 7852433461)) (node (node (lf 8338730055520019054755) (lf 117653516222492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564849) (lf 124807857881110) (lf 1564849) (lf 1564849)) (node (lf 1843297) (lf 7010591491709087449108) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 188423) (lf 3375445) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9150620987438333214772) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 1022431477373730878) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 990906277566218266) (lf 909421) (lf 909421))) (node (node (lf 113809185431691) (lf 3441023) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148170915) (lf 15435874388) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353743) (lf 7010501415318493364236) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 999917877283455038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3959660571) (lf 15435874309) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 138003608600588) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 7010591488410552565774) (lf 136904298930391) (lf 136904298930391)) (lf 17114783959)) (node (node (lf 8412526040113757855876) (lf 14630469660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 1022431474957811738) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 8560172037099036901396) (lf 811043) (lf 811043)) (lf 3277077))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 123157785346106) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 124809469542470) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 7010609514903689986084) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 11543814188) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 136353804124246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151171) (lf 990895281510252556) (lf 5839151171) (lf 5839151171)) (node (lf 974965) (lf 1044956074325377112) (lf 974965) (lf 974965))) (node (node (lf 15944730714125) (lf 783720896249823260) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1022435872199081998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350227) (lf 990910674807488526) (lf 122610379350227) (lf 122610379350227)) (lf 136905641238745)) (node (node (lf 7046766629) (lf 17046683676) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 124809335046180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 122056125661206) (lf 130307497435301) (lf 130307497435301)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3227961) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 113261375242286) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 1022431476434206768) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 122058944577558) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5033385995) (lf 3457387) (lf 5033385995) (lf 5033385995)) (node (lf 1450033) (lf 9150666036628746534988) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 5682263784414951669772) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676909) (lf 8560136023695180660784) (lf 15906676909) (lf 15906676909))) (node (node (lf 83417800140907063963435012) (lf 13825064965) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416606375) (lf 131956697071716) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419557713690646) (lf 7674512145478718750734) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2056403)) (node (node (lf 794649) (lf 1026932871938015260) (lf 794649) (lf 794649)) (node (lf 12819325103) (lf 124809334915092) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862875) (lf 6493992585651732906004) (lf 140202833862875) (lf 140202833862875)) (lf 17114587327))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 9371783757939645825076) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996995) (lf 936852083230507068) (lf 5167996995) (lf 5167996995)) (node (lf 132506789404901) (lf 6936804518712649908250) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017453136398098436) (lf 3375481) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030833297) (lf 1117010363385823316) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434513) (lf 1044912086343401484) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 990906279847919676) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893719) (lf 14630821978) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 1022401787203895308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348821) (lf 6789095451536813932558) (lf 53332287348821) (lf 53332287348821)) (lf 136355885383860)) (node (node (lf 55528894341157) (lf 131948912214044) (lf 55528894341157) (lf 55528894341157)) (node (lf 1515697) (lf 15235530774) (lf 1515697) (lf 1515697)) (node (lf 15101321437) (lf 999900282278576148) (lf 15101321437) (lf 15101321437)) (lf 3211529))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 136351522422836) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 124809469476926) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007727) (lf 8560262112390119358490) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 98959536390151) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 1144050653250650196) (lf 1466515) (lf 1466515)) (node (lf 132505178579145) (lf 6936768482219049484300) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 990906280384790596) (lf 16175194321) (lf 16175194321))) (node (node (lf 3959644171) (lf 16107044869) (lf 3959644171) (lf 3959644171)) (node (lf 33539064487979) (lf 137998238924814) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570696) (lf 7010609502809062080526) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2023639)) (node (node (lf 11745435815) (lf 1035953265466703900) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115943860034904068) (lf 124809469181978) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 990910675210141716) (lf 1859747) (lf 1859747)) (lf 3211543))) (node (node (node (lf 1646727) (lf 3408225) (lf 1646727) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 136351925076026) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 138003474939984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 999917875538624548) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 11678031918) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 9150621008329054142554) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 990896381021896716) (lf 14698569923) (lf 14698569923)) (lf 974931)) (node (node (lf 4093878293) (lf 1144008871808172060) (lf 4093878293) (lf 4093878293)) (node (lf 1548349) (lf 138003608616974) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 1044957168870948878) (lf 122610245066955) (lf 122610245066955)) (lf 16711884985)) (node (node (lf 11342766245) (lf 9371783753541599313964) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 1022418281623388198) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 846773490995822614) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 9371909855430677545006) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 1022420481854636088) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 120960238354454) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 13825114190) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 6789068428839538032652) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 999913478297354288) (lf 8523751535) (lf 8523751535))) (node (node (lf 99516071190675) (lf 688133) (lf 99516071190675) (lf 99516071190675)) (node (lf 104465954128038) (lf 9150666050922397696102) (lf 104465954128038) (lf 104465954128038)) (node (lf 122610110881991) (lf 792711602964185102) (lf 122610110881991) (lf 122610110881991)) (lf 1728691)) (node (node (lf 2885984291) (lf 13690830876) (lf 2885984291) (lf 2885984291)) (node (lf 17114325167) (lf 137999044263958) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 8560027921910960783380) (lf 140202699612375) (lf 140202699612375)) (lf 2089185))) (node (node (node (lf 303109) (lf 3457357) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107521091) (lf 120958896332860) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899593) (lf 999902481704517658) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3473785) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 1035951066443415636) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 6936669403027247153164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 122060556173372) (lf 17114718415) (lf 17114718415))) (node (node (lf 466969) (lf 15033491552) (lf 466969) (lf 466969)) (node (lf 16711622837) (lf 846753702403866636) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 999883789201260558) (lf 66526963769429) (lf 66526963769429)) (lf 8121147479)) (node (node (lf 125906229436579) (lf 1026938369496236060) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 1022408385213284378) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 7969840197942238478356) (lf 123709890961617) (lf 123709890961617)) (lf 3326217))) (node (node (node (lf 204807) (lf 3490135) (lf 204807) (lf 204807)) (node (lf 8707709976289488486564) (lf 8855364999165921312826) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 1022431477776384068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 6789194542823244169252) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 229381) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286643) (lf 8486529212276024311894) (lf 33538930286643) (lf 33538930286643)) (node (lf 8265082710607389065360) (lf 999895883695128588) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177937) (lf 1044957172494827588) (lf 16175177937) (lf 16175177937))) (node (node (lf 120409073868939) (lf 16643981317) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 1022408384407977998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187843141784) (lf 7674701296663068655630) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 13872496543863466164312)) (node (node (lf 8486285992611741450374) (lf 1080990361923141660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1022413883442593828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1044957169273602068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553))) (node (node (node (lf 1646725) (lf 3391845) (lf 1646725) (lf 1646725)) (node (lf 105015240155279) (lf 1117004865827668044) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523139655) (lf 122060287008856) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023323630321834) (lf 8560081975002093977638) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 12080701492) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 139652607492186) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 990900779068473356) (lf 48933972254741) (lf 48933972254741)) (lf 679987)) (node (node (lf 221199) (lf 98961684070428) (lf 221199) (lf 221199)) (node (lf 33538661785629) (lf 1022407285298987028) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029675162) (lf 972858889278242836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007707)) (node (node (lf 11879653541) (lf 125355869110316) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 1022424878693253158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 936849882931986454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 15637881001) (lf 136350985551916) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 846773493613166640) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 120958896013334) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646745) (lf 3359079) (lf 1646745) (lf 1646745)) (node (lf 131404458745999) (lf 8486529206778466173004) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920480632667160590) (lf 127558584336488) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693645) (lf 7010609521500759752752) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 126458870415456) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 122060555780108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2007251)) (node (node (lf 1812127759) (lf 12080021532) (lf 1812127759) (lf 1812127759)) (node (lf 103916332548268) (lf 1022420479438716948) (lf 103916332548268) (lf 103916332548268)) (node (lf 123160135155916) (lf 6789095454835348815892) (lf 123160135155916) (lf 123160135155916)) (lf 2089087))) (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 126455514972206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 124809335210040) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 127558247841814) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3506545) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849709) (lf 125358150811726) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125297806) (lf 7969660049559096819724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 990906279579484216) (lf 7449927727) (lf 7449927727))) (node (node (lf 98966248267908) (lf 1035945571099918422) (lf 98966248267908) (lf 98966248267908)) (node (lf 135252682358950) (lf 136355548954736) (lf 135252682358950) (lf 135252682358950)) (node (lf 9076798002144061571270) (lf 936826793187524622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121131061)) (node (node (lf 12013838499) (lf 1080977167783411740) (lf 12013838499) (lf 12013838499)) (node (lf 1564861) (lf 103360737280022) (lf 1564861) (lf 1564861)) (node (lf 1144037465621479630) (lf 990888684977258516) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162371))) (node (node (node (lf 1613957) (lf 3457359) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 9150611980239078457396) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 1044938474623098940) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 8560145018799807512602) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3154255887) (lf 3359103) (lf 3154255887) (lf 3154255887)) (node (lf 11289668610479358230546) (lf 15301640276) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 114912858316945) (lf 8559982881516640485388) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 999913479236878398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14564139161) (lf 15301910628) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 1022435872064864268) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 7674638246268285353998) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16712130775)) (node (node (lf 8412490009117514285188) (lf 1026940568519524380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1130507970409906202) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 990896381558767636) (lf 827491) (lf 827491)) (lf 3178773))) (node (node (node (lf 335897) (lf 3391835) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 130306960662733) (lf 1022431477910601798) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056429) (lf 7010591500505180471332) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 1026915279751708679) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 9150621006130030886998) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 7010609501709550452748) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 122060556337232) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1946378261) (lf 17046741118) (lf 1946378261) (lf 1946378261)) (node (lf 105015911276699) (lf 1022424877082640398) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558312547386998810) (lf 999906878945787918) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 136905775456473)) (node (node (lf 7046766631) (lf 1144046255204073500) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 1022425978070679588) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705812644037) (lf 936833390257324054) (lf 134705812644037) (lf 134705812644037)) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 8043618181331607306286) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 1022421580829409328) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 120959030247446) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 8855473095452583051340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606508239) (lf 7674485122781442850828) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175177933) (lf 7969840213335401267248) (lf 16175177933) (lf 16175177933))) (node (node (lf 945853788618653843) (lf 13691314252) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002839869819446395028) (lf 9150621013826612281444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 6493920524759159963662) (lf 48934106488855) (lf 48934106488855)) (lf 2023635)) (node (node (lf 237593) (lf 927853678659469340) (lf 237593) (lf 237593)) (node (lf 8523341883) (lf 1022431474555158548) (lf 8523341883) (lf 8523341883)) (node (lf 15034196172) (lf 990876590349172756) (lf 15034196172) (lf 15034196172)) (lf 1720444884832075838))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 9372062977818008420398) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 882808887701962812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 990888685379911706) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686313) (lf 139651802185806) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 693631310174011404) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 999903583497863228) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 14362001413) (lf 1253401) (lf 1253401)) (node (lf 1405154423310975000) (lf 1022395190134030348) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1108007568621101254) (lf 1044913185855029262) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 16712114405)) (node (node (lf 1351717) (lf 123151745450012) (lf 1351717) (lf 1351717)) (node (lf 12685090993) (lf 124808529051670) (lf 12685090993) (lf 12685090993)) (node (lf 6510288977) (lf 7674674278363839266836) (lf 6510288977) (lf 6510288977)) (lf 3547567))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 130304812916909) (lf 126455917625396) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 972881979761164350) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 999913476820959258) (lf 893003) (lf 893003))) (node (node (lf 113811198713999) (lf 3473791) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170899) (lf 1117024657037197396) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 7231862344203410636812) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488242360368) (lf 8560262132181328658494) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6107144219) (lf 15436128358) (lf 6107144219) (lf 6107144219)) (node (lf 16711622809) (lf 1044959917515800588) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 7305739393590442262542) (lf 123709622509721) (lf 123709622509721)) (lf 2089207)) (node (node (lf 1368103) (lf 1080987063388209180) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 1022435873004388378) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 990900779605344276) (lf 1876195) (lf 1876195)) (lf 3293461))) (node (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 125356808634426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 1044959921408114758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 999902482375606308) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 11543830572) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 139652339056726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698602707) (lf 999902480764993548) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 1044957173837004888) (lf 958547) (lf 958547))) (node (node (lf 33537051025429) (lf 810742494416699420) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 124809334865934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350171) (lf 999917874062229518) (lf 122610379350171) (lf 122610379350171)) (lf 136905641238713)) (node (node (lf 3825606697) (lf 95669054717996) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768159698950) (lf 124809469263908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041039229124) (lf 1044919782924828694) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375405)))) (node (node (node (node (lf 286739) (lf 3277113) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 11677630510) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 124809335144496) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 936857579513495574) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722763) (lf 3506539) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 131955086458956) (lf 62125695688749) (lf 62125695688749)) (node (lf 113813078204559) (lf 6051198665889813790732) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906480301) (lf 999903582692556848) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 13825515598) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308711) (lf 136354743648356) (lf 12819308711) (lf 12819308711)) (node (lf 12618104419007622332438) (lf 990873291411587086) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056371)) (node (node (lf 794641) (lf 1035940071326973980) (lf 794641) (lf 794641)) (node (lf 17114325179) (lf 124809469132820) (lf 17114325179) (lf 17114325179)) (node (lf 123710025162959) (lf 6936714443421567451156) (lf 123710025162959) (lf 123710025162959)) (lf 9408965512754617893054))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 112162266251316) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107537483) (lf 1022431477239513148) (lf 6107537483) (lf 6107537483)) (node (lf 136904835916005) (lf 7010609509406131847194) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552835723) (lf 3408249) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686377) (lf 14362001492) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 6125012663782550487052) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 999913479102660668) (lf 17114718439) (lf 17114718439))) (node (node (lf 204821) (lf 15033171973) (lf 204821) (lf 204821)) (node (lf 1515701) (lf 1022407284762116108) (lf 1515701) (lf 1515701)) (node (lf 66526426882133) (lf 6936669404126758780942) (lf 66526426882133) (lf 66526426882133)) (lf 2023543)) (node (node (lf 88253503491431971867082756) (lf 136347495596060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 104466222612656) (lf 16846143510) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025179345) (lf 8560117993903508357140) (lf 123710025179345) (lf 123710025179345)) (lf 3227913))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 9372062981116543303732) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 138003609010238) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 122060555894810) (lf 909387) (lf 909387))) (node (node (lf 927837190414786694) (lf 125351036682247) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824099) (lf 17046683732) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556881) (lf 7010555458514021908492) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194289) (lf 8560226106682844512324) (lf 16175194289) (lf 16175194289))) (node (node (lf 6107127819) (lf 16107217008) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550665770) (lf 1022401787338113038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 7674692289463813898254) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2039929)) (node (node (lf 11745419427) (lf 1080989262411497500) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 138003608715290) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 999917874464882708) (lf 1876069) (lf 1876069)) (lf 3277079))) (node (node (node (lf 1187973) (lf 3490145) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 9372062984415078187066) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 124809469624400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 1044957170347343908) (lf 1859755) (lf 1859755))) (node (node (lf 14026940557) (lf 11677319175) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 126458467762266) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 999903580276637708) (lf 14698569875) (lf 14698569875)) (lf 974899)) (node (node (lf 4093878285) (lf 918829986595848220) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504365) (lf 1044959917650018318) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 828743699054903316) (lf 122610245066907) (lf 122610245066907)) (lf 136904835801273)) (node (node (lf 11879653543) (lf 117659287601196) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 846767996055027750) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 855780690384781334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 1022424879901212728) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 122059749982230) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 8265105228598277226574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131406606491791) (lf 6936642381429482881036) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211023) (lf 990910677089189936) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 1089620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974287270054) (lf 131956831289446) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804653084887) (lf 828740400520019982) (lf 135804653084887) (lf 135804653084887)) (lf 9224480056518695862450)) (node (node (lf 3422855203) (lf 1144026463994478620) (lf 3422855203) (lf 3422855203)) (node (lf 12819325103) (lf 124805575901206) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612367) (lf 990883187419037716) (lf 140202699612367) (lf 140202699612367)) (lf 2040049))) (node (node (node (lf 565253) (lf 3490125) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 119858847760436) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 124809335242812) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 7674701303260138422298) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 15033172052) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 7674539165976971395084) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 1044956072446328892) (lf 17114718383) (lf 17114718383))) (node (node (lf 729113) (lf 1035953267681312868) (lf 729113) (lf 729113)) (node (lf 1515689) (lf 1022420478901846028) (lf 1515689) (lf 1515689)) (node (lf 66526426865737) (lf 8559982882616152113166) (lf 66526426865737) (lf 66526426865737)) (lf 8523800679)) (node (node (lf 99517413531813) (lf 1035945568885194780) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 1022413882771505178) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 990895282047123476) (lf 15101305049) (lf 15101305049)) (lf 3195149))) (node (node (node (lf 335879) (lf 3227993) (lf 335879) (lf 335879)) (node (lf 8707655931444491223180) (lf 113262180548666) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 1022435875822960708) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 6936768495413189017636) (lf 614443) (lf 614443))) (node (node (lf 139279) (lf 1089564) (lf 139279) (lf 139279)) (node (lf 31339638579221) (lf 8855464093750886432854) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 6936804511016068513804) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177905) (lf 999917877820325958) (lf 16175177905) (lf 16175177905))) (node (node (lf 102264984453258) (lf 16644087928) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 1022413881966198798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454455960) (lf 7969849201842958352398) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 13872496543863466164280)) (node (node (lf 1384489) (lf 1117019159478976540) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 1022418281489170468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678058756990325784612) (lf 792718200033984534) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3244321))) (node (node (node (lf 1253521) (lf 3424613) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 13690896460) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 124809469689944) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 8560118003799113007142) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 1080966172666970119) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8486529217773582450784) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 990906276626694156) (lf 64327403610133) (lf 64327403610133)) (lf 111830139851395718072385586)) (node (node (lf 516123) (lf 1026919677798285340) (lf 516123) (lf 516123)) (node (lf 12685107381) (lf 1022408384810631188) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 120956211347476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007675)) (node (node (lf 12416524453) (lf 8855473077860397006892) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 1022431475763118118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 972878680487821334) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522863))))) (node (node (node (node (node (lf 90119) (lf 3326257) (lf 90119) (lf 90119)) (node (lf 8560118009301034123428) (lf 139649520484396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 1022420481317765168) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 122058407641110) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1646761) (lf 3408231) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 8855464088253328293964) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 127558584352872) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693613) (lf 7231970450385677025328) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 1026932871938015239) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 131956428636256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486509076) (lf 1044956069225103372) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2007219)) (node (node (lf 4228079639) (lf 1144013269854748700) (lf 4228079639) (lf 4228079639)) (node (lf 1564735) (lf 855765299705135124) (lf 1564735) (lf 1564735)) (node (lf 15034196186) (lf 6936669407425293664276) (lf 15034196186) (lf 15034196186)) (lf 1720444884832141422))) (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 9150666020136072118318) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 124809469427768) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 8560036932408750424090) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 126457662455886) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 990873291277369356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 122060556140600) (lf 8523735119) (lf 8523735119))) (node (node (lf 5838675991) (lf 1080981565829988359) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 972855590743359502) (lf 999917878962176198) (lf 999917878962176198)) (lf 7852564565)) (node (node (lf 11476983971) (lf 1117005965339246620) (lf 11476983971) (lf 11476983971)) (node (lf 12819308721) (lf 124807186710550) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621446862) (lf 999895884231999508) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 125356405981236) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 1044959920737026108) (lf 14698537163) (lf 14698537163)) (node (lf 9150666052579047833768) (lf 999907979262738458) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301739535) (lf 3383707) (lf 5301739535) (lf 5301739535)) (node (lf 1482931) (lf 1080990361923141716) (lf 1482931) (lf 1482931)) (node (lf 123709085573321) (lf 6493992581253686394892) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 8560226103384309628990) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118759605084308) (lf 15301640199) (lf 118759605084308) (lf 118759605084308)) (node (lf 16711622837) (lf 124809334849548) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 990888684574605326) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2040055)) (node (node (lf 8412526037914533249156) (lf 1080983764853276700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042021443) (lf 1022424877887946778) (lf 55531042021443) (lf 55531042021443)) (node (lf 843875) (lf 999903580813508628) (lf 843875) (lf 843875)) (lf 3195157))) (node (node (node (lf 598041) (lf 3440987) (lf 598041) (lf 598041)) (node (lf 26941189349391) (lf 9371909862027747311674) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301325) (lf 1022435875957178438) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 7969822192339821985828) (lf 1941707) (lf 1941707))) (node (node (lf 401425) (lf 1035922479140667399) (lf 401425) (lf 401425)) (node (lf 33538661720085) (lf 126458199326806) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 7674692288364302270476) (lf 6107603027) (lf 6107603027)) (node (lf 16174948529) (lf 1044956073788506192) (lf 16174948529) (lf 16174948529))) (node (node (lf 1946378253) (lf 17046683655) (lf 1946378253) (lf 1946378253)) (node (lf 105015911211163) (lf 1022425976594284558) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 999907978457432078) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16712114409)) (node (node (lf 3288670245) (lf 16643981340) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 1022431475628900388) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 972862187813158934) (lf 134705812644005) (lf 134705812644005)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3178809) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 102266258800686) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 882802290632196144) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 122058541875222) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812045835) (lf 3359083) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 9150621000632472748108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945487) (lf 990869992742436876) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177901) (lf 990895283926171696) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 963883579015348302) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 126459138850916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788998) (lf 7010429358823966933006) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2023603)) (node (node (lf 237585) (lf 112155823800348) (lf 237585) (lf 237585)) (node (lf 8523341871) (lf 972858890016981012) (lf 8523341871) (lf 8523341871)) (node (lf 123710025195735) (lf 999883789603913748) (lf 123710025195735) (lf 123710025195735)) (lf 14093884496544902529086))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1022424880169648188) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 999895884634652698) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 1026938369496236116) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434573) (lf 120955674476556) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 990899682778054716) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910037) (lf 14362386518) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1022398488668962828) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108007568553951430) (lf 6051225688587089690638) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712114357)) (node (node (lf 29140078338083) (lf 125351037141020) (lf 29140078338083) (lf 29140078338083)) (node (lf 1548473) (lf 124809065988118) (lf 1548473) (lf 1548473)) (node (lf 193520556769360) (lf 7969822183543728963604) (lf 193520556769360) (lf 193520556769360)) (lf 3383707))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 9150666023434607001652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1022435875420307518) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 990910675612794906) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3506559) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1532083) (lf 16107044948) (lf 1532083) (lf 1532083)) (node (lf 132505178595473) (lf 999889286625263628) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 122060556189758) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1022398488803180558) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 7674674275065304383502) (lf 136903762043081) (lf 136903762043081)) (lf 16577781975)) (node (node (lf 10847144904496058220550) (lf 15033171996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 124809334964250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 990906277163565076) (lf 1892579) (lf 1892579)) (lf 3326229))) (node (node (node (lf 1253511) (lf 3318163) (lf 1253511) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 126456320278586) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8117504253868195217548) (lf 1022435876628267088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 999903581887250468) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 1144008871808172039) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 123159932829786) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 8560136003903971360780) (lf 14430134467) (lf 14430134467)) (lf 958515)) (node (node (lf 33537051025421) (lf 927836086473162780) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224218816401005428890) (lf 138003474399246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439131) (lf 122060555796494) (lf 121510733439131) (lf 121510733439131)) (lf 16712016089)) (node (node (lf 7046832169) (lf 98967589650476) (lf 7046832169) (lf 7046832169)) (node (lf 118211393167559) (lf 1044959919126413348) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229092) (lf 122056796831766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440941)))) (node (node (node (node (lf 548883) (lf 3309881) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 1144009971320127534) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 1044959919931719728) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 972886377069330454) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 3539307) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 136353133035596) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609439694991) (lf 6124985642184786214924) (lf 122609439694991) (lf 122609439694991)) (node (lf 1080994217999302828) (lf 7969876242132420296752) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 83418980840614172431630340) (lf 13825531982) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577405095) (lf 9372063007504822370404) (lf 16577405095) (lf 16577405095)) (node (lf 122610110882003) (lf 999880490666328078) (lf 122610110882003) (lf 122610110882003)) (lf 1859795)) (node (node (lf 1297089471120080912) (lf 1080976068271767580) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1564847) (lf 1044959918052671508) (lf 1564847) (lf 1564847)) (node (lf 140202833862871) (lf 7010501419716539875348) (lf 140202833862871) (lf 140202833862871)) (lf 2089209))) (node (node (node (lf 106501) (lf 3342663) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 113261777895476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996939) (lf 972880880249536572) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803303) (lf 7969840201240773361690) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 14630469716) (lf 16174686353) (lf 16174686353)) (node (lf 101553310987325458780586000) (lf 6493947545257412608012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 990910677894496316) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 15033475168) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 1022413881831981068) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 7010456380421731205134) (lf 66526963769431) (lf 66526963769431)) (lf 8523817079)) (node (node (lf 99517413499043) (lf 688156) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 127558583386134) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 7010609506107596963860) (lf 15101321433) (lf 15101321433)) (lf 3260681))) (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 130304812884109) (lf 139650057355316) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386436) (lf 1044959920871243838) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909355) (lf 1044956070164627482) (lf 909355) (lf 909355))) (node (node (lf 927837190347636870) (lf 131948911755271) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824083) (lf 119861129461846) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579089) (lf 7674638245168773726220) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 999917877686108228) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6107389979) (lf 16107044871) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1130488178395004942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570648) (lf 990895281644470286) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 66528440164409)) (node (node (lf 15503515811) (lf 1117018059967332380) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 1044959918455324698) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 122060555845652) (lf 57731139018789) (lf 57731139018789)) (lf 3326231))) (node (node (node (lf 1253509) (lf 3514795) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 139650460008506) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 1044959922079203408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 6789194543922755797030) (lf 2056363) (lf 2056363))) (node (node (lf 14027202705) (lf 11678048302) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 131956025983066) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 8560145011103226118156) (lf 48933972369477) (lf 48933972369477)) (lf 811091)) (node (node (lf 33537050976269) (lf 1008901980485435420) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 124804502044692) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245001371) (lf 855765297221779476) (lf 122610245001371) (lf 122610245001371)) (lf 9187586568371679461560)) (node (node (lf 12416524455) (lf 119858310889516) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 1022420480646676518) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 122057602236438) (lf 1892455) (lf 1892455)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 1022425979412856888) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 1044949469739221014) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 117661569302606) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125297862) (lf 7010429357724455305228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 999917876343930928) (lf 7584210991) (lf 7584210991))) (node (node (lf 83572884127876) (lf 688135) (lf 83572884127876) (lf 83572884127876)) (node (lf 135252682408114) (lf 136354877866086) (lf 135252682408114) (lf 135252682408114)) (node (lf 135804250415303) (lf 846754799297937422) (lf 135804250415303) (lf 135804250415303)) (lf 2007157)) (node (node (lf 3422871587) (lf 963883575726948380) (lf 3422871587) (lf 3422871587)) (node (lf 17114325179) (lf 124805710135318) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579599) (lf 6789194534027151147028) (lf 140202699579599) (lf 140202699579599)) (lf 2040033))) (node (node (node (lf 1155205) (lf 3359055) (lf 1155205) (lf 1155205)) (node (lf 103915460059301) (lf 123157382692916) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 138003474776124) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579048063176) (lf 7969849208440028119066) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187619) (lf 1035953265466703956) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 7969687071156861091852) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040714415) (lf 1044957171957956668) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 1080989262411497479) (lf 5973155865) (lf 5973155865)) (node (lf 1515673) (lf 1022424876948422668) (lf 1515673) (lf 1515673)) (node (lf 66526426865689) (lf 7305649321597894688782) (lf 66526426865689) (lf 66526426865689)) (lf 8523800663)) (node (node (lf 125905692598437) (lf 1117010363385823260) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 1022418280818081818) (lf 13624729795) (lf 13624729795)) (node (lf 15101305041) (lf 999902481301864468) (lf 15101305041) (lf 15101305041)) (lf 3244301))) (node (node (node (lf 598023) (lf 3277145) (lf 598023) (lf 598023)) (node (lf 8707709976289488486540) (lf 12482936890) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 124809335308356) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 7010555471708161441828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 229383) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 9150611998930776129622) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906966672) (lf 7010591487311040937996) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 990910679236673616) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119857170497674) (lf 16643981319) (lf 119857170497674) (lf 119857170497674)) (node (lf 105016045559963) (lf 1022418280012775438) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 990896381156114446) (lf 1794139) (lf 1794139)) (lf 13872496543863466033208)) (node (node (lf 2751782949) (lf 15435874332) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 1022420480512458788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 828746997589819414) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 105015105904783) (lf 9150548943038434689100) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920481182758551622) (lf 1044959922616074328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 990895283255083046) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 12482723845) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 8855464099248444571744) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623812) (lf 999913475881435148) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023669)) (node (node (lf 188431) (lf 1035926877187244060) (lf 188431) (lf 188431)) (node (lf 12685107373) (lf 1022413882368851988) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 122055722975252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089211)) (node (node (lf 15637749925) (lf 9150620983040286703660) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 124809335062566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 122058139172886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p29941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409e10e839d051940963bd877d14d1408e34381b3046d40863bd877915f5407e2e98675038e097280ec5c50b8e2c3a6e2c431095a1202573c73d0e7e2b9a679ccf302e2371280dc16502e2330280cc6b1087a129280bc5510a4d40566eb81711a09404e77c8878a0230ac4131500f8562085c12e47f191461fc2785c4391df537261078f0a9997010401f804319952116451884499ef37240b88cf6997705940b88cba9997365c0b88ccaa01b00fc02182a504260972805c17111b9400e397804100860b1c801500983be3002800d00100d5401e0359001016540161a0888987220c722f6c5cd0bd9210e44488b9108518e6167831c8bdb1cb431c85ec90ff228c43f500386820c327f9c6a10bf51ed645887b500d53fc625d8ff100d52e6e0358ff303692d5e188832084ef09dc0ed4b5397362d5c0bc8b52973705fc0bd8b9a8fa322fc3e848a9918622a437e47c791821f1a800c7bd0f653ffe3ee81969ffb04ec7ba4813902620027fdc729115722e445586fc9ff31d0428788590bf51ef646087bc9fef014c1904ff5909614027f9c7e10f651ede03587b710bd3fc67f887b490bb21747f8c8b1108d1f8e45887e29fdf07341904163828a02220b0c163005205827f6c2a510c71acc146456986b2218c2b44feb89da0f041fc4fe99fae15fc33d84f509e6086410a803490c7208c413886c8f531ea443148579172215a7f3c82710453f9615182889117228c44547898ef21e2437a83549fc71b2414982889fc313a42b14fdf8efa055c2b24fdd9f2619ea41fc8c7107d3dee2e38f7a9fb71cf435087869fb303bc0684fd78ce61c5c2bf4fd5843a3e427e9c3e70bf53f460b98dc48cdb0b3c3364fcf8986128a7e6c43d08d93bde3c18ef506de3bdc16a82d71f453f2e3db806a9deb1e0c33c822104463bd2409c8b11025205e43788169f9318243224fc78d361e1a449c8930cbd3f163478fad888e3eb27e1c6b305113e7e3c1871b05aa0b5c7cf85809f8313cc01a4fbf8f0615ec38d83709f7b12bc3654fbb8f0608741c9836c9f73087433d4fb7918e218a798c78302b611347988fb68f1b1de43c64fb78f06088c0ad836e9f6b0fdc7784fb38d4e1e327d8c6b11ea521d60648d608f571eac43a4f098f063c227b9c06b1ee60cca77fc5330a21155e3c18efe8aa7154c04285569f5f1e0c1cf86408a5b1e0c1cf87948a4f14b438685269f5b1ac433d44458892111401a4fab8ef21cf435087888bff171c2ff4fa98b9e1adc1fb874f0c2d3e9e0fc81f30bdd223e2e785d303b51ebe3d7888f0cbd1fce41e88770fe521ae3d5886a9f4b230c4324fa3889a3e7a7d0c0a502b23e7e22580349f3b085c78bc783059e3c5a7cdc443087e00d27ccc78709bf137c4324f978062057a7cacf8711953e4e2e885d300693e461c88783059e0dc27c7c73f0f0d20ee451883a88b31a0c2578431015611627c6cef911351fde3418f850d921fdc463889a9f171a547a94f898d3623163bc87888ffb1ebc46287868f5b1eb43fe4f87917222227c2c20b052a09b27bdc3e70bfd216644588a310b11e3e3c78f7b04d93e0e32f88691146224a336c6710cda3c5a7c0c2b104b5099e327865d0d96099c2404f7f89ca143a3c3c7790f0d1fee45187fa9efb1de4107838b04e61e3c7bdc7fb114623327bcc7471eef0d043bb4f75866201ac7b9c8150f6f22643db4f7185a60c7a7b7c3bb07f50c4602181f30342071a183c3070e0e0c4205cc03f049602e27b6c4ed0af53dae08381050e393da616483689ecf0b1c18f411d80820b1c169811c9ecb010439781249de31d447784f638e1e1c6c2924f618a2e147438e4f5f8b9e182c33d4f5d8e620c2a7adc1a103893d6618583070e5e1cc40ff86449eaf01541df843d07f13d560298213042a076a777c1f503e6096a249c4931dde0ffc1fe8489077611b2777c419083611b2249c4931ddd3d4e3c182170cf53d4602981f701113d3e081811c9e9b07b41964f4b82ba057c1b385770cf53d26081814102393d1e3c0883301763d1610986950a47110433d45218a46148438e4f43883612242704f418dc2138a79fc055083e022279ec25110653cee41980bb0d2a096a419c03f01711f8646087e08003004c003800100d60fa43d8834d917e20ca1a5c34b069a0222789c7810b223c4a79cc779071a3c84786878e9e6f01f42aa4895907a197c3d588949e6b1394299850e9dfb13b43c08efd0b02112c1fd4819918e2062799cf190b5d1ea6463887089bf1ea446444d989b2020426f4f318e361602779cef30b013cbe3c1821706fe0db2796c77907161aa4107878d1e1a0d62783c5c50e521a1c7834f2b85920c3a794c5330b5d3c9e2e685ec9e4b1d4c38e4f238f0211042bf4f218ef20e340a58379041a0d6278fc34706153c760ab835c9e370b3c38e4f199df221c278bc39106d13c563c084ed0b323c4e22385789e231e042768599088e1602787c783059e0da2786c8c91037230c40d4f0b857a0d52784c2cf043a0da2783c1b30bbd3c1625685ae9e0710943234f0182ae083c2b186fb06b93bfe167836a9dfb111c276858091231de4354820b0f12197c46488c311213bee3bd84e70ac13be646388c49def15fc38d836e9deb15fc779c4f309ea00d2778c5cf0d72076430b4eef877e1002320c74d0f2918fe31f80870c81) (ReplayFast.packedGroup 6 0x161a872c14d21c7139c2b150e18796177a86fc3610e391eb626f85648cbf1eb432f50578e62415a86ec4c121b710f4849c6b7212543663988f26a1af19642b050d5812a00d2855c6bd2155288e3548a22a1870e4c86150d3829a278a868c5350a21433e29a84fea19b07042f750cb84460db2864c6190c21431e0ab835d0cba3f7a862c20b0f5d430e10e8f6884e303243558270a18305e40be8e0aa17f021c041855c9dff139477f4f1f8e5e3c7a85ec67904bd42ee21c80c90d56120285cca5106ee29c285bc69103893f76528837b14050d9e0ad815906ce3f72409c32d10260a7a85ac07d09c542ce0a58356a1630b2418550af86be0582856c3ab0f293886710817f1ad942ae1cd8794a153139483a50a78d4e3ecc0c18dc4a14b1f1c3d850a38382428634985f4a13f1a441ee509d8d7e19ea84dc21706d10b76427886f1156140416e875ea133027c06b5097842e3da284ac099106540b6220902ca1270fdc24f4f6986fa3da2848c39320bd423e786878aa11b3be42b086550f0d422e30c83e30c1d42264358562a10f1864298875aa10b06940e1508381e20a32840c3bb07f141fe0bc8510a0fb185c30781f90c9141ee40483ce87df0fbc2a48526a0f33b8422a8d02a0ef0f34412806aa0eb14d428750739de6128a838c8b90eb641be42a88b2a0db1a441eb8f26a0d71de41c682bd118a22a44645069864e0c22802c3cb2009419e04e80cea0cb1c8430e875ca0c708143234805900a1eca830c1410241417e10e8368a0bb027406b505b9ed6048214ec7b3100a0a7282cc61d1fc31a147f05005a00a3bea82bc1c1061141560f881e31159414e09587d10f4d414604e8fd8a09f0274068504d898210f424f504b85520a9c0445049857a0d72823c5d9208b13fc4298880a08703c406a503b8a7616ba816c5830af1407e0f68f74a02307ec0e5500f8406190a803c2af055a0222802c4ff109e219a7fcc7230a761d6a7f9c7b3100a0a7a7f4c58f09da15e27f0c3cb0bb13f4e29b875a9f0b083c1ae4f7d81de0352250c66f09413d1e1dd83fc8253049c09487a50f4d3cee29a875a9df710d477d4f1d806e401a780c7811fd115a63be856884cf1aac133478f8ef21e3a77ec3891e013bce028903a9b93173480f48c78b8e3fe23fbc2950fed230e3c08ef2918300fc7a348bf807e3cea45cc7411fa522de3548f7c8927015424948b180aa3bf2457c77d1e3922b62e3902c914f05cc65d48a38efa3722450c5c71fe522663479010912f1a3c807427780a609da449c2cf200922163bc8fe090f71a7c7c243598efa0d622ecc5c50bb1044e01c81128bf7171c2fd41b5807606d21e7c03d079d0f3601e83cc87a300f41e840b1806e02c2056c037015902be01b80ae816700dc059412b809604aa08bc039022d073e02681ce823300e408c43d3807a0f4a0e8c04d03a1045601c811487d7013c1f543e9809e0fa21f6c04f07d91e2e3bc878a8bfb171c2fe484d9186213243bc8c310f51ee646387b890ab231c4424835918e2152416c89910591f0644c87c0900722644014827913220d2162c8b10589006645880188f9322c43e447f5904e1fd242dc87710b5214e43b8852907b21dc41e47d990ee1f62446c8a3112521f645188a090df22e445b480d91722032427c8b9109d20c645c887c904b20944184861904a2182424c825109120de4128836905721bc446480590de20123f5c86f0fd51f9643787e49013230441547a5917e1e923f3c8bf0fcd1bf645786fc8f7722b437e47b9914e1bf232fc8970cbd0b1640482c480d71eec03547b38f7201aa3d8c7b300d51e9e3d8806a80331e9c00c48239046209c820c8d1118940fe1c6815706ae1bec3bc83590cba1bd432b88c510cb232446188650acd3ece3bc8fb286ab1df41aa435d8efa0d721abc77d06ad0d6e3be835a8acb1dec2b245618ef615822b1c77b0ac5159e3bd85668bb717142ed45dd8b8a17722efc5c50bbd0efe02a83bea05301448144fd980a23f6280cc4c320313fae02a8fea9fdb084c7f640b981e602e27d3c5cd1f4d3dbe02a8f6ea07b1a9c7c74f6d8f023db27b4c7831ed13d6e0f98f5a9e9301047a44f4f80823d3a0edc05303b50ff602a83fc8803015420043fb80aa0fea1fcc05507f10ffe02a83fe8f2b1dfc3ca46418efe19020e2c043038915f63c0857c8af71e042bd43718f060dc22c0c7810b0115e63c085788aff1e042bf40bf807e02fa05dc03f017506ae2e981aa878717441e141238082048a08fc041023d034e02880d281af014406b46178b9e185a06ac05101a9033e02880ce81a3014406840bd807e02f2060c03f018104860208120824b010409245ef8b9a17ba2f9c5cd0be518562e786148c27173c30946118b9e1842307c5cf0c1d070e02181c28397010c0e541c78086071a0e4c04303910f6e02283da87b301141ec43df808a0f7a1eec04507b90f8602283e086d31e0c1b4436b8f060daa1b6c78306d90dbe3c1836e8be317342f845f58b9a17d2815c051205517b634585eca01b1a3c8064fd78f023f5a447c053111d1e963d28018a077033c04f9039814219ea81bc56d02c140d61fe85d107821c72817c71d021a40ba819c6750446088438e903189de13c401a502f8cea19cc0538f92a05b1a842fe502b81e2121c81443bf877e0fea814c0a101a1)) (q (ReplayFast.packedGroup 6 0x16b463c525f8b9a174c0ff81c6a08f1a141e59046a4bb123c8b5525b89d2158a92cc5cd0ba20f726e4c07500fe03d407b8dc8905720ac3d952578b9e174428d83fca4ab117c21083da9fef1c2c38c8ff6a4830104920525397de2e5c1728c2893c317342e789d713c2186c4ee525182820492103c1d3040d493e2e685cf130225fc30d897ca49b108407a846309c5492e5a38171172548fe91f8776a32b03d48ca4805900a0a6a924c3110511491e07a84daa48b07f40e3524398d631f42868bb2a483040c04b8f92a47f17342e7923d810a020c321523b8872159291cc4290dca03dc27052378d361cdc46250cd8e6243327e4c41f1f911ede3db8542a46b1ecc40b8f4ca4671984334828ca4630c44914922f8d263c9a7e4c1f91f9125063ac85d7128148b61dd83dca457111c25252298342070a913c0f3106548961678751063d488e0e3831103fe1842910c2d504420da290fc5f503fe3c9a90ec69504c1486e0a18f4ea3831c848e050fb8e8643ec38e4e6d99da39b41178e90a4331b9c1da4fc18cf208847e08578a42f11042c1857c9f3f1c6c7cf52158cf2088411188c2a3bb0f2c8ee521384123c5a3fec7fd116548462208578a41f22cc3af48b98b8e22e281dc71b0ad615d477a83708f531ea481d520d8bf61d6c1f185310a49482e2cd8794a413479436350718d3a171c3109070a40f1aec320452d8d7614b27cfc581089a3e7a902c4ed0a49480e0db91c2a4030fdc3a78524a3ff15d477b4fff8f6a3ffa8fec7471e3547ee311875aa3f3075c01a51f7878a176278dc7831e3547d6465886f0eb547ce10b837f1e2d47c639881c123df0e0c18451ed8b1e40b28f5c7bf0159038e071829b015a1ef43ff51bfa37e1d6a8f4c75b20de17ea8f3c2cd1ed60c3a8f2c86f113d478e3ac84fe8f7722343dd51e1a28623128efc87f10d147762ec845723b720f444051d9884a0f6a8ebc6350eed47561f3903d119a211423f51d38d361a0425a86c6a3a308341aa496b841a25aa8e7c7510e39473634d87370c4646cc46251cb84b6098415780ba9f9b13047e651c983fe190a834c8cd119621fc43785db0eba06b483451c78e1e0c228ddd1bb119947162c78524a3870b2479583090282047a44ec8771139454e8a988caa383188c2ec51bf90ee22d28dec26304be06dc10c8034a37721f436451b98e1a1dda8dbc74706763d9a8dacf8d0f0d433634990cca3673e34363476b89b2138c07884a88ecb1dac3b2871ca36300bc0149146a35f0b940da512f87fa0fe47ab912ea35b02540768833017645ac06791ab887a1afc87451a98d720a228d3c15d2186033a08bc4fb01fa045a23bc6610cde11c2237c4770cce11ba8d2c113065a468e40b87cca34300dc07287a68a3f181428f83fca33f038401b804b01fa1ec43e387d68da310a427186d70da219ea3ebc171022906c60d883d0894f20dc3eb44a18942129a8cec04f009638628cdc6b50f294666041855aa32f01f42ad519588ce138a8c9c0f509c14646330866f08e543a634a90e8a31f021c03f84e0a31b0db408f855d0e5e3daa8c5c40b0f6946263a886b903b21842234c6670cf2096a191c45d08d219ea18dc3230e1e0c6a8c3c13901fa143409545c18b82138a8c2c48b01a5460e084871ca3031adc3a88610a2ff03f408a511b858e1c723f2c71d034b06940e3430583fe00bc7b583050f87179c0e340678bd21922031c06700c601a40da87e50f9a1f0c00ac113001e02b2008c06700c6004400a911aa2fb14242aa517b8206047a88dc0ad223604528bcc5e907b945de22f83d8a2eb025c05d51738fa204aa8b8c3bb07b145be1698034a2db17941ee516b812a03b406847899df220643c451698e321c2c19051658efa45948b3c88d103e23343c451658de21be48b1c8c51e1a0d528b0c1fb038d457e222912ea2bb07f40e2515b8e8e0c7200bcfcb00d61f5441b812b002e0fa27f8c4130b5a03a47f851598bd20f828abc095106545562768528a2a721bc3ae485b90b622f28a8c4e909ca2ada8a7c7b91165366601c803d007636628a6c1e103a1452e3a88616a293104c63b4e9d8fca1eca318c7b3105618c274cce9d0b5a3a628a3d0310a51228639e8fab1f2a22828a2c70f0e3614a27a3c4191e8d450e43788caa28306640da513f848e071289ecb9705ce2fba89dc783059e3c921b6c14302490afe10b836c835f0afc0d782eaa2730b5c1b7513786821d1c18f51358a660444899c4e50a0144c635b81d70c2d44be35b867aa25b025c0af512b813a057a894c0ed0181449e35488c4a24b16cc891cb070322278a890c2cf063d447e167839106d5447634290e0a2371f043e55119886a116a88acfcb2229445e39b878aa22b217c2a251138a6e14cc566511183b20c92887c6f30caa1582886c20b04e143fe436886b1fce233c87f510b80fa047a3c7c6a90f1d442635b874f07ee183a883c1b30e52176a882c65d06b9440e40d88aea2030e3c3c550ff871a1e343c586570dea0d7287ec38f21f93d7619a82c71eb943f6354878ca0bf0d043a3889307220b3c3c1866d06d2417c1da8675044207d438e81db21f71d9c307509b86fe426a87cc739115543de16881daa1eb0e2410788aea1e70b1c19d8308a1e316cc2c350ef8426097a876c213051943ae398871ca1d3084c33d50e78abe) (ReplayFast.packedGroup 6 0x3a4c8bc8e871b42078c73c8df305b20b341858f590dfe1c143978609021a3a240d88e8d25fa14bc74785bd0799151601781db05a6473a0d8c3b700d201940d8811709f617543e5882d07a106c6286806900ca045c27d87c50f961f3c1a6882d10c2150c2a287550361479e01488328edb4acc6a043cd8ada161a17fc19705f705c49708cd282d700a4012801d005e00c46038c0b05a60bec72e81df03d639e4749831702d6182420f930120621c743b6906305fe1e8493642ff9816301c17d8e5d03be39e418b82d3005200bc00e8025006207ac749816b0c124c04818871d0eda3f242f28e870baa03ec6f980650a124bfc095416b86820bec72e81df1cf20c5c0f58e930052009400e802f02d6051421592f9206214bc2db855c82d73a240b58e8c836301a40ee83b707d20fac1e685f7095a19142148e8a82d703ec6f980650a1a04ac3e988090f8e1ef417d8e5d03be39e418b81eb1d260b4c17f816b1d0e0edc981806900ca045c27d81b082d701840188c07181610941ee83d90bca113c7b5871d1b42042c7148e8f08d6334c0b592e885ff0bec72e81df1cf20c5c0f58e931be601940188c0718160b648f3873105fe368408b8e87067310941ee42fb9be6019407d803106721d4418b87531cf2079474992f91d1a4c04744850d02561f4c3e38809260a0b6417d8da1022e4c1e8bc8e86a60b01a40ee802f038e17542f48e87076e0f4427d9303a4a23682980c41f07f94bfe97f8e8c86730ce474981e51cf20c5474281811be54bfe74787d3101201a46498da1021a13ec1e9844f0b1615b474852fd8aa616f474752fb838648bc0e352f788d602ea19cc33925ed4be60a2877525f50ce66038c0b060a368401882d905de0cec19c84f1021645e47148e8725f23a3497dc42b0ab14be66f980650062045c3e287d1230e3a240c28e91083e4ad46a052f7980e302c16981dd005e071c2f3871d02164b8e9718e28a5eb03446a052f3889e115405d8cd2a5e305fc6f952ef89f64bb61ec8e86a1d70b1c87552eb877610641ec52e9811e02ba973c74b0b3e1aea972c40707d14b8e0bc8df28fb71f6c0cb52e1980e302c0bf92dfa35a350296ec09501da02ea96dc097117d4ade08192b6a317013c8c552d9803a009404451a38036008c04442fd9ed6047a177c2fd05de1c7200ac7bd002904668d18118a5af01f4040855ca5ab012c09787a70fa245f409552d3884e122428d83f89ecb04847b28f6aa5a311ac1ec52cf8e8a1d0c1fe5077809e0edc83b4f41885216fc7a052cd840a1912965c6b70c21026604c809b0cf545e62129178a45307cc914529d80724a72964c0390272104c94e52c781da20ca243c487092219ea2e0c4270b811aee35d8794892b125424d867aa58b00cc1f981daa587020c04286090c8d4b0620f8609077d019e2128066865b1ecc40b832ca57f013420585f90f661fac0e752bd806600bc1ee808502414aee24b9028a57307a419652b78286047a95ac49907f13cde0408f36a56712648274005904e3f2c00283e8a5631a3423a4275813e09d406950818832126484052af84f2076c01580d2a55b00f42078fca99270bfc92848a7914e324c0b48c9c97872f0c0ba816916654aae33a85cd0ba62afc05d807f01e6071c12d52a990ee221a627ceef04ee0c7a625cc4f0b5a312a953d2a502d230e2952cbcd0b5a2f2a951cc4702d22f5a55fc675157d4a862d68c22970b2e145ee8c1b05ce2e02922c0dd16d1402677c878a957f09848b0825e95270cec5814a8f8c422afa546c2e3026e044a521c5cf148649141e58a93148b186c5474a438c46187454683cb158d29062e685cf148229143108a4297372e6c631840d18ed2f665ec900917dd450617391408dc71b8c31f529f827a04d45c8529d9f961f2c08a529b81da025406752998b9a174c942d285038d2f0e5e1816716794a5e60d817516714a56021803f04c14a2633a87190b9a174c381825f04b6490494452938052047a943cfcb0eb24a1a948cc1b02d22efa947c0e1011e02b28b0c5cd0ba64582946c1430ab94a2e08f830aa5130c2c0e34a4f8e161c6418f4a4b949e292a5c2d289170a0b845bd528985c60b945ef4b7d97ee0b8c5be5287902a0cba942c083037a049261ccc350b5a30e2941c46701752f660f581e517b12e6e20a841118b506660cc8b9aa5034a040b9816916f14a065c28165178549fe07080e916852b763da87b10f7e00563e38014932b265430e899295b711ac1ef4ab395b62b7c3108adc955f2abc5595273a4e62cf40b88b84a4e705cc939527d85f62c0a93dcc770b5a31fa93cc335160549de026804916b549d604a80d2a4e705d45974bf197e2305c0f08c0097e307bc0f28bf0a4af107492b527198ea16b463e526f972216b45c6526d828a10742ae526b82ca2f1a934c1651795499e6388ae38d8a305256dc5cd0b9e2b6c572862315c5473633f91cc93a717342e789d2a48b17342e78acd13c32b0c30d8ac893b7040c09149d393c2276c310862313a5293e30d8a4e960717342e9924495ff30943ac8c7895fb2bfc57e862316052bfe30e862115fd49961889168975720b43ea4ab181ce3fca4d8c04f00962eaa4d7c9b10c3a26ba557c5cd0b9e2ac430e8aaea4c71c2c38b85cf0ba214ac294848907f5276e2e685cf13b618744ea526198e2))) (q (q (ReplayFast.packedGroup 6 0xc40b28171060a38a46698e8f1d16098c30384fd8b5a1eda197c3f909124ad474580df1a8108d611a8e89083a0cbc74484f980620d261a48e90846b08d4253c2fb1d150c160b88cd31d1e0bfe07a928285f700a49788e911a820b7e24780f101a108d6027816b01223a4c205822b1b4200e40748fcb0f96462c3df803105be021403e81451be63a0417d8e8705fe08d418242ff82e20bfa182c0e90456368407d802f0062044c16c82e51cba070c11380b305ff334c9688e8e85f7368401c804f01223a4c205816b045603a43d8880900520edc97982fb079d0b7e6d08039009e0244749840b02d608ac07487b1101200a416f92d908463a1c1db92f3079e37cc17dc04f02d60244749840b0456368401c80e91f961f2c07d802f0baa175c72e81c705b20bec08942df82d60244749822b1b4200e4074918b0fba020416f85ab05fe37ca16fcdf301223a4c2058da101d200e40b580fb25a908d622783d8845708d46d040918eca0242063c6d70c91024606387671b420c143e78cd30122031c16f8e8d0272129c07d81150f9605ac01884f909fa08ac94e92c9255a10247458e871d1217941fc864909860f6a115ce8d01ca036c745822b1a81129e0b580fb080610a4253929c89fb14246698091060a03ec6d080c705be3a3409c81150f8a1f440958df289f303ec09c81150f961f3c0b5803101b24b249568e8b1d0e179432484d707b50b7e018842b22da3a1c16f8df2865f146c74842df825e05ac2da8e89080a467a063cda1018e08d60978df2818f334c07080c6845708d41158e88846b37cc3e287d1230d08ae014818789160342063ccd301220c1407d8da10f9e061c72e816b00624a7420180c7089e08ac20792ec845736840c38e5d060a334c04880c7089e1f3c07d816b253a100c0188e8d25da10142da8e88818f1f3c07d816b253a100c08a87cd102e1f2c3e08025003a00c46038c0b015e004c047808d1c52350408581091be61c740638e8d0a3e3a242038e8b01e202240a28e8105ca4ae2063c0fb02d64a742018115007200c496480c71d163a24245860507f502463e78305030e39746d0803902d603ec0188c09180a301c605832f1d1a04e427d84fd09f23a1c747842507ba0f642f2844f08be3a2c07284131f961ec43da8f1d0f961ef442382350456044c05782df011e0244714810b02121c7439a85ad0f7612f434e84b68f9f012c6f9432f860a061c72e8da11d1e37cc0b580fb025e1f3c3aa87751d020b9408987cd102e0cba3e7c12f085600e407d80e10fce044c1728e81028a1f3a3f3c04b085605ac01887cb1f9616d47448405080e3a1c8bb8e8a8f9f15742d88e908ecb4b846f9460789f64bbc2358e86860b368417d8df284c70364074917508ce3a2a063c409018d096612c866904c5061e0c38df283a34b7c66941878062061c74483051d0e0744207840d1d1a3a2c9698e9083a3061c74481d10b6b107c0188e910a360d2695a92f11a8107460c38e89060a3a1c6d0802f1d1a07441a481c30b6a178c2ea84fb083e04bc025803902d603ec0148031180e302c30383d3105220243e887b10eca090405d912f0edb1424095476599a6097c07280db04263a2c8c28d408c0f00a422780bb19a611547478f411d1516d627d812f009605ac07d80d905f64a721a4c1d10baa36841828e8709f604bc025803902d600a416c81c1022e1f2c4168fcb07a6036422780bd01c2334a0e8c1871d120c14743841f1b4204bc025803902d600bc0e382d9059a045c3e287cb0fce3f2c06c83491eb20c2c2fb86090e0a39e408681d1018a1db47484349803a036479f802f038e107c0188c0718160d2432280e901ba18147458d4105de122c27883f8894f039474540c78a1a012c0b580290f8a1f2c1a68fcb07d2036423c80c725e9061e0c38405060a3a1a0c3cda1025e012c01c816b030e3a3421583051d0e181c74084a71d2216d474785b10aa61d547ba45b581c203a406e8cd31d1635042da848f248e119c74744a7876e10ac025816b01f6009400e85090256129c3e987d50bee20244138fcb07d2036423c80890a9a154432280e101d217546698e8b079e113c92346078856012c0b580fb028a4b6497c80d90a12414a253c12b094e0faa182c03122f106c63a88644830f00bc0189307230e1f4c3e3812f1756045c2ea82d9038d05ae01781dd00d237cc0b58e8103d207c472e8e93030e107c21584251d123a3474383051b4206c416c81c70baa2eaa182cdf302d63a040f88e93030e107c744842b1d1a14342128e87076e02040f48e5d03c639e4034806501f600a46038c0b060a0c640958e850faa06244138d4107d2148623c80d0830f05ac74081f11d2607a472e81e31cf237cc6038c0b0a42040c1828e290632061c742452182d63a040f88e9303d239740f18e7903ba00bc0188c07181636848bc8e870f9e071c3e185d50c0e076c16985211ee21d9438e875325f93dc60b58e8103c639e46f9870d02163dc47148281030a3502290c16b1d0200bc16981f11d2637cc0348029004a00740188c0718163a345d58e89260240c43a985210a512eae27d83b7230e2eac1e8460782d63a040f48e5d03e23a4c0f18e79005e07743e786070f8637cc6038c0b24da1c7408591cea4db37cc08491cf82f238a23e7c03102d63a040f48e5d03e2) (ReplayFast.packedGroup 6 0x13f2986c61b16454c2e14482870d7e413a839c6710cea19e483951a983b246a2984c75122214ae695c8578962318845884fbf9f7e19e42be5307a336413c0789190a60b1c6c1b0857ea6070a247ec8290a5ff0b5494183708bdf191c2f752fda44e0a1a97cd21f010e109497c4fa79f4e076a97cc1c30bdd4bd678786710c8141be39c86990c4217f4837875ca5e71dec27388a8a5e317bc78185f489f31c8c27c52efa42a3e7c1b8521f8bea487c0e152ed859e3f540ad84f3064a075401a52e3812e02fa945c2c92516040c795915d06154a2e16491c3038a020c0fe928aa5c3081420f8648a38f1bfc8e352df90fe21f42ed822d0d914b560ec875123120c7430c83270eb94b4e30c86c89f47195c46242cd8e360b347d18580a5a3113401a41ab83ae06aa964c4f3089615e2963c4411f154afe0db81aaa5731c5c33d52ada37648dc14b8299119a4ab43fd804d009209ca956d237119a21fc8d088cb10de46ec311873725561d6c09f92ad102a3d3295ac6b10b22129232fc4390cbe09c2957c21704b54aae311929da2a648da8ddc69b0cfe48dc31191baa51f082c8114fe38d7246240ec86191fc54a26109868f0cf515a60ab878d0f16195c32a86f30ad10fe67789189083e0fe27d8c68f088e3ec28f6c4ed23d94a0e015802f02bd49d60158215239549b68a19236a1670af41bb90b2a3a30af41ba91d0951f188c5474129809604a28afc5cf22bd0d9e3c18366800710240015077880a41da916c1e5257d3f061118fc0a1f7173c87d51ff8cc64a228d2c137234941c63a090709fe304f47f850338f0640ca81ac05520693bf63be8efc8a8b223c2a251f98cc64aaa8d8c0772361475635391d4a3e315ac8ff50058e4e40123fbc69f0fed20b619a882ca1d7173487546078896181a8a0c1df228147be07792ae8faf04d43eb51af83d246ba832c73920c90fbe2c883eea39f108c2ac51c1891e410a749c1ff1d251f0e0ff87c287a7110c1e9406783fe019a6e4c6631b91468633f91c0957f198c55f519f82ce4a3a45cc6a3117144c63a89130a27f07ec89f50558e7a4152456c73d115909de0fa827691271d1c449401781da005a8cdc095258d465e20c922ca30f03b493a5185884649628c1c7492335428e39890a29edf10647b74f5b80863d6a6a8c17f1aa137ce1668df29b5305c46d4517f839a0c72877c2a521dd45de0a78564a2e70b1c19a91f0a2db0324355838f118a23343fd884504e619742425159885615720b1c20102c543660fd81c284570504115423587b208d41ee47a7882603ac3d34f7181ea0302649c41b09120ffa115cc9305f9005e04a916b0d7e033a002c6bf20cd000e027850d002e0014001822a9eb3070c86c81c49eaf1cb42f7427581de034c13a90389e8f087c14190389e83014c8fc4f3f81e2123c8274ee18d7e128a76ec42522b13a4e2f481c69d1b1a3c3744e8b823e049401492d9037a20ca744c0f309f9018e0779066802300440314e8781ea119c8ba4e858cc219c412d4e818e8a14ba73cc0a5014619ea714c0f704061b9415c4df3859600d26b6c48f01e2136a6a0c6b1087a302e346867a9813230c5d5c1590069217e2188456905b0b1c8f7482788360fea147c081232d0a1e1478671050d202616791368fcf23443c647d58afa15fc27685a686930d2423647cf89ea15e23e6d09f08e51f062e885cd010a0f723ddc4ed0b3615e23dbc70d063d1d9619a8f668c0f00b401884f302ba15fa28fc707063d13f604b883289f31d0429a9070894f1e143d143d3816a0864053434d9ada3b8423e8edc86931a54419846e865f1ab43074305825e45fa17dcfcb10be151a08bc4a11e8e4bac7ab86b7094902460488df281b71a2c2f74091822e142404880870106036c7468e910b6e1552131c10b2305036e08b85090122021c018850d06923a22046c08d01b602ba11ac6910bdd05ae120867a822f012c0b580fb006204c40bc8e29021604240818da100720bec74580e9022e414a115c7d50255074619180ba8123024408192e2822f100c20a84071d263a246038c0b081a104c7438e8d22da147c38e4115809e3ffa048c0911d2608d47468417045636840b580fb006237cc025811703a23a1c27d929d022a14242868e911d120cbc20d8e8b01ca037c6698d41093245aa08ac11522e61f120e8c1171be6012c0488e93046a3a3420b822b1b4200e40b581d104c613f42534263882e0d340e8804b060a098a1a6c1d1009600e40b580fb08423a2c0749052860b3a3c20b803902d600c49778607089e117c6698e8b01c216b48d0918b1f960d343df884710be02bc25e8547002618841f542639d1e105c0e8804b02d603ec0188e8908324bac303845f19a6098c74541d1809600e40b580fb006214242868e911d1210641fc832f08f212243da929d1d16211c29992ef089e12da08bcdf30096024411a8e8d0456368408b8e890a1a0742131d173234107467498e8d082e00a40b8830504c6334c747842d01024bda08bcdf3005213e4040841b08323a2c74392f303a208d47468da109f6012c0488e93082e08ac01c816b005e3f2c3d887cb1012045c1e982d90baa175c0e38e5c89fb03a427e41d1980e302c07280df03a113e66f9804b01223a4c11a8e8d082e08ac6d084f90a12098a2dac753228d098e01c816b0052)) (q (ReplayFast.packedGroup 6 0xa8c12f916b21d9121630e910685d31a842ff426f8716449a0d7c74d05d20b3c1cf91f30f3227e45838683035e4f2c5518765139e1a7451f811104de2b6497c86b522224f8c50f87f9113e0a5410580c910b61b22137c74d073e1d949e58aa30f322c1c8f989f90b364f647d792f5143e41744ed83b11a1906be174839f059e1d343bf87550b0e1bf44e78a3f022206bc2a98ad90a6a31e46e9822b063d06be17491f313f2273c37e8a3f06f6044457784e7073e1c8c9738aa31e1621a443387fb108a21f4427880d0a0206bc29f8aef073e4b9c55184390f322c1c34e91f313f2273c341893506b6287c14a820b0192063c364848504dd4096784922103b5343614a80c91a191bf61cf86fc90b74324137435b873e0b3c3a69091075e0c7a174c3990e9a1c8c3aa82e9279629ac4e78aa30f322c1c1ad855315b24be429a885b0296287c1c480c91c7e41746ae435b8e9a4f2c551869d139e29ac2cd93d924161bf48c18a1f0cde28fc582820f27a60ddc15e87390c4205241ad881f103a222c437937b0bf51d5e0f692348dfb1d343b242e9a04a2bbc53589cf09ce053c9c28a3f06ee044487182bd0e46219c436886b109e20347f3850105d20d6c3ab865b0df94e165778a6b139e053c3a68799160e161c3aa82c7066a0c749c2855315b214d40b08e4ea70b07345778a6b139e053c2c392e7154605849c28e4110d20e244458a1f26fa076458253e588821eea9f1c73b0a6a139442b886f0a1e422c79d53af84b21a4c0e3485b8e7614d42729189275e186442d850ea7c30e240648d5ca7bf084c15191a890b7216c79d52f9960e2a8c56c84f9160917be0e192f90bdd47be0fa91eea7bb07d415c53db8e0617347ad8308a7b3166c9a5516f85a245ba9ebc6790896113494a8034813702fc971809b0afd0bc6178871ca7ab14bc20e83bea7a713b42cd8580a7a3163478a53cf8086010418753cd8d7a482a9e5c59d0d75482e3a5920a8d5f1abc3204d439bea05fc6a14f999f323bea3efc63322110b0616182c10f4a1f7c0da53c982ae43fc2b150d791563e9486b53c78d62130c37453c59df248da9cec4c3273a4cfa9e1c1f303b54f063c086b31e894efe0618272a77b055c87f90e2a777137c87153b982ae43fc9ba4fb98d663ee2944c6b3251113be294852709de0fea9dbc15b02b23e4a9dad34b0b3a0fe280cc4c320314ece1b1867aa76318cc374533f8d1a130c99f53af87c60f9c7788b04a75b130c21e84708f5312c43d48f0a910745642158882a7571ad4307514f8e76453c79d43e188460f8244ac89510bd4ea602280430be9411639183cb208a4d8a802c4e720094d4e2729352a1a3139486853a3842643b4981916b27454e9e98193a583aa3e829d1c1a104b94e862208472a73f13c408651e39fc20f2c8f150f98b8e43e29cdc5351e764e3427f5019887a1ac4346849f2032465c9cd8470a0671d4c819539da336128a9cdc0b5016e033a268c47309a211d29ccc6730e394cf699e835a859b0b2c16653978d6e183a9aacdf30e391be6272935486ab196c37c8354a72b111c2be51558a961d148aa53938e8e1cbc19d8776a7231a4423851b98e0a46e29c7c6bf09494e3630c83c51e4d4e2e3a1860ea71304dc28053878e0e1c3c3bb522d8d223d5a242d22d09094e160a7933089ef1d6c27b91a0a6f71d6c1f1937aa6cf20647db84e7029e4d9a9bdc53126f54e0e30c91888c2f014c02a8616a65f1a649975381810e076a9bfc1a103b54df634c86210e7217f29bdc74b24094de631087390eb94dde34885f09f5f0b3c7d7537582ae4cc23fbc1cd0fed4d562e39354a6e73dac0915371888e16442be536f895e217a9b6c26302b943ce39790f2a6d7043c28051db8caa159a88cd1db22314da6276871ca43f00cc1ea921e9e771c8c79d53678ace19741ac53158e464c52867c4e5219d4bce39192f2a6b71a749ad53658d7e111c33d5363879646829b0c1d906394d7e3a881d906411fd631187f4a5c346249708ef09e771cec79d535d810a220e04186488feb1a0c2ed888310621fd444f82370cae1b229adc4af0d8d4d6634e86230cfe0f2c25791a1113b227436351cb8ace196445550cd8382433401691caa6af14d457453558e8222aa136c7fb10fa09b436490c9839a4322979c5c70e724bca95fc2cb257d4d4e29a8500a6a31df4433886d11563f9c32d835c9f071df40ab84351f054afe10a92bea69f199c33c8260a42b10f490a534d808600fc12c534b8d7a0e8432053498296055c4e5534788a21b2a9a2c02d006205729a1c3bd2685434639d90d089a313441ee50cda14643349a1c42507b12a2e340867f15154d06260933f887a11ca99ec6f91119148e3468522a64302ac34482389f073e0c990533b9b7a05c467553398a6a2bb299bce07266b05fc6ac4d519aa237fa963d2c722e94cce0a0917a8703085c164838106dd4cc627384390acd3ef634e8fbca65f18843645215898212927cfd2151f3e0dba996cb2526572c4c30e8b1ca653188c58f4faf873e0dc43388faea64f21f4365532189ce4c82992c17302ea32aa991c67f0c46176a990c4350acd4c7e8e5809704c14c7634f86c8a637355c0bf8e049e130e747844f97805a3e5a98cc413262f01ac42484b6a62b1cec29a875ea62736940b28e2ca62307dc0ed530f81ea) (ReplayFast.packedGroup 6 0x5166398872f162a514458c8737212e29b438386ff28af032445b81cd28ab0cd419054518e621e14a285153a12e29ca566d1431e752b1e39b915326a12b060758756951f2b04566861d158d278654789e0a8a72b3c5688623158951463cd8b189057188430d8b148c5f20ac317544fa6a212d4799544d9df6477c88e544b893e512620e83fca88f02740ae54458e8a1dda8d9c69b23663f1aa21c2b10bfd51063cc85a49e5312b4794543f8e8e1ddaa1ec3c308421daaa1dc21b256906660ef81988497092c74454398c3217c2a1bc43d098611b2a1ac6d50131427610e909ca7b71acc10982a527b54006800919ea7e321f440f53dba7e20a2a9ecc435111915a61c68568890b1a1c24253b58e324f6a7dcc7831f71438639390e0a6cb4f649da521f8d22487a97fc22125fd4ad63c093648a471e0429144cb89964ad28d8c06f23614ec634593b0a8671cfca0253df872e4f7a88ec72722390ba639e82e8a2ab163c8aa53ad8d1a4eb27f0c7271fc106ae16881aaa20f1a1c88350698e4241a216ec72505b950c603f8648a85f00bc112496b841e25aa9d5c749275550b61ba8a068c6718cc2f8542b80fa136aa14c58f09da111c78a92010b76424a3d3c7a50f4d22562188894a3cb188c8fd91e5284d482634c86212411509e34e84b10d8d509634c86c69abb05fc6ae5209a4123fe27dec6811f7913be293841b09dd501e3a7940687770eec1ed510590363e948825423896a1a0436554218d361b1a7a2c7810b9e1ae47a253b18d5a4ec28fbc6e908da18648fb5105a20a159aa0fc5c50d0a505aa0ec447283716442c054198cde11d2a0bc77d0d52083c44651fb8e4247eaa0ac72125bd504e10689eca8231c8434285daa81f1afc8764569a07e3c342b4540d84261acc1528288a8173f9c468882110d613a48ed88c4a81312bc54d540787ee14baa02c6a7118938ce66e81671c65500e1bb8a08a80308ec124867a8f4f1b2436387a70eb543762ca90dca21b0a5488643d58d223e6c01a83d508d94e163919384a7ff0dec9fec20b052a4c828b1c43d22c50d9e2bb8366a5bf188c96f53fb829a4eec3c353538e464d4a9fcc07d0571470e164830f0206470a9fbc07f26150cbe1979236a7eb13dc91b53f3805e0572845c4310d8e422c23f53eb89da16049f58f6ca7e34b7412e53ef90460d729f6c7a50f4d4fae220858ca37f188c8df91a0989b139429a8c4d115541663919058a7d341746b04885910a4f4626f8f8ea74b1a6c7c750d78ef61e1c46590d711914cf61bc820d0d064cf28a7c72309ca453a9cdc38911454e5e7ad8320a71b1d449cb538589ca4e6a84bc391212d4d4634d91cb8e6e1e1a8bfc38b246d458e35884c3273a465c236513b871a4742843c6ad0ea24f8a6cac1b306f636523dcc73b0f71140e29a84e50e46213c43790870a0543ae7d38320a1cb0e2c354820f22c5421e9c68f3aa0330e348478f209feb13b489d4faf9cf205723dcc72309ca14d43dc8ff49f4322ac433856089ef188c2e287370ef21c8c46688cb10fe21bc27b88aa9baf0b1c19a831c9603055c3be90f526a2472c40e4aa3a41619bc3dd432f9192206c8e841af835e2c2c39b832f147e2a8c1c38391160229aa582c6ff0a892bbe155828695473ebc1978a3f035e2c2c3918755071a0e3c5358a1f1faa276c4e7811115de2a8c2a98ad90a6a37542b68dd2954724ec7ea8159126e056c7c9821d059e1cdc3aa875309da44ec3998dd71546216c46688cb111621bc96a8b051f424c0c18e86b3064e4de45834fa192763f540ac893702b63e4c3c181cd03aa4df47d08b070d163ee26ebd08727a12bbe585858715de375c43585a30b4a233c7da93ea9f5f3ebc535832f147e06bc58587370ef21c8c3aa93e9119a232c46487fb1f4a273c0888aef2032154c56c84e50a6a313416e5019a3e627e451f89cf06f60b3c585893b126e1d4c80c8a1f0d52082c87289db1b6e0ebc18e81cd04e6032455185991b8d43968f989f9143e082c3a982cf06d63c4455180c904e60ebc8bf501989da1d4c167878321223f540ad81591f263c6c3d183af0e661a2c18e93a51f712bbe4e790e515dd3ebe1978a3f035e2c2c39b8b01939e4fa478690b2865f06bc58587370e460b641638335139e3ebc1c38391072e29ac50f86a9041e052c9c288c51196232442b886f10363c841ae89f90df645cc58092ad160e406456c85351e76143c30c861d07c62c143a8832ea033287c5858753203243aa7d7c1af1616425c535838d1f5d4fae7ed8b049f5f425c53589cf066a0b640d78b0b0e6e1c8c0a58faf143e1aa410788c51192206c790835913f20dcc8b98b01255a2c1c15883b4a0333c542cc90190b193ebe0d78b0b212e29ac9c289cf066a0b1c39b872327d2233446588c9111621bc40d92d51e422c144fc8faf22e62b64580861d1e754e169de8aeea1d74e145514faf8f020b1c276875321d60c747d78b00a7d31e2c58553e78ce2097a9c2c0c91fde22da9bdc68f04b94a2e38d916f0896160284bd097059e1d941be833521863da437f875124420dac94586691f4e0c6a97cc7230a7e0cac3af52d18d2a4446151825ca1934b249688578a10f08743a984ed0f023c6c9b286910e653ebe0e687f89a1b0754981485b8d4e1e1a3fcc61d11591bf68849087240117fe347825e8a03)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe430c861d099618a4313871f0ebe233c3d582d927c618440e688b7009213fc4968ae089ff44244898ae089971cdc5378a710d5a4f8c308860f231229940e683e3141e44248b68a5c894f032c39b8fdb0f1643f41c68a6f26c2283a22dc73f137d115e299913288670e241ac42679d1e355c1358e7e831703cc8ba4139841a0e341ac40cb8e5e032c59487990315032e37f80cb070e1d92065c72f22a61cbc09c8a2b0e0e1bfc2538aeb0e7e032ca2b8aaa81971cbc09c8a2b094e2bac39f91010196099c57c88cb109e116c0c584c308821a343978ad10e3e1c14789846d16120f1422b42678e5e04e45158ad104ce10cc4f344a78e5e099c09c80cb14562b444f3843315f247b421bc191161110ce0a590e310da21ac7f388cf115e1bd488040cb8e5e0d3c09c8a2b0d52099c568895f12b625744b0818b1286171416c871f0dfe2a5c3428f8315f2129c555844713ce10cc5758f150b323c442c684cb20ce032c0ae802f0b7a451a219c6a90ef2171439f84e522023ce446688cb10fe507c455911d1fc210dc21981eb0581115e2728456894f10c4a0f8303919a43f2161c0ff05863e1209cc72f06062aac8618a73071a062c09c8ad10e064ee457c93c1140a279c7908fe711a23eca181c72f218629cc5688303277a2be2181c72f0e021c0c09c91ab140a430c53983031e42279a181c72f031604e426189430e021c0c8d58a050d0e10f434690c314e61c7c40f887f060618642ec83c508da116e2c18381961206444f343039fce23441c691891f562c7a09cc72f12862b441338a9706060e0455590c314e6062c4af895b0d861c7c381870102722be42239289140a4d8458f873d0d423ce44f344578a6613fa1c0c6850ef2171435384310f5e223443c88cd1fc2231430c873d23122c7a1b7c7790d4e10c48b343038e5e430c1c68a72827310d4273868507961de42e2944d1df64014434886710fe20ec446884f1fc2116c22b86a10a0a07ac20a80e5027218ba133c72f04ce28141068a730416430c51542678706062c397830314560a94380870325121acc3478ad104ce2be4273865d0c9e08244a1871f04b6097c0d680a906de2a5c22e8e8d0c3215848ef85da86df0f2c88c911c86071cbc1078a7307020524568826715f2139c32e856710d6233c87e42678e5e1bfca2887010e06062c397820f145608345029289089a0a949e0868f0d660824398826706064f6c12e80bb03a6076404080f50c8a3a32133c72f031608241078a2b041a2814381868f0e024a24568894327822a5c1e582a50cba193c234825f035a02a48708881107a116a0c5c72f15a21cbc253836f0e5e2be4a379213144e250c3978267152e47b4575903d119a222c0c59471163d062ea379213144e1cbc4a18267152e47b4575903d119e1f644658857119a21f443f84e50e7e1c142c18f23029240b4220869b0cfe1de42e2871f0dfe177c1e2883907c62254288818b0c321b1c2ed86c9095611ec236888d0d2a08a4502489587c611e42868ef11456417406485b71ad520e6a37873f0e5e1cc4383883925c24d7a41cc72f08f251bc38386ff145641748b6838f019207346af83a90641177ea37903d1196213c466887f09ca250c909867f0e3e1bfc28285df021e06b43b28335074a0c1a0c5c73f0c1e185435c81cd145645b41c780c90a1a062a133c69b0cfe1de42e283cb095e10c49b78895107220f477c883f114a3f6c23f8267163e0f8c7788a2a944f1a6c4a187310e5e1c7c38286ff26622334465887f109e4eec2c88f13205a2a5c4f383cb1fc2186430d8a27163e2bac35b84e50c1e14148cb85bf245605c496e8cf8a7771cbc55553318e5e1e1c39f8aab0e5e4cc4a148aeaa6633f6c3978b1ea4271cbc59244a7894e51ba1b7d46f0e5e0dbc2534a278c32186c8848b1e86df51bc3978a2715a2425c539836f163e1cf40ab838d277623121b7c72f06de425c5398a2728de4d8458d8a2b15d61cfc1c588c51192206c7d28efc96371adc398872f0e0a1bfc2ca920107ee152483e4a27a8de1cbc350869b0d522c6c9b08a268cbf0e2c3c6436f8e5e2b44a3789430b8a1cbc3838b25155619fc9dc8a73218628ac1be84390d3a1de41c79213266205241c0836f140a082414a865ea4271de44349213111951ce34d878ca8e3186c45c546f954a51baa28d45114e551be3978b28a84b186ca12546d8df60d72a35cfb710323bf2a34c6b30a451bf638f87050df9519e2238580a6c30cd41cb9360a8cb11042c0546388e21632a30c39923054d8638386ff26c1517e06481cd116d5176027804d05d1141e01c803d0a0d51461c88764a0eb1e6c0d74ae18b5e04ec074832c958b160c79149438e62250c58c8aa58dfe251e1cc876492871cc4a2e8a210d521cbc58a8737158a2a940d7853b1286251c16c871f0f0e232c467886f0f563fe43af85af03e204ec074841506592a96398909714da514458c8ac5154a4ef45784aa58f421cc43978b15158a514484b8a6d066a5174510820f16321aa45528591088e0e344ec814b0e6e1c1c37f8b13246e233446588c90ff6222c42b881b06ba1bec19081cd04e64df40618b0f0d6e50a42548ae107c641d2a2ec6ff28b30e5c3b24aa58e622a94a2c8a210e5e2c54a288b190e6e425c53689d90d4e3ce44fd8397066a516e1c182a30769) (ReplayFast.packedGroup 6 0x13fc38f87050dfe2ab42ca92010a4a2c8c1f187390d3217ec4438f87111621dc44f88bb26c6176c36486c720ca07a407593168bb314142d5809304522bec273896312ce144c59384ff0196250c38f89eb029a411454c85fd155a1bf42ec88bb1e7647ec576873921ba2c8a2ecc67f10fe17642ed83c90c5d1bf627386550d32159c591886721ba21bc79d8aec8c5f21f436486c703ce03ac25b8847031a1ed22fecafb09ce408433f896312ce171416c869d08723c2c2fe886910ce1d8443f887d111a213c2ec85db0d921b1c0cd8629079207a4259c4b31d3917f645a8fa50a1d08a628282291286144c0498b270cfe13fc065871f0e0a160c8f68f1315da2ab429a873b09f23cec34e91bf164622ec45983c510fa20d436486c7215212ac1f185071de21a541f0ca2f052a281a114c9430a26024c59384ff01961cc4397871f15323f841e585fd26b221fc0d78aad1176164479d8aed07c250a431f8eda8337079c114819b036918a629f93890ec1189e03f80ce87c31cc48cb83e1058117f67f0887f117614ec7fc86f3208d14160498505019508960d182248bbf1ce490645138126032c3d085048a1f3c2c57d45078882160c23644ff8126032c56a84ff0a0b06bc0c889ea89ff032c4a1862301261e8459344f7871a231226fc73709bd06760ce8faa89bf49b48fd43c78c3a47a21acc0eb01ca08e2162cfb72119077e78584df10b506768099058820314ec0d740c5a81229f2049c50509fe0d6427381df01961cdc4a1871f018a240c47f8a7126a219fc34d8623099613dc56388cd1196232429f887f10fa21bc7d291a10bb6438c2b083c703d2067404981010f4d031606587370a0e13fc1ac81df019603144a1871f11923e9487184e70ac2195432685c50e6e1de446588ab02023c2c77d88cd10fa21fc16c90d30c46132c36386c90bb614f407584b7033a0b144234507a6a21e2c1c790c314510d6638f8943019613fc06281af03be141484b8a7114d24d4431184cb09ee2b1c46688cb0a6a1bec43f884f14ca478c8f68a5886a70fc424f42c18e0a1bfc8e242118b2a1bf20efc38d03be445c06541df8196141c1c6850f02960d4c06284ff035e2334464887f1116206c1ac903f1e420d5c104864f0422077c4a180cb0c460b043d08a288583032c4a186230e624d843d0932a83bf032c1a7894305b21c7c7f085d90bb600f41e381ad0a2651743fc81df0581144e38283350a2628744f68a110d2a0e0c1308ac5016a0c1c2a0c10302b9144e9b08a0115220a8c34a838304b5143e065873712861bfc4bc839726c2375c4ef81cd0c3a1a842fe8f951189141e1a980cb018a13fc0d787371286171438286a9041e0e2c46288cd1192206c1ac814902964d24562899b0d0a507c1b7842f283626a21a9c0cb018a13fc0d787a11286032c27f83530a7e132c06584ff06a614fc06281af071a150431388cb0a26215c574812721a10d4e4a180cb09fe03140d7838d0e6e1cc439782d90e3e1c1c37f85070bbe0d4c19a8541119a232c43f88570c4e4d842898a2915d2139428783e30642073445b80c301922aa435b907d0c1e131c30c84a31fc210f454a46278a82232c43780cb0e6e1cc438f932b0eb5177e4a180cb071a1c1c37f91bb066a1504466888b0bbe2c747f787f88bbf250c065838d23760cd439b87070dfe4d84514820f1fde1e3a283c943019613fc06281af071a1cdc39887050dfe14c429a850723762ba42a088cd0a2621fc4458b1d26563f8435085fb152a0f8c8f6852515ee16549dc8aa88a83032c39b88c522021a8451493611639141e06584ff0a6a1c7c16c8943018a06bc1c6835315d21cdc3c588cd1196222c4378513163a419482a85068a2723247d288cd12864d8458d8a2915524dd457b91ed152a10c4a0f450792ae254c29e8f4d102a039c7e543538e6e4d4433f869b27ea4aac8e688cd06a607b47a680eb25be4ab440a88030535141606580c509fe1e840d744ffa12e297c1c680cb1236247c39b894305b21c7c27f8acf099646ec95591cd027e104c56044ff818a1e8455e44cb8e6e4d448a191fa894f3b3c0c18d6e818b425c26584a71192206c465886f10ae233443e89430e621cbc52f84ff0a0a2b2c06286ad0d6e2b3ca298a9b0cfe509a062c20f071a032c39b86ff018a1864308860f039a0f8c45b916d1536442455a85370a26143c0c2946c818b083c1c6891b123e032c39b82d90e3e1d743ad8327027e150428381cd0f1e22dc0f680c52469141e38386ff0641141625388cd119621bc44580cb12861c1c37f87f920ca0734193832089ff222c06589430e0e1bfc50a84ff15961fe483281cd064e0e5c18e44ffa6c22852265c4a7119e1eac46584cb0196250c43787371ff218a430e86270e3e14ec3af884f05b213fc2838ae126c223d227fc0cb0a760b642ef44cb8dfe032c25388cb12861cdc437853b23f63fe430c861d09960e3438f875f0c52189c46787ab119a1fec16c86a9041e13fc0648273009a073431786110a0918be16c850505b21ab44a98ae089ff250c06584a7119621bc39b8ff90c3a14ec8fd84ff0c5e1ab435b8aa88c5f2c743588aa689ff032c4a184a7119621bc39b8ff90c521874313871f0a761d7c46787ab05b213fc2efc94f0a0b252c57044ff8dfe032c25388cb12861cdc437853b23f6)) (q (ReplayFast.packedGroup 6 0x4bc60887d317f600e402683e50fc2037c0f0813518b61dd43f4826b16ca09943b887b5108e419c82e808100fa11e47f884bb18ba16ac3b9855c8fd3316c3b8877505390e9e2e685d3044e08bc8ae8be2825f04bc5b28183074e3122097c3e50fc21f4c5fd80df0f8e01440978be3026a1fa401f80951f2603ec88e8c2f05ce05cc08947e98fa62fec1f287e101be04bc5f18b3f0fd20eb4617412f84020f942e685d31606071489f82f705b2089c59f8c2f02ee00540978ba88fd308cc8a040df98b617342e980eb01be03946088b65167e447489f9139185e2f8c11391408eeb100c3ba43e587ca1f4e18a8ba9030231223bac5cd0b9e316c2098b9b18ba1dd496647718b9a173c36186c518c61dc431f43e597f601343f487d300721c2c38c87110b9e1c0c5d48325025e03f40958509074e30440f08c6122c2020406c9167206a1ec45b28c5904d60f948a65161a2c205fc5b251678e161c6438885cf0e06020406c80f1206a459c3d8516181ce05e43d88bc71e7e316c9599160a2cf316c8b0c40718b1454e38c8703048a0c2c8b051498b9a173c3714f8188063e045cd5139812a489a899c327039a45a288ec095017144660ba80aca20b03740738b5ca1df187430d8b24a1c305e40bd8b50a1a717342e7879f0f4218fa865c0410ba6174404e8103006942a60b88b34a11b295c83ec9eb06ee29da832ca77285a295a60dcc1b02e64a5c9208b8092e7411c4b94ff79fee319282cd059082e10546375059a29231fa82ac5cd0ba249527fbcc770bf22ff2159c6630cea4a54335808905663a347fb825aa08f29dc1bc89ea9fc3468c4194f8382e2059c5bc4f8184061bf21a8cf83075e3e0c19a8a5716060d4433a85cd1f023c5c7f04f818cea198c7c050458102134c05d4c35967a30bc22a8c34a07f071417b825e97332e640bf8b54a00b07e40ed500188561bf27f2c08100fe1bf27f0cfe114ed3f3e60a8beb045e2d1a7dbc1e903da2f6a7c1cf831fca3f3c7db4fd387220c7a58dc2ab16353f3e38c870b070e0c7a7dbcb21074a315a7c1c7190e160d447db86751e2e1c0c7c187190612198c12d8a0714ae173453b8fd31f9d3fde02186750cc6097c0de80f50111118e23183da9fdf1c2c38c8fb7856a0aac4478fb69f0717348b48f8306213f961a885cd1632173c591861d0f3a2ca24f9c70b0e32173c2e9831f04ee45a21a8c5cd0b9e2c9c1a883a3a61a2c621a8c9f30e161c6418f839114ee0e941d18351188e0ddc4f54fe19fa6281c7e7c37517bd0d461a883a393e62c821a8c351164e19ac33a85cd14ae0e0c50383a3182e0a54517839705120a347ad919b17de08bc5a643a393e61c2c38c83a3063d0d464f9870b0e32173c2e9870314ae0c247e781bd06a20a8c0ed8fb686a319d478b8a77188e27cc7fb870b0e32173c2e991ff17ae0d4462b839703b60c827e7c70313e61c641848b270e1617342e98a07276a071418e81fb072e305c14a8a2e93e70cd452b83af13e52c46397858a93e7173c2e683410c7e2c9c588833516062fbc33a8f17188e44f47e783a907663d2462b8c1717ae08b41a889f29fa72c640d98a069f9f311c33a866304b609844b48a77074e490462b835117ad3ede1d5831c9f470b945f44f8f870607127c1c3350e1619d438c86630b9e174c18f9169072e0e949da8eef03b52c863858719063e45a41cb8b209ef70e9418f4ae395c63212590c1f9111d2c5e040807f0c852c462e78b110c46186c5904b118b9a173c5888b16848b17342e9824503f60712792d26719093b6e12f81c49d5f3d6c8b44e9d97d6175c62f4e7f88e60f7a6b5cb3f178e038409a90009aaf2f9463685d718b1354e96b8ad3884e138252ac9e914aa04445694ce594ae27ac0888ad496371acc81342e99fb63e541744ae1835e2c22560c03303ae0fea553c8dd06f623e2552c7370e460404162920e952345bc7924a2789821282500c4ed2421258e358805500a210f47e74957886247524a9c6a7239518de31b938a929f1a4c0dc927492874554592492d80aa14ba489cf930f02024c38e84f3240600d247fd1f325c523d61c691011e1a3e1245dc111195122960888dd4913f4f4c337920a912b3abc6de84fb1d6d221e084815e9103131c2e148778e7e449a2c2c56d0b0920f67d2923a907305c46724835819e419c865482382f6358240ac4e9281644141ae88c91f45200e21e938e8fb33eac7ca88ac8f93106c1fe47a78e7e23122ecc7410bb11cc604987810ce611349aa472f8f024e642c047018b3e4d2a219c20f08651bf62e785cd0c8914f6109853c8d330b5411083708c5f354c0bf8e008bfb3be47db84e923b63e3a2ecc6a31ef514fe09189db227114f635e8fe48a4b1e049b44513872e0a24825833f0635143e37d86f30716208c7c245078126010c020830c8a0b024c184822b061d00663e4801900b6044a0ccc04d033113fe0c889a889ab187445c43c787520c1a049caa50125032e39d83e70d460f1a049c0cb01262b52259c73b1fa508a634790ee8337160c220850708ea135427e40cb89fe024c06589430b8a0b6438f8513164e259c4b1867f0452408457d85d90a7a14fc282869d0872143c434887f10fa22342ed86c90d8e066c0f384b28a0b024c06585d90a6a2bb429f853d0a6214142d589430a262c9c33f896312ce) (ReplayFast.packedGroup 6 0x212425b8c6516860bec46c8171015e00042868bac85f7059c974424b807200ec01b824b165d045606c8abb24fe025497b408d81be17348cb80df0172415463b80e924f604f482c85cd0ba231b40278113169a00dc18287b100d61ef4424925907be020422780af011a12dc045852116e9044e06f8c11017103ce06f80b90b9a174408980f3022a2b6c5a6411581be02e408980f30e161c0c3bb8c5f20aa41642e685d107be465c2358b4516862ce43ac85ad01d22d040278b450e161c5c2958b310a1a24a417d41138e1619d438c85cd0cc6173c2e981dd022607bc0f881eb03ca300c5ee8bf3038a09146274113985207b44f98c1681e703cc62f80df0172415482c8113060a038401b80df0b9a465c08a8c6c860b037c0b88167172e2e245eb411381be044c182817102ce2e045c48bbe860b037c05c9055022603cc070803718be41642318115183d044e07980e1006e1c2c381877718be037c05c905520b217342e88113060a2e4492c83df232e02142278c6722f6462c5e687bf02ce1082182c0e1006e037c2e68759060a059c8cb90550b9a174492c83df010a113c46c89b10b9a173c0358849097a20ac58f48d9971a45ec5e5411381e6038401b870b0e061ddc62f80df0172415482c817108c6044c182c75911b23ffa089c11318cd03ce62f80df0172415482c85cd24f603cc93783051846044c8cb8c66822707c40b880e1006e037c027918b0f7e00dc3d887c70b9a174c2e8925907be021c22780af1e3a003c1138113038a3e8a182c0df0172415493d80f324de05c407080370e161c0c3bb8c5f20b21c5c2e785ad18421d640f889bb18ca013c8c587b10f7e1f1c1828533189249645b4808715c614ac7fb8ae4860b0c145d649bb88c6037a047c17101be02e482a80e1254a023c2318c64811f023c01b85cd0ba2462c3df8c5b015d03ce070803718be037c05c90550b9a174492c83df232e0214227917b254a023c0b380af0f7e03cc8c58c670b5a3192079c0f303e24a8205cc0df17c602e23e0c1ef03ce07b45f7927d18511086057808d011e2dac2a38bcc83ef19ac33a85cf0ba607dc0ed8f51062a03dc841424b966a49f459c40b981be17342e88663017219cc73f40f383e207ac610927d17cd02e606f8421017203a463840b9978e321407985cd01be1c5c05c9197253e10845e3905924c21c2c63c8b9318d200e4027852b185e17342e789bd049626ea079c0df01722f1c2108c8501e60be65e781651725092e30f861d05f503ce638866b0cc62e4c0b98c3d04961ba41d78a4a81731f048bd87c1024a02e417c80f3054b2f3c0b48c3c81e7198c05c927d01be10845e3905924c219ac5b286e916aa318c335866301be108437480f324fa05ec6b58bd918ea02548cd82a5019d31d65ac8c7516b535ae3b8817916a12d565eb8bcd177204f401d81eb18ea2eec3b88b5500923ffa63ac03b009a3ffa5b2cbc715fe4e4c4e940b9978e1c2c381877718ea2d9442e80df084219ac38c85cd0cc6174c38180b896cb31d45e380df084219ac38c85cd0cc6174c3818b6501731ba489f80b906112d9606f8421178e2f3c0b48c71190a30f41d88a4a817302e40148b6498eb1f04092485d93a62bfa3e0c7c101bd150e20984b710ba150a635c0e701c22cda631c13d02622eba630cc2f18d1317e09e813b18452aee074924495732aec30e8ab895ff2f5c0bc8bb695c71c2c38c85cf0ba6076c140831e94971c2c381877715fe2b8c5924a49891e51042704a418b9e290452590ef0c4629225e3cbc701bd31761d989f298b7113c1ef4a4b8b9e292c52047cb8f962c2262ccc7708fa31b2624c5cd0ba20f7c638844f08d602345a146e58b9a173c372900e985f31e42868bb0983b1e4c2d24c118b9a174456d44638b9a465a210c5cd0ba210842314bfb98ea11f46354be3884249625e3c5cd0ba20ce25d4c56d21e12e260818b65a4b2021408f4b3f8ba2037c2e683de95fb1c2c38b80550a55265602890d4908f19cc331946281bf037c5d447e988ce16323f0c143084e156a3e9c4272519037e06f8b8902f205fc5e3854716c91f2e2e685cf15f91f262e685cf13291f1694988328eeb1b8431f476d88ce3dc22a3c05121950eb62e785d10f9103962a181010a8d037e63083ad01be039493583cd18bd0eb662f85b318c1037e06f8c1d021e07b40f48c1122a62f8a072c3ad18b6037c60e8137175203f40728b3f0eea044c3b680eb13e630423bac0df183a17342e982d905ca0b8c5f18c2f04a20722072cba901fa0eb462d80df183a04dc2e680e50eda044c16c82e524ca2f8a3b6c0fd0096316c06f8c1d026e00e42e785d10f8a1f2c3e88fcb0806101c62c876d07f91dc60fa8279111d12ee04181c4875b037c60e84bb0b9a0eb416c82e517c60c448998bfa897717342e781dd03e207b46318c110dca10a432143ad81be30741d691a4825f22d43ad40df81be04bc1d48c490306318479f8b6487cb11e41f443ad81fa2ea21d3c27b20cd04be5e3812f167e0f943de8135233e12ec1d383ad185d12ee07f83e50f8e05b408982d905ce2c0c5f143ad875a3042097cbc7025e05ec5b2412f81be497463040df87ca1f8401c87d317f6013406f812f1822078409a87e904ca09ac5b2929b09761f4c5fd812f18220784026877500722cfc1d38d6a8977))) (q (q (ReplayFast.packedGroup 6 0x34ac0268df1233a461c2458e1d001a1a5412a868f0d2637bc0238e2501e6065c49f404783f2107c3048642801b01248cd8d2a801301246958009196203b402c4009808e089c0b780491a5601346f882791bee015c006800900b6017c02e822f1bde48a47ad82d905ee0c042ea85eb1bfe35fc7098f4d234a2044055907a80b3011c113804922ae34aa023c16f00ae01246958047196203b404a8257036a02f2023c0491a5601346f882791bee0994003805900ba0a6c07187ff0f7a02c402381711afd011e8ce81a7089e01346f881d303b207540248d2b008e010411d8e1d01e2122c04484db07f60ffc2a6802d0b6908ee0d3844f08aa45c470941a78836106470e84551c2505be0268df103a607640248d2b050209e46fb8265000e01747039025034e08ec65880e302ee05bc6bf8deb047b040ca23423b809a37c40248d2b04f237dc0d392dd036b01346f881d92696015c027869511de0ba447341a780ae0124695804d1be2089c11682311bde32c47ad86912251065e2eb80d39c2610641dd4057809234ac0268df1233a2ed45d980570102034c13e8283019a065c33d40d3809234ac02b807f010201346f8919d176a2ecc0da80491a56015c077804d1be2034c0788e1d00fe467433881a703b6182471286e901e623c41c88399213223f44ac83f7116e1cfc49340d380ae01fc0268df1233a08ec0d380d30c1a076a11dc0491a56015c03f8081009a37c48ce8bb5176606d624a8ac103b63d7c05080d681a70124695805701de37dc70780f11c3a03b4658807f009a37c48ce8bb30ce219e40d3864103b6182471286e901e623c44ac838b0eca23f47a988e9245208bc6f74057809234ac0268df1233a2ed45d981b501a6126c779401980ae00340058009000e01641738177003247aa079c0f30d8a37da069c0d3005a00ac04f80a11ebe4e041fd41b5809234ac0268df1233a2ed45d9827d1e8e12540684197a58246241df4113813e19ea079c6c3009234ac0268df1233a2ed45d980ef03ea09e415c811301e63d540268df1009234ac077827917662ed48ce81130c163bca089c6c3009a37c40248d2b04f207d407782b902260ecc6ff41638836045624584dc8227093c658824d1c0e01246958227000e016402e81130fc61efc88c4113809a37c48ce800b176a2ecc113811501e608f411d8112822b089c12682490227381c6f782e1036903ce13c849523de182c13a40df86da024c17e40d98d0a477205cc58d28ca161a059c4890171023e01f85d30ba22652032c70b0e2e14ac20d926280c3038406e806124fe2cb4598806502f22cca032cf3f16910186032806115761dc406c870b0e320c9404a80b280cb174c03080dd0b9e0194047827716c606045a8408f81ba019406f80f316ce0004030808f16ea174c2e6913f16b2175c5ad85f907662dac5ba870b0b9a173c381877716be1d6458640df81ba01940798b67000201840478b750ba6173489f8b590bae00fc06c85cf084e044c5ad85f9127a037a089c05301bd03ce06e8065017212245b840df82c627ca032c0651d0e3cfc6404065812a01840328fd88173173c2e8882680cb02542478064816709ec067406580c203640328bd2811f10a4372406582fa033c13d8c5280c3039c074910518d6304c04a82ff182900560ee81ef03e207ac0328c02802717342e787748003037c8c280df0b9a174419c80df017217342e88adb0001003e2e685d317e244fc5ec40018002004c0f28015001e000400981eb01e607740f7806500c249cc12290a916f5019633a85cd0cc6174c5ed903f160501862e785d303b60c540308be103022e72030c5cd0ba607141228a930452274a00acbf1173e05e45dd817f03022d6c0468bf88027003c000806500c2077407980df017241542e685d324f62e5c0098b03038a0b6417b8227188e05cc0898b4d002a1f6a046c0ef074d004e5ec831518ae06045db400f800203cc0a0917b15fe49f40f58b9d02f22ee2000c0f30002003c0a0917b0025003e00089bb18ce003c06f80b920aa31bc0748c7f0b9a174494f8b910072462c3ee83df08d6065c5a2400f81be17348cb800101be49640078013979a05e45d7400f81be02e482a90590002044c5a280f3064e092c4d88b3f089e31bc07485cd0ba60214043917b253e49bc3d881710f7a02cc11381c517d208cc1d78c388003037c05c9055022a000406f80b920aa41644dd89b1011a04f42e685d105f600e43d8806b0f7a1f1c41b83df01be02e482a89bb0b5a319493885ab027a1c2c38b844f08d62d0c0b8808f015e15b400780130fae14cc29583e50b410bee00085ad01e6037c05c905520b226ec4d8813d064e17342e8926f15b605041ef88d904962d0c22787b10f7a0bea000c0df0b9a174462d80df0172415408a80b901be415482c80f3011a26ec00089b1027a0c9c210846304960c143d8806b0f7a212417d84b717164ccc5e444b7a0aa12dc0a088d922f612f436283b3177912de23c8b8d16f212f423e86c5169e41445bf4305936204f4193824b00d6212418244639822037a210c0b901be415482c80f3011a26ec4d8813d0b9a174401c806b0f6a21243ee819715b60c1606f9055168612f436283b3166d065e0b88196800326c409e832701be41542e685d124b20f7c042846b24fe092c3d8806b0f7a) (ReplayFast.packedGroup 6 0x15e01f8057052a23ac9a6837f07060ebc1d2890111f20e2c1728cde80af010401f804300ae096466988eb06f22a9c480805b81263caa02bc03f075e3344172805911f1008600f895504f6010401f8021193a015c480816f11f22a9c17088eb19360ecc9a64057807e010464e804307160ddc64f83c711f10086020803f07620e9464c8c9f052a0e2c475837f1201007e13d801b008200fc00f80790522008402c88f900ae23741d3822f0366251402d891d03b6044464b8269074a327a1d3c05704f623741d2838f199502c6088891c80af1e7402b8021052201dc01f807b12ba02c411787a1123a15740808ce8816309ec02b805911f2257439b82fb1202010c1c8838f1cd5015e14883730162015a010c02106e60e9c02bc05711f10e9e010829101630b64553402184f61b0c00d801f0086011403c805911f202c4010894512ba1a2c02d85f10e6e1c942fa81db0c321bfc38382fb12020e4418e83270eba22cc182cef922010bee15e90e48163016447c827b0522082c35487790d0e06cc81180b10fde20c478382fb00860e941d8838f1cbd0bee217803f0086011472e8cc90dce1b74229847112150a46148803f00862264475429191d60a443ce895c852300fc021827d112e240213ec73706e609ec87282bd070623e213dc01b11e509e6021804526ed09de01f8043042e0dfc90e427582224d4a126c6ad0c6d016e345805a82df0104021809306fa3caa02dc043008a18ca00dc91d00360104021805b0726430c0b788f911d609344a288dd0222365413a8361226d09d67ea805a849b006c396824d1216016c0b788eb218623e448e8041007e237408880ab194e017e3cf858c80b7247400d8041007e010c022807900f6400c02d88f911ba044413a88eb0426403407993df222225544a286430d2a017c48583cb1b9509d646e88f9008200fc0218227070a365464e894501561cb4126890a849f233443e9420849b010c02286910be9092e34d86c882c708741ce91a881e7010c022816280bf186430d80f280b7006c80188f906e63c24480837500b623aa010c045128a17b44aa401b8042006c01f8043121623ac10992d08043257400d890b0042017c465824a80bf24744ae801b1216093c480839300b223e401087370e46010c022807900f620c4437827505764b544a68485128a017c34885f10f42093213ac91d12ba016447c801b1216093c480886f04ea23740888373101a0e4c10e80210e6e1c8c03c807b05d606cc167894504964b542e6805f11922534359852325e624ca13ac95d0036242c1278f091201093e02c88f90042092c464881b2275093630c8ff9126d092e01f804526a2254c4aa93ad122900760558111194d006e13b895d123a092c29a892f049e1d4c298827512664814126807b003a006c46e80ab11d605bc9ef815d116109d64ae891d049a008477d886b119e4d4413a424b849a24744ae87230496008439b8043008a40344aa93510996232c4a2886f0d2650e43ad4277849a00844ae891d15c20404a27827592aa4034125c24b11d5093603b807b12ba2474227803f049a1574080858d1a0109364ae891d008200fc022824d0a6a24bc1278ca909f633e2127c02112ba1cdc48e85950b1e245449986a71f310936126807700ea00fc00d807b1a0a34042ac859501a232bc0bf8c8e849b00fc2de85b31a05092e05588dc849325143118954848b012c829423b9e0a3c644a941d9859e4c220dac5c51ff5069e1188e60832f14dc39d875e82df0dfc02d402180421e5c4b241638e5a4282010c02112c9045664e81671b0d02f609d8dae804302f4010801d00360572010c02112b9034e1f38f7e80431e644aa891d20ea247403a803f0042011403c807b0b56034c43381150c8e19249a58ef126ca3d0c49984e71df61584485842f2721045648e807700f616ac2ae853b022a188c72983a102fa3b3208ac043008a462408a867d0be2251208ac07900f625344a287392412017c25a890a81a7247443780d30e7218847fc40d38a761c8c069861901e746244a640d387421d84193894d03b20c6a05ec35b12c902c62e287af0fda408a02fc043008a1a449d485f10e5a191a02ec75301260b1c292405b85464d3202cc2c7066a141a02bc093058e4f3a023c05300a219e43378290801b0edc035883722fa0fa2004c04d009246746f88d2b00ae00240068cb100b2016c34686911eb6011c6f78e2500ba37dc11788e911ca03cc2eb8e1d08c2384a02ec0ef27b9016e02b919d00b61a2c069805d1c3a01346f8805900ae016c3458f5b1bde0034658845511c6241c11785d71bee1b64712405d809a37c402c805700b61a2c7ad8def001a32c48ce841b0dbe1b5c1dd8df71c4a384c11785d711c9016e0248d2b233a016c70e80f102c5016e02d8e2501e6017202dc05b00b20034658800900ae0124695804d1be207e42f085e31c2637bc22a88e3045e37dc07782b880bb01640068cb111d2242405588d680b701640068cb1009a37c48ce8f5b008e37bc71280f3127e24242eb81a70776384a02cc00d1962015c0268df1233a1a543478693008e389402c841b034e3874079890880b3015c349868f0d2a0124695919d0776384c02c8e1d01e2045202cd19d009a37c402b868f0d26011c7128695001a32c407984551211003600480570092)) (q (ReplayFast.packedGroup 6 0x12d44ce494782ea327a4a2d327119924fe04290b4840b07fc102827a927b0af40da493b8d421a6c5114201840207f412c41d181ea090404c81d0911b1a0443e9347111924de2768599280d194632a86511f41118610e8fd5073a011c230492f8b9a1cb438e4929a112195a493c6570f161e34435910e915f1a4c7ab4821858e0c2232bc8cf0f16233c3c689370d4e195c37a88cf28e624bc2d58785124e20842af89290b4a22bc767839d14b524a649b88cf1f5651cc4978b1d0e7e24a249bc8cf28e624bc3548a28925f1e744679117125d24ce67a82331cdd24be3c5873f1f563ecc3c686a9123924a67da8ae8924f16ac873491d963e2bac5158fb51555245609f832c922706ec7d346d183e64dfa224c42909c5031e3a886b70c2e3ea41fb910903ae07e4a0387130fea112484984a9085203c404f80891de61b4480b8691018d242e14a931c92131dec9ec490781ee48e483684e0887f10fc1e14901817e0304014910a91f31a443c1867b1f16088c90f803491e70d043a388f1859e3f4a477c09702b922e645c8f95207923ae3cf895a83ef0734449401b803607da474c01b12251cc600d873091cf006c54848e580364bba289c01b0a250f5600d83d491c7006c7cf436780360d9a46ec01b22dd236600d90c891af006c94548c3803640ca451c01b25d90b3600d82cc912f006c7a04875803637ca421c01b181120c600d8fc0905b006c81d4815803647c2408c01b22bd202e00d91468feb006c81847ef8036412a3eec01b205d1f6e00d90068faf006c77a47c780363c023e1c01b1ded111600d84448f7f006c7cd47b580363e4a3d7c01b118500d600d80348113006c044434b80360d2a3bac7830f0205823b8c01b0d1e46f23b0c39102b91ce612f8219042e0572399c5d91f2a50ca375c6a70e7e1e1c78c8f288dcb16ac55246d98d0e505236bc73f1029066601d819881971c8406545a18d621682290c6770a410a4605182908d931c4c06f407b895e01ea342c7832139143e354850e82db1c8c86740ff81fe05b20c3c0f1030d07661ce81d8803308cc00c46438e9a251a29ec39b0a791906169939e8c6f024c8584633812620b2184c09306110c3e049830e8617024c185460d81261cca004c04b00110a9e04987c283a70e5c15381d3050d182e34691f68beb024c83445f187122c02280c2130a0117b63be933c8bd700ac9d145d59cf23d2a2dac73f20fd168621e939c8a471a348b145218cd241ca283c6932199137639087f489b7024c8e144b7871e21d224ec66727ad126e39f9018892f1e0495c41338e6e4a72001c1330005125601e907688ff290c000447d8d024dba1dec3bd067111ae78d936c87430e8435e90ec88c71cac89a44618036056c3378447274d114e00d93b71fad11460a58432878f0f1c49d442182f634a220cc15721fe3f7a1ffc6610cce128a1f4c6ff0e0a14aa1f2c3911d9d0f1e0c888e0877f1d1429543bb80aa13b474043a79c3211f470e434383060604695430d9ade05fc711430589824134250801723210bae91393b08523006c1108baa84a7050c94682530e8a1552129c143231908fe11f825304fb127424b867a82db05b4546427b81260c3213cd02b01aa034427084db013e1acc60542778686456a134c08100fe191a124c73b0d3a0f9c31085fb108611fa11bc31b21ee0c7a108c7370e7a2bca06fc14301bd05be33f873b0a6e4792079c73b0a6e47ea058c69d10fa2114257908a80f710c434e847e80f31a0c1058295046d01de34a8219016a097203ac21d051101661d4909a808b19843388260808732b40bf8c8880830a54947401b8036259446e879b032224da01fc17102ca32da010c2cf0649007e6d1817119a9006e02c88f90162008400f801b00ea01e401f82b9008100fe03b895d0162007c4aa827b0d5200fc021804501e605bc91b8945119a1a4c43e85f10c321b243668681095647cc485890108e209f49a740778162007c00d8075007e010c03c8211057201dc13d8075003e006c03c8211057203cc4aa91f300f6240203bc373269e01da108c0b10042010601f8043198e01048058d928163008400f895504f61aa4149829511d64d341b9837f11ba24041c5820f057a0bec3c486eb101602c41754021803e255413d801b00ea010401f8043008a01e4010829305720ec41d9934f060e23e403b895d0e6e1c940b789450d2617c494a8619042e24041c582fb05c24a720b7d1bb01e70e2c8f9890080ef007c4aa827b0d5200fc022879f01e624dc4a280770cfe226c36584ab096a242c34a84708043007c4aa827b00420a54475934d07060dcc1bf88f912020e2c03dc8a300af3f9c46894728043008400f827b0f0a015c4ae87a30e6e01ec182889a80f705bc39b801f12aa09ec35487790086011436486cb0c32092413c85f100f6242c349845508a223ac60790c482df007c4aa86810d06242c475934d04ee09f4480407b80f6247438f88b310961b2436586190c4209e44a6890b08aa3ef448a90cf042224ba02bc01f12aa09ec354879f00ee226c02b89450e5a01ee0218045275217cc33e92d280ef09ec77c90fc80af19fc48e893700ee011403d86c90d96186430d85d70962253448a9109125e15542998e968043237400f895504f6010401f80430042015c1d883b3060e23e417382e519b9) (q (ReplayFast.packedGroup 6 0x356e33f868313f5047608e831e823304646e74d3d9a7a09ac7134a8981e2419a522ca4515111f3e04b81610f9e05726aaca6b06ee28fa2f0c5e10c7d352e13f8ef299831a044cd404382e2010a366c0e70d992ed65da8df6997b05ec6b94c9b9982059c0b28c9a9947328c65e8d88994732f40b38ca29a9335540bf8e029a8b21d418740ad815a33ca632cec3030635a25e3c0011ffe2f1c2028c649a7315b48574d31812e23bc963815e82333a9408c8e709a5b0b5401a4d25812e0d840ae4d239e4611bc9d084f30846427a5ccd0e11731348634a825e9a331984a0c4d13895e26a22f8c4e90be133360fe908493a327440bd81791a352e3672581651b9d251e9348b8c884333344a384209a1f39540bc8e229a0f06040c18d1e99e304847b280291066340a677ce4b02f2386a63acc751c8a05e47084ceb99e205c46e14c9999de3a3a3e6c7cd193205d46d04b9d973a35ca669d2c91f2d1f360b8817319a5110e237802d08861f32053c443014d32be6578ceb02ce38e2657c169195d331e6ec81711a0d33169828384995732ac6628d90807f331c01f8167193133160b88cc4997b05940b88cbc99b333640b88da49a13198c339846c9a07198c3398474838b071418549a1a6261b144d041c5838a0c1a67cceb302ea33f2677c17519b133b6163830a98131c6438b8c0899bf21d41854cd78f2e1e6c2a94cd588d21292668c3a50f292eae0258baa999f020403e8558999b251c6f44bdb97f22f6c665cdf702f238ba5e9cbd317b2396c0f58e8299930bc45e64c59a03636340b38ca696eb31645ba4cc7807e360a660ccb902e2361265dd32519de05c46e04cb782e605d46514cb1810e4662655c16502ce32aa597cf83165e05945994caf82ea33024bbccaf02e235f24bac975096a25da63ac17d030237b2548d257152102b6056818318e932b60b88cfa994304ec7b942618056071a0fdc6630cea09820d2c1fb034a0c448ad4c9f8cc619d412f4c9d9a0e05d475e4c97869202ea64acebd02e63762647c667217922a633093e6825f1c94454812e99174cec0ba8173194d2a1631186211509268672b81651bb126463618991134212c44c64c7f8426426263bc69508e531d60b88c8e840f24cc103808898b7316c9d54c6b873e448262dc51b230505ae12a816a98a7460c3234bbf826a04ec5df4b0f826a04ec6d6482b90564ca45874037807200f401b8ca0979b4bec0d28bcc862706e401a428d86261c7433a828c82274aec08980d0989306040bf8d5a9757013c5d54c39987205f40bc8df4987338ac0c08ddc985f013c0258e1498472d6c6b849ff8c4627fa609c445093d2f4e5ec8bd281c3039c070403b807200ec01b8c94982306046e34bf99cb205e47124bdb8d8a2fe25d3d335174d2cde0008259166e301c60b89bd17b5223e70f81811d8d0a36146888e981f06046fd4c0b8e9a08da604c10d0f692fe672681791c392fa669281831c112f1e01e80e9178d1b3e07386ce97c705e40c08e4297c34b9c3a5918317c12ebe09a8bae97c33dbc2974bd983de079c0f68bcb1cd12f4e5e58bc8979b174c38e4bcb83ba48c44944bc983d207c47314bc7881a3ffa5dfcd9f0d8a36d208cc1e905ca04625ddcd4b030234725dcc1f116a902f609e80bc976f379c0c08e3e961b370c0c08d7896032c04586818303023462070c0e101d2335a06ec0e101d203746464bb582fe35225d7c13b026235d25b2c05101da0222367c0dd01d23512056cb65015a3422366c0e101ba322a2adc42b0ab5192e367864b0d9904de6bc817f1a25046609b811906650a2e10f9039051503e607c8088975b3b9c2d68eea9757012469149bb845e26ea095c0fd02552e760bf8e24972305fc6bf4b8982fe32c25bcc3470f452da6098813d1af52d960bf81831aed2d8e0c08d2c96b705fc0c18e1096ab105c94340ad8302343a003c7bd000e02b25a8c0f509c52d3e3469436968b1a4c3968f2696870ebc7bd4b418e2a1c2418f4b3f8efe1e042d14b398cc619cc2384b2d81260bd438e492992522cb40f781e11cf92cb64948e7703ca3a0a494c1e303e207b473d42e785c60b9c73248c3859e230a372c4e70dc9229e2738928822b04540ba88a68f5b1eb48e5411599760452586cde302fe34da580c17d02f605e46904aff82f605e46954af38ca2435a572c6210bbd106621a841895bb024c2e7875122352b6e1098ac18b9a1a4c33d4abba7aa202a178c09305e12a9e081912c954b068c0e14a9383e200e409b918a952319cc33584a2951b0274051828c94b700e456e4a4b81064fe2521c7fb22192746698817f1bb927368598f0d0f4d251e0bc817f1a7124ce029831a899b014c0fc808882ef371c7568cf502ee24ca263c0f120ce0e4c0b04233899a131c04441a79cda069c116823319b5069e0d38cce9267371c7568e6f1266274241cc83902e6251a4d0c4b5095a26924c8c9cd132212bc4d04a238e4e176a4f2cced02e236fa4e8c2e712d926f611989bb8bae27ea4cec03d007600dc6664995829e24a24b2cdeb02fe34ea318c5d7082218c213fc27f205619ea4aec37705f525667358ea105ca36da41cc8391b6d071616581c4918f41c431086ed118d1cc6225873092ab1414049808303fa0bf418545fb8c36441a285c73b1f0e21bc87c85fb0a161d6a4a6c9d113ca) (ReplayFast.packedGroup 6 0x7ae0f5863096db085401a4b699dca16b477441d183a2323a5abd3870e8e4e4c5ab4b0d82063eba57fc7811f892bce3c08447272a1ac42bc810b1f5d2b860db850490cb10e4432940495272c240d78abc91071b4c4414a9194560e2c5394a4f807e07b464d4a499b4e05c466d49919322363c0b38ca8932305c40b28cc292cb0e348e88f0d222d235e2738af284f303c413c48838db619ea3f3cddf02fe34ca3c8c42b084e1ba2378c6f1030205fc6af46f19c1a060c69445258a4a06040bc8e408a4b37a40be8e0c8a3730446bf45178d6212a2252c4271ad911de0008411080a31b222fca7114a20bec514441d8e4a1c8c51c43dd874a1d921b7cfe70fcd0cc6028805509410bc60eb8034850f35bc0bd8e5484a71a349e341a98f3a06a2103c02b27e506a6006912282271a9c344820d23a20dbc7f386f1208103e6287906a801b0ec4006402d997a2f5a006c3a5075e293c016800d0d8603e408987a3074a10ac8ac83cd0106314a089c6c301f200343d183a5113e161a07cc76f005902b62c0844d11ad029e57f896480870594021407797aa05ec5b9402d80ee02b4016858d001900b636180770f4600b42cd8587001900b63618077001a1e8c1d28c5b25ce1d2c07c80a7083a146401683fa814f029c297402d805a4b5c05c883306fe4d1207cc6c3001a1e8c3a583a50f2a11dc5f080a789da161a03bc00d0b1a161c22087450ed213b43c080770a9e029c78885991792098c07c838505e20cc49a2815d046a027423b84a481f316641dd87450f023c4413184ed179211042a8854f0d2a0cc49a2815d08e2027407c40a7874a1d143b98f67001a161c05387691fea0e12053c00d074a153c2c3878104a601dc3b987550a12029c0d491ad20ba03849f5851b022506a6006876900ee16342c3837f0d2a110427687810aa21d142a7812b079a0cc49a283bb08e203e607c83dc82570e9458040a7801a1dcc3b480770b1a161c1d2837f0d2a153c3c0825308821d147a280a7235a11c47b7812b04c6511a095c0e10eaa1424089cbaf187231d4362812a814f00342c6877300ee0e941c186950a9e1544143805301f20c4444780b7040d01de00680a70b0e1e043b4874509da2f241d2826302ba1494163800d0b1a117c3b484651e4e1dcc1c2807706220c6a053c54f001a161c3c087690b1a119422f8f270e8a149427684410d8646543b98f1127d6463c1d2851b19920f0c05387650225029e2a78f1109c201b43a284ed0f02183c33880a711cd044e18d82cf0352076c4478384801b0e94089800d0b9e1b0c2e6863f0f464b9c28b40a7995a464c05384d88a2f354c79241138226003436183a515461e8a221c8dd063d044e0898a910e961dfc221800d25ae037c1d2851702c21e4467e9159028a26823c8c16106c2426c27e451798b246b458041139522110c006851722b205141d2811313420582089c6c308564564041864723064b9c44181130d2226446774517801a4b5c5488443074a4b9c5248d71209e145c6324113a5ae1dfc3c88113160126b657089ac95230034253c6c30f45110e00680ad8d86354c1d292e70f450036006876f1e4a00341d287690ede1d142a784a70f0213b478a80df015a110a28bcc230d8a038a253c00d0ede1d141e383a50ed229246b892831b0e1fd428b809d094d29260be81791c1902f609a80bc92171a0c4854a0195222f4a4d0c74d18d522be09a8b688d931c3436448a38c7a22ba136c69f04d9223e10991108c531c8c3144873873a228a221c4ed0f0221cc4c88f230662110a439cec30302386a095cc2f111e2c340f7812b181e3a8a221c7811a46110c6c440ad99fa0cc44d0400d8d86153c05688730aa21dcc6c183a508f2000401e8c85182a309462881ef027610445008061091600346344a0183062db2439c4d923263612438cc5502fa2f52056c87101e202b42458f150a9e29243a2852f09e244ac687487190e2129e1d284a690e3145c3b491fd015a0e9478a880f82c22c02056c4ab0a9e1b0c26c8cad2326203c0568a008fa329bc30d8a6c815b146c3c0874509da3c8c06f85510a621dcc6c183a50ed23d841318bc90159038e6a181830302346a056c745015a13b4791815d0116052422093e50d9a0dcc3b28cc5044e308c3e880e3139e16bc439887110363be421990fd13151f463e88d4281c707bc071829b19c2329c67d8a931001015e1c68056901f1b0c65687970b4a0c323e8c1831a8d102e0b38b4686631c741318d24825700e47ba8331101e1f440958e1f081638526c4c263179205726c3cbc902c12d8e5ad8b6280af015c1ab4a019e2a280426c400d809e00326c2d1851a05360e3b79158995b03c45694bd38ce619ac2524bcb97962f4a5e4c78321bd2efe49492291791227644e85da961f2efc5874a85995a3732522ca851489092e7c48f8d049535ee2e885cf0ce619aca254c83990233e464191ac9ae335c472546618cc219a414440e981d2039c74d4d799d7605a472a4d779aee35e40b48d8c9af305cc6bbcdbd02ca38e26bacda71bb61b146e84d739d223afc3628eb499f334140b38e54993333e464c86c5193930fe61f816917a135c671686c51cad35ae4778c8a9ad33a246454cfd99b2331c3628b8d9b9e05c467e49a193422e32457c1bf115d03e645781bf04a203e2365d1b50d95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c39691f30e8e098c477873881f3026407c81bf16d215dc34a846d0f0231dc8d685a70aea0eac3d191970946074474241bf813203e43d183ab16d215d43c0835d037e040c8f988ee86271d9c3b1871c85ab071c12c41bf813203e45b485a70aea15dc1d5878123e61e8c1ae934507be1e8c3aa8bc925ba23bc8ba8097005e020403f8cdf038e3a1425192cf04c61d9c07d8191175a3a64362811881f742e44f140f9813203e434987a307561cb445180fb037e040c4ed8739249a428a0dfc4410d2606fc964857909ea1ce49268097062642820dfc5a7097e13140a3808881f71cb4349878107fe1ce43a3826281f302640df84410d2a1e8c1d580f902061ce492688ef012e085c1b2853f11d20b543868743006a15e4649843e81f306fc1d580990f461a5422080f90aea13d48dc8739085203d43e791931a624abc35b91c881f302643c081bf0f461a542208387029215e42d3848d091217541b384bf098a46ac33d8e79006200bc07d81090412337c87d81470e8e0c8496c8263200a077422f80cb07463af47548dd9192a41f48d240cb8e3e24ec06588c91036124c64a901d0fa22b9c82480f90c362932249c81b131241244c2445f963a2c9c39e89e32172117a0dfc099127e0d148bd83ff0756096424988a90e361c348dc830b162e0c440df922289270ffc3c0835c849f093ca3943ff81ea45d21aec1d104b10d1604c87a286730204a1841b5a0221de419c838d146229945368a5f0e7e4e9427285330366232c0da82db1ccd0ce61c689f085d727bc1ae89f0846f1d1c11b41d18e8e08040e88b568403024c88d41d18ece07fc3f241199dbe3b4c08c84fb1b9d06fe3a382d10641068e0c081831a4d067609f8bb8819724ec3c640998f02032c0d18b69102a169c0ce81bf0d1a02649d041bf8196068c5b48815033a1f0c0df80cb034627ac1c887fd071e06e678489788347032c3e181a301961f0c0ac81b910623c5a0dcc0cb0f8620540ce81b9037f425c62941b981961f0c79f8b1b0f3a25e44f389eb136e14ec1c783911d91067634782b11f62169c0e840cb8f0206fc5b4819d0d1a4e8406580990b4d0686a1a922681331a3435885230b4202641758492819706740d08f2309e613d4386871b08821a340df846d27421e743c082b118ca1f1c05a86ad1d0a00d40dc8ae1257a35dc4ec89e7138226a406589de83431e040df819d0d1a4e845b491ad0882080474481a084031e040df819d0d1a4e845b491ad08820ac40d0c68d08da4d142d386b104a6128c19c93b1092506760df8b69033a08040d086051aed06860df8bc916d206740d0820107fe25ca0d0c19d037e06846bb83450c0b2404657434596d2080663285a6834306740df82010f3a1e0418b871b0e1a0d144aa85050eca0ea41d5832103423d6c9d881da868b2f2462d8972840331941a2419d837e2da43c08577033a0aac94492e30402322c9998397076908065b485770f024a243ce820105560e5c19a83b487ff26241cb838d0ff906760df8b690c0a4b8c0ce8c53191645ec081808500fa169c2ba87810d624d147d7906707fe2b741fe419d8dbe2da42ba878103391b7e3ce82008db71ff4369c38f12f106763ce8b6913d61d740ce87fd0d163d740818c508c0b06fc3ce8b6905621b4c2d3868f0aee1e043588e8d268a3ebc0818c8b25ba128c98086052762183413146d3868a1a3c0a4879d0f021ac473c93451f5e040c26789e713d625e44c489850e6e08d615e88f4837f06fc261823508821f52318c02b1eb108d60df81a38c62134c26b868d08821e0496485790da61b84441870509ea39e401a8215034613f411a92b08c63130c2d341bf8f0206fc36d86310ee215ec382870d05fa1b7a3b8c6db0b4d1bae61189c28dbf35dc1a246db837e4e54112c48f084106fe0df863122f61e0436d86d31cf208946458344899f0cd466f44c9a0fa261a1a2c9eb138226a44db86eb133508968229246837f132426781bf072e0cfc90c420198b627aa0dfc4cf22ea1ac42238781037e080496485790dce1b6c441871b0e1a13d43b88e79044a1412100c1bf099e45d426486b1088e1e049a28201068a4ccc0818c550dbe3eba1a2d345068906760ce89ea868b1b6c4418e79044a35120cec75d15ba0672100c68f05621ce444c8e79020606f466f834525b106fe0df86db15e506fe26784c90d62111c3c081bf0401184ea17867a84031b9c19f8c54837f1324267917513b61a3c158873911322bcc2448201037e291c96c42018d1e0ac426791750e7200bc358889913b6322c0e38311040207fc309879d24320e1c0cec9b7133627ac4ec89e7033a277a635c309238e1c6c398857e98cb1ac4223868f0f8d0cfe19f833d0111316e4c489e712e225944c24c55876a1b6c4418c511cf250ba3fecec90b5a3b0a3aec38d071e283a1aec2bd1f0a504c1ae44698e6e1ff43ae41d18f0215e45b4866f03a211a2523c33f028d28864bc9403141d032e29b80ca81f329b451080f9148d2afe8fc8097157d159e34d93d10acd314e4ed92e3191531462d386b10ba924f63be893c984714cc75b4c118d36221211dc53b04752c5e58b8448981f0b1c19d90f30e8e4e5a18bc57f0af6111c2d342d585aa23a40db92bf062e471a5f0ceb10a1a38125e4ceb70b5a3aca5b9c4d709a60222318c0852855) (ReplayFast.packedGroup 6 0x6046f2423782fa05e470741bb82f605e468f40a3a1822eda022cb911a2d00ae01580450b463202022c02b1fae114c02281bb014608d461e41bb80020f146819241046e046444a8abc8147198c33a8719157e4c7c15c823724fa27cc64f4045805619d433986630cd6125c7eb85a700020f1402280a31a124c3c68140a3987a114c7eb87190e061c5c38585cd0b9e174c04d81bb014649843ce8b170eee0d1c07c41bb9916314c999917b09760c22051c1bb18f101167eb8001078a1c0c331870b0cea1c640518d091a062d3c05b84bf24821e8c1a58f1f008a1ddc1d5925f04b5028e7eb87190e061c2c55f80a30f463c7c1a3923f22f5028e55f86750cc64c7c0de866b0f3a510c15883ff22ea1ba404086fc80570abc051802b212e3aec8f9822485eb2e2464842eb9ac205fc70742af855e028c68742b9866a0c2a157c0a300560abc11b8ebb1a0a05d44e742af8056028c08c8eba83a3188c2fa41a7871a0cba051c5a30146069c0158781235a32bc4e741a78842028e01580a303a2168c2d38499034e05648cd8f090722018c1da833520c2322c4e741a78eea069c11a89b917c23ada0e8c02b0146074413bc3910de108d64e789f906f229aa0e8c5a30aea1dd498d81d104021d1c54940a38056028a08ccd55139d028e8f981490eea168c2d385770aea028c11a92890231028e13b91f3076a0a8c0514277a3e605241cb80a3046b0cd411a40a38eea052411a82c704020c2c3a3810302ba028c57f87a282330a8c1cb811884ab1864234424f866a091e0db8820823304641da423595b229ac51f8b0b143e1cfc11a4237812e23bc9a28103099d08964fc89cf06f628fa0e8ca3f13f20dd453541bf848e0ed20ddc1bb0a7614cc4df41bb936a14dc4d5409982d603d404c8f70836b04ec0988dfc81334254191402b80560264687402b8056026471181b503023b3a0dacb69098e0c32083c4d7067d026601585a2808b0ed40a387da80630e2c7c2402b8062011404c8781036a1e8c0838d77195e24042208f230e0a1c6c38684f304564dcc17e877712aa141403e9179069211b401590b6820f02640da87a3179200c402287c301f22de463580f9062e1c6c38691b901263d9c6078321072e178c31a891281f326244c2837512e100c60228099037635dc0188b7924a100c604c8045037635dc07c87a30f0200c42208f230d2a11b4382870d09e646e49b9917918d500c602281bb013235dc07c8caf0f462da40188c6b05ea0c5c2d3870d09ea06fc8dc40318f02048c0928031005e00a40838105010a020c03e857f06260f6405d934f168a071a07cc78101f215fc2be87050e1a0bf4042807d127e138434a848d0f8d06ee04c87a3068206d45b480990f462f2402287c30f020c5c2d3871b0ae613d48dc861903a231dc0dd8c6b1e3e415c0d6811f13c648f454586b728020ed41c389eb0d361e3412788cd096a21fc4c78a23132507468dc84f516d215cc386871b0f86181c5e48781037e13240e8869508da46ac3e391791d0a0eac36d41d18c3206ea0dfc78118d63c7c57090570482095408f8811247906ee07d84c90d3606ec1c383b505461d720ddc78d119a21f48e9899a836b011404c80f90afa08942d3411986821e8a022c04506820d12065c6ff0a3d011604c80cb16d21e8c2ba81b50e5a47f40da80450232032c3fe8b6901321e8c5e4872d0aea15dc3c087471ef218ec31a820120ca169c9a2846b0eba0ff404e8ee0836b032c08c83b516d215d404c87a3036a056c0ac92210b4e00d482f88931e1207d496241b5808a04641da80cb0ffa2da404c87a3179215d43c08747040203ec0da90648233026406587a3008a04620d3d1ad013a1504645411996d20e1c2ba8bc90f021d1c1c8820120ca03eca3988c910360e5c1c883ab070e2f240a48a2105d60a5474c40f78d0625c2065c099008a032c1da87a302323c243a380f703a21e040d3872d120e1a4435f835c834f032c1da8099008a1e8c08c8f0901ee074460783670cfa276c6b48c0f02323c242558989034e3aac1c686eb15a9069e149906501f606d434d894528e5046607b8e2905724e1c0fa827681970264022839701960eac08c87a301260b1c9c990f30e8e18d42f181bb21d504661c887810f461d1c3968f7904c618f40df88ef02ba00ac4ed81c31ad6069c4b840cb872e0e440228099070e12ac3d18c0f019618640df8ebb01f6356c08c41bf8f461d1c3c0876704c6057404e8619070e12ac1b285d50cfa4c6c08cd065049e03ea065c7a3181e1d1c07c91b9287e032c2bc40f98882111c26c40cb93b60e1c0a487810aee0d942d384890c1e117c07c86690d2e0c8c645898912d6032c4f540f98baa39e43094045813203e40228118834b0ddc52e41198f460ed415182ad02321cb47bc8635046d04668f9878116d215d43d1874704020ed415181a517921e045b485750f461d1c10080fb0aee1ff43aa9345037e1d9c13188ef18ee47644ed8d6b023225d41c7894c837f1d1c0df4045813203e43d183b507461cb434982af0f0247cc3a3917303a23de41318faf11de057468c804500563a4a1d1c09901f21e8c1da82af23e6074434a836788821d1c3c0835d06ca1f3c2bc8475077a46e21b2c48d0b4d0d769a28e79088507463a38449037f4e1c18f40f981321e043d183ab01f2)) (q (ReplayFast.packedGroup 6 0x2e02297c17d25490bde00083c50e161c5c38885cd0e0607f417b8bcc897300042e68b3d17be26ec623445380020f1433185d303fa3d62205c89d00010cce5ef819917ed0a3618a828c854329fc7db81e717b90a6e00083c50ce64a4c64b4169809e01245b34165800210342078c6e80170d940b2882b02d220ac0b2800b06ca1e7c3f492b705490596005882b24e64a047438c3d02e62e4a005c3650f3e002c0b281a9256e0a941b2879f02ca06a400592b71786050c092854f157200041e287190cc6174c3b983091d1601fc49f8f5882d34adc5e141658e321c0c38b81650e160d9400592b70e5e1e7c2c38c8082cb0d94005816506da00041e286730cc611c43b9879f0b1a102c2a38a01108e169a0b2c3650ee6002c4fa85cf0ba251244d88061028600041e28ab917361e7c3aa803d0e3217342e98a9d05b24adc79b87c507060c2489f80ed0f821ecc40b8333252103b660381691779002e00083c515722e6c1b2879f0eaa00f438587170cea198c2e785d1001605940d4892d0a9e1544939928100c214bc1fd8a01253603b48cd8b650542077477792db14da07f44fa8f7518350596005845306ca002c6bd916b16e205fc5d9400b86ca1e7c00083c50e321dcc0b2800b03524a0418583cd1a122afc4c3416580020f14339866324962cbc238858480170d943cf8001078a19cc0058097157a002c3cf83cc8017251c94083650ee6495c00083c515722e6c3cf87190e061e5c2d3847914024a6c076919b25ba025488e82651e7a089c227816504f603ac5ec800b0536201c4248b0f09712af679b8c9695731dbc1b24a9d86da0d92545d2dd14010d961a08b2106c927be000803d100a07b494848478f2627ba400c001078a211a3f1c7170e1614a4938866b0ce6127c921916b14f22a72005c001007a0a6c4028801009e002c3f18c1f17ca46bc5c54a7f9f6e300a53dc6730ba617440ad884294f32fec5b84a6d809a012c5cf41af961206bc55c4a65804a01bc08f4a638b0e30fa526cf6710420c6c3a893c2948f17e44924a3b9efa2c0251bc335104127e603980710df9102e2058bce93eb04c409d8ba290571c2c41549ab858e3d9c4d5831a93e32b7432349ef8e9a3d9a4f2c04f009630bc2d68e1693730e943784975967e25d24d5c75126fe09ea4c9c6710cee19a4586498f8ad6161a4c3c001078a4b8c9878d088fa31f4471949758b463eb42d34973859e1d4c5a147e78fce05ec0bc8d1c892f125c18f40a5814a15dc0af41db863648940ed401f803e1b1467b496b81c61b14304ccf703021822480cceb026e060c0b88c8c86bf0d7c37848e9920223a24aacb5b1ac5253608a856d191524fe05b858c922737840bf8d34920f064408c4901830205f46f048e99c0205e471a48bb8eba4232458c467248d228e3c983b4913b10142078c669133090456083108eef064454946db853e3fcc40087e3009e012400586db0eee34420dac13d036914863228081083e148244ac10311dd00360068cd68e4f1c9c0ba8169197d220e0ed88318ea60c82416c397253505965bf81651779047608e8c0a90571c645a1411d810604723dbc71b0f6d208e39b91e10ebd20560b88dc68fab276c1b68125010a1f52408cdb902e2339a405cfd11d551fce092812300fa479a3f2c3af19151f6e1d28cae8fab13b429385290e9e22c23e8c16902ea32e236fc6df1b6518ee31d8eb8887f0e9421f45238f064eca12bc6eb0eb2148a0d2c1a5146d090e12182570cf51f3e293805510151ee637f87050a511a9607886a4882f1ee420b8ee308223b42301c60304d1182665981711b0110a6214860904d11f1e3e38ca502ce362a3e3c17102ca32fa141c2830cf51ee620987b88f873a1466a47278e4e38da352c48b0d491d8e3b18d728f73103420a8ed88eef46bc69f47719d3e07bc7764417881e105c76a476382e635d2063c5cf018d1c9e0b38ce885cf0b9c6cb82e11b551c7e0ff81c28dd736ec0b88ce88dbf05c467146db809e01246a646d7824a048c1b691b08d4b106c27040d38e82034a31ecdd302e2340231dc5ad1d69188e25884808c27226c302cef926a112ee25d8a72899318142648a308c0b0dec1bb89f08beb276c80a45d58e5a18ec83645a18cfe22722b3c4e90acd15f67c6903c8a8302ac45d453f9b6205c467045239b52337228fcc5906be33ca1f9c5c70d4a2422119c23318250bc63a8938d25960fcc17844f394ae0dec50344eb94760dec4fa42398d060a54105823889af213c0b64459a7fe1fcc22c44cf90564cb2264c37706f227ba263c7370e7e298a262c25d070912d615e84b4825f0af409744bf85264cba25dca5312ba28aa25ac1110f71128e2e484eb1155125e9888324808f113422580470069036639380d889271d0c35c80b18d0202c223ac4af12ad11ae15e86d688d31d0c39691d688bf3c340184453972a05c45a4444999fe05c46e8444393ca05d40b98ca8887f0dc41c240ff8072429407f4429883e4b0c26643fd80020f1459c43df905a15fa1d1c1fd06350ae615c8a790a7629fa1b3cadb042649221b2c7030e161dda002c49f000a12821aec74704010d2e21284cc869307844024347868e05f441143479c86060c69d4237846e2f8c6f5434591523a3218bc6690ce21ba215cc5370a6629ea157c2af02fa05e470442af9c7a) (ReplayFast.packedGroup 6 0x490408d419980164a8c95387ca82832c84005801300be20042e6800b0b9e4b3441586750102198c00d927d04b605043e2411b87fa1612083c3a5075e1b0c000803d078a1c0c1138383179601844d88ff3181a06045d040af8e3217342e9811b0391006e0839257033211dc057853100be002c00083c50cd61c642e686630ba61c0c00d830b02ca2f2c3c886e9136208b40e481c7193e32c423388b10b32162200dc05f020e02bc0cc925708ee14c43358663028a26c40f187910dd2006c5f8822d08a62c0c0fe82b2845b0184331866b0dd212ac361800b000200f433a85cd04b61ddc3b68817166e235414e90fd0f320d420f1d279001619d438c8663061e096c3bb89d3182e311c5f7913d045a25b2057c70b0e320ebc0578d39063d02be02f810703320ebc92b847700161ddc000803d0e1619ac38b87190e22198c381833303c61ba4403806113ea26c460487dd011612943f9844f0f621ef40578b3302f22cc20f1c00b13a60e940f1433380be002c3bb81070cd619d438c866304f610fc12e83330fd21ba2199c71904f6002c3d189d3001a494c4c041998016041c21586fd03f2173c2e692cd22d1059645187a2820f05940cc805f001619ac33a87190b9a198c2e983cd2502041c1da830b0f261e8c4c286e9170a1fa412f81c8820f017c0cc8165079a4a042c6866b0cc60ea419986e909a6041a199c3cd0016274c0f1cbd702fa315a0b2c19900be1c641e6928102ca0c2c92f808e82cb002c0099281135a0ea40b241998332017c1e681e30fd21c2c33a8719075e0e941b8876f03f719d438c86630989078e0058777135a19ac33186e913a649ea0ccc05f0b0e15b40058777135a004c1d281658a5e312a02fc5bf0b7a017a086c00b0b9a173c4f0810c8237114c185405f80be1c2c38b85cf0ba216cc294816503c6151c5e984012486046c53c899e823716cc0b2882b00be06640f190d318ba17442e787170e1614a42a38bd30802490c33585cd0cc61ba49998eaf0e32046c18484ea83c716cc1fe87728333327c0fd927d13e505962d9805f1056434c62e9273001619ac33186e913a6321a08dc3fd001600041e285cd0b9e30d40f18c47148a2a1a02fcc5d1056017c92081990016046c86987a110b9046e33a866304b64a640de927d044e16cc38b870b0a52318c030924102ca00041e2866b0b9e174407690d30ee602d405b87b502364b642168401242a2b8c94d8a6d04ca27ba0ccd19b1731023e5c2898480bf4a7c41581650b56002c000803d0e1619d438c85cd0cc6173c2e98061011e2264371913f03163a24187844f044e0ecc5c28c4f066629b402f806b1092211c36184bd17fa06645f3484780162904423898491331c5c385882b011e16cc294809700c24a7c2d58001007a0f1433586730e321c442e685cf0ba61c0c869889906162f2c45f81c70622021c5369035093e2e545e3817322d62e9a45fc001078a1c6418587031796198c33586e900c2002c01e870b0cea1c442e788bf170a02045209035188e2e5c4d88173178d2266415808f012e0cd4146c70b0cd61c5c33a87190e22198c3818b0304b622fc8cd807f051a0ea4192484782e62e5a086c00b0b9a173c547408f8e2e1c64086808f1731012600580010b9a01245b58b5f12822d623f9c1dd15c62fc23b9c7170e161c643818b108edf153c0f9831c8aa3310c00085cd190e2d244de8bec86cb19d42e6866304ba3f3c4fd41e380022f7c2eb8c4680bf017c0f881e517e5017e61481e31801002e005834113e501362db8c80801720ac1b28001078a1c6402f804d1a12340c21380f50ee6002c185830902863a2a005c5cd0ba6002c2a89285039115460268001078a017c681800b06ca050c68480f51056198c38586750e22096c678400b809a0d9400083c50ee61c0c3b78bcb105601843ce89970015013602f882b0cea198c026846704be1dcc2a893b522d115461b2836d0f3a1dcc2e9882b0cea198c02f804d08ce097c2e681c9170a00041e2870306ca1dbc5e580610017002c00085cd108e25f41e4897a809b198c33583650fe6013438c882b0ede1ba42de830b256e0b6400587550e2e02e492b89b113c615444a387c103e2305a3f9c33b009b017c1fe806106ca002c00083c50cd619cc38885cd0cc6174c38187730ede1ba45cd8bcb0fe6072444c836d108e278c00083c506ca1dbc5cd882b00c21d5401e855116fa01347fe47f380020f143b9870306ca1dbc5e58b9b0cc619ac374882b00c2017c33a825b0fe62e1442347f38fe60ff24a3c001078a2e6c030803d19421542423c00b0eaa000401e924f11a6328461447738ee60d922e0c001007a261a02fc82b00be0d943b9879f0e32211c4a3836d06121e7421386750b9a198c2e985c116a201fc76d494790560d943b787730e320c2c3ce8946932f30f461282e31725251e21385cd0b822d4403f8dc90396251c61e498799423092423c6630cd60d943b786e900be002c4234947800217346428beb137a2d1a49fcff3046308b41188b3491ab04d40988b76913b00041e285cd009e355c46a44c584f61312423cf25000217344d989d50796265a0d4c54b0351205e46787ab0b5e273a403c2510ed91ece53d85868aa3308460186c5185104ee09a813a8a9f00041e2870b0e2e1c442e685d30e063e3c5e6413b8276))) (q (q (ReplayFast.packedGroup 6 0x4ce456a405f88520c82026c0011fe9012640a8cf4805b266c4f18681119a21f468986c680370f7c7df40118e1a0042007c1ed001d00661c1824e802b24b455d4013a1ae194c328401189ea21ca007c327177d002e6b48d76800f0e344e64001800201bc039800f0016157400a4001800e0184009800f001600041e2855325ae42fc2848011009202242138d09001e002c2e785cd000e42fc0168c85035e31c4000801b00321f241e584ad08aa268c5458b4680930004003802d190a104401e812d028605145c98c25176203f40f882448037006400580010b9a01244cc4019801e03b2008c0070026003c00590bf005a32140308001078a173c2e8810d0022113c6848b7309a62d3c096814507f6309463481f1092900460098011001e002c00390bf005a3214076801a8023001c009800f001642fc0168c850b9e1734000841125ae0f1438587170e221c0c5648ac31d3a187c5e682d9001624640038061136a0064008402d8016400200dc5cd0b9e26ba009c0070036113c007800b0b9e173400981af24c231e4030813d190202cc634802d0a660404076800b00ca26fa016c0070002043424a86e703de305200dc013005a006a024c3cb13ad00b6003800f0016173c2e68013035e498463c8c81016600043858717005a14cc08083cb0a562b7a016c001000e003c00585cf0b9a004c0d7926118f232040598c69076e013c09e8061082200f408686e7182a07bc0358837104a0f440168509222a18741f5402d8026001c007800b0b9e17340d79261190202cc6308aae8037001c007800b0b9e17340d7926118f23204059870b0e2e14ac15c4019a4fa1702009c013000e3212009c00b0026001c930800f00162a4a00acafd001627e402a8053000e173c6428bff18d23184523400f800e01343d0800e8023001c17c91752495003e00785b9000e3202007c00718f201840088015000e002c2e785cd0c7e321400083c51a1211fc2e180190ba2274c00d8595001e0fea00dc0070e161c6438885cf0e0640d4007c00f0102021404383b10536153c1b24019800e002c2e785cd0c7e321438587170a5631845594015800e002c2e785cd0c7e3214000803d0ce61c5c2e88fd71fd23c4c2a3933313b610040b48c2505b20672008c00b0b9e173431f8007000231e46428b9309f60432007c007187a0a940ba8aa7168d001e007800b0eee2384003400f8b7e19ac00380510ce601542d984a90e2e1c2c496800b13f217342e785bd248624ac4918925121e18745ba4007800e003c02f801507663fba003c007005a49f402f800b0022174c3318001078a006433a801b04be3d64043928d0b9a072416c81dd1eb6003c2c38c5f00c219cc38b85810a8e49dc000803d190e309c5aa8c7c805b006433a86630036097c008800f0aa1006e0088007001e017c005870b0cd6173433185d302ca1ba43e983af18be006c18086d703920eb423b81068037002c003805f0cc619ac008800f02ca1ba43e983af18be01842c386c30ce61c5c2c08547000200f46438bed184e31f4024875903d50046008801980be001c38b800f248202e2008c00b00260502003c019002249cc0038719011e0ecc0034019800e17342e9913f0022025438c830f001600041e285cf00323a243b692811f020ecc5c2897d12fe260c469861d01fd006602f800f000e0ac400ac00b0e1619ac85687a280230ec4003c001007a19d42e6866302760664016825f24e601840578b37097208c44fd80110822005400d85d70d862cd45bd829f026a1ffc0038ab0802308c40008bef172e2d3489e81e7003204d452d83c9002100b6381870b0e2e04ec2e68001078a1c4438c8199005a0c2c0f18bcd010e02bc188800f00be002c33586630b9e174408d86e90f4614f494d8bd307f642fc3f141e3827600b438c819906162e1433a866304b6003c005866b0eda1ba45208c86805b04ec007805f0e1619ac331802d1606046c3748b7907521e52016c1990276003c005866b0cea1c64331825b061e1db48cd86e903c64a044e9802c83c7025c146419982761c2c38c819905ee0e943b741998cc619ac09d805f001e0594374811b0cea1c6412e83af04f607ec3d9843e82cb002c385866b19a21e8a09dc00b002604ec0a0c3fd00be163209dc00b0026003c02f85cd0b9e04ec0ff86450856107c3f1413b905604ec007805f0e161c5c33a87190e064b6c39785868277002c7f240ff988e30a45f78b9717ae018409d81e901fd003e00789f30766003a047c30b22a6023a08dc05f0fd103b60058776812b002c8a4401b801617342e789fb21de27fc4fe400f8036017c005866b0cc6003c2a9928d0b0e166c3c887a2801f20ac00d805f001619ac2e686630282046c0b28c5f0d861ba4059840b01da003c3b680611d5e000401e85cd0542227459b893f0971003e331866b0dd21b0c33a8227193e096c17f9241012a05a490c83970332173c0ee937f001d0666000803d15622ef40bd8b5c81db198c33581410016017c415811b02ca1ba4059840b0d86317c00d80ed0eda0662076c001007a089c64f82ff2482025407681690f822ac208dc1411056006c02f86750b9a198c93e825b02361db459b84b9046225c40ccc3cd1785046e00d805f001619ac33a87190cc61ba43d1879306d2046c0cc89d3188e49ec11a411b80be) (ReplayFast.packedGroup 6 0x2ce5758c111651017e1cd86bd0546030c876400f820644aa004c009001e01663cd89ea80130004004800f0f3e162c2d98059021e162c0478095212e279c4db89c1131200de9a9802d871a4024425400f8012017c3cf802d0b1616cc5928781011e02cc081917b266601f40078036816700040538bf9235a08dc1d483a50e4e1d643e8408f824a048c4ed807d005213d4a3380d1014d00de6a880371739016602e87d4805b1e7c02f80090b66105c00f810322f6276c999807d025a45d40078d51173a03740f8802d006f1d64710402d92be256c7ba401f846e0eac5ed400f813a469a004c00913c60004004801f0f3e162c02f800f00ba279c2d5841700ca0cd41d880bd136e270446f88db0a6a03a43b88ffe801f162c2b5800e803f00244f180090f3627ac2c5879f001216cc4f3801f020e1cdc20e869b136e27044c2898909ca14d463d906a803f162c3cf80090b66279c09e81990ade02cc4cd89b7138214d483c8ed6801f00042c9878104022b7439a89eb0b26163c2c8800f005a18844ef400f933227a44df89a708ea2772004c05f003e1e6c00485b300b20b6420b8065066a0e941d88383017a03040708037001e2c9c1c68048801f23f407640098f361e7c00f805f0b66162c04780b90012023c5938049071a29c2004c58b011e105c59280b9006e47cc22183af07621b7c070800f0dbe02f4304851b00120c6c3ac832d24520b9473940b9882e1e0496e8199068e03ec2b7934503a6062c8ba92e3026a22bc5ce80e323121b3c0408227281e0ebc12881ef07f6366436d408f964a0ea41d2839101f604d412b8cba803f02e42c5805f0b661e7c3cd8107082e046c00f808f05b2019419a83a5076202f4060803712ce038407640c1858e0cd413d81af0181023e1c28141011d007e00f838300c9007e2c58781011e15bc00f82a302d2339452b8a7715da01840a28ad482d329546ba401fa11a05a40e9801f03ba078c425881914ee114451741e383c60e245198a6704ea29820f1ca0b143609d450b41dd945a0e2453a41d3a68a025c09a88ef22ea23741d78b43063601fc5824169874a04d402d408f82d2023a0a2c77d171e12d208dc58b212e47cc0cc811a826f20440a28cba811f04dc047405b87560e943e68cbb0d8a32dc408405986fa0b2402d830b03fa0ea402c8f69244219a47ac40b98f3e017c2d980b8839319bc22688970c2102e620b80b905b2019484b82c7066a0e941d88383017a09ec0e481af006e007c070838d120603b20e4c06507060e9419a875d0182007a0d7d2dd017e074c91986308183030403f89aa817302e40d7875d23120e345398a3114be29bc08886211bb5023e08a8ca319560ec404741af81720e1c2c58781027a47cc0cc8571021a00048f982cf23123c2410e83af16860c6c37f92290be6133c34b8283173902e60b4858b0f0202e20ccc8ff0279007e41c8ceb0762007a0b4c3ab074a1d8a0b2c01f19d502e600080b8828b1b143e641418886062c3b1408f8d8a00fa02fc08f0f3e16cc2c587810282017c2b7917b010602144f8405f800205040498781059a0514223941d0e1a0bf411580850106191c35b805f093d05160a082cd0f02029c11b83a907560e941848165023e00a40a24165800201f49ae80d101aa178c1428281051505161cb80d68283049409189db00fa00bc01484f50f5e519c81480a6827b238c1d288e482774d5c5924137a5ba0d1a047c58b011e163c2c5810789da02ce3a98528805b1a6c2c8802d0f0d023e30c879f011e1e6c4f189eb0d3602543c388cb10de279c4db8f3b1381025639b845a811f1e7c2d9879b011e019404780950b160ebc1d8837d070602cc971803725c64d142c585710ade1e0407080bd05b20b1c56e820504d24c0432380050806413c5d580ed8dbe1d5c52440b380021e041a391ad132102561d483a519d9023e2c58781011e15bc2b88095020e03b4059818b088502ce22192e3026e04d451090b9211a0e3c05940ed81da0ed410180fe820f023c04a83ab020d04de8ba92e304d20ce435c8ada820f0e441cb810701f604d42214107870e041c846813500c21baa09ad2dd266d041e2c5878101664b8c22140b38886000434d861925ba45d4477826906724cdc3a882630bce1f0c0598173026d03fe9108f0903b503b6798815924420b3c01a83c30852107c192875120c5025604783af07620e9404a40b985d646b4024409581fe162c2b886190f0203b41c28095017201243ae8107116a21345948ad514ae09d45764107820e0e245308a751e76299a076c58b0ae215bc1bf836325c603b4024810d023733945038a9900c202ac652410d871e28545048a110a8227b207fc58b0ae21e0407f9345070a02e4024810d19ca01846ea4107820e285a086c38d098e18643ae83f9042609a4537930b039a22b47c388cb10b6297207fc5710ade0dfc1b192e301da012407f8b27145e295c5038aad08b22a62083ca2d1e76286a07fc38f089228a450984af142103b60ad81d904d24c2c21481d50786210a05cc00122ea090c301831a811f023c08a92dd014d02ce06280af0e7e1e9c56684ba815f2a042578a9e811f162c1d783a5011e111c04440958d7e2b6c10982891f92127a047c58b11ca0e14044844d068e40a406b93df04d102263db858080cb0cd467640619652)) (q (ReplayFast.packedGroup 6 0xb267f18ef1043e0fd446e9308858710d42b342438bd20ef412142c1a5ae06a479b41e3891e078a15cc2591152323c1b3400f8ada003a159c3a71a5509b6105829504d9053e0a789950cae1bcc37d886b22ee197432a93ee854b06a4a2242a19fd615ea14fd113160d03e626480f8853b3eec84882a307262a344434155925e1cb42f9922f270e0554666429b89022114181428d8d024d6a145d38d00aa0bc2144c0050b85028684c80a101ad0a161c4838f13150a0e39b911722863fe200cc019066a2932140c575047d025604a89c30e7627a213fc21916d909f62d8800484f748ac25086b7289109e671d81791c0d034e42c80d284eb11141a9803484c7062c8158fec82270dd4089425d85864692050c0a1002d00162df800484b74f1444d4257a0860a140fd4001800225d2128c0011325093e0008522848b000482d424380022cb211fc00106b908c6000943a845b0004a3441a180020682115c001062508460008ae0840b000457f42018002080204cc0010131080e0008fae83fb00046a5416b800205aa0fdc00104fd07c600088f883df000411f41eb800209f20f4c0010d09079e000940083c7000413c41d380021b2202ec00100b9037e00080de835f0004473419f800214120ccc0011f71063e00091aa831b000495a418b80024a220b6c0011a8105a6000848682cb0004131415580020bba0a8c00123590516000912e82830004874413b80020c8a086c0011de502e60008f6a816700044604017800219ea009c0010e3900160028583002e004c4e540af841e4122009c79b002e00142d9879f0f4227ac4db89e713c61c8c39b84e711b6237c9a882c50026233446588c91096226c459888b10ae3e9478585630ac226a40aa81510c9a10ec05789c121b6277c9be8621265e067c31494210eb607849f640af8a6a16d200bc79b01661e7c002858301722be439b80af002e2a8442d88c910360434534838d21661d4c51e8335058e3d9c1cb883128be2872086c0050b0602e40578ab70b661d4c84b8391147a1b5c088851a802f160c57c8ab70e4643742ca8af50f422bdc310813b14d20e343a9810d11421f6409988c907c60734193881b144e41347b1831d1e42005c33883ab074a34844fb413b95ee2bd457c872302822334465888b10de4df49bc81cd064e0b3c09d41419fb62bd209dc753111102e6059814d0f3e02bc28480050b06113c2d580b902c205147288e4d0f4206340c7813b11923e9491d90e30a8504ee0a0813b21fe29cc9a88a708283142423c90dd028105160a68595027621ac46787a1224a4d4487f8a72817302cc0a6879f015e00143d08145027621ac46790fd1fb602e49a88953155105160a68509089e16ac23c90dd212e050446688cb119221f44378fa50ac6438c2b286ed0de6247c48d8ad1159628e4567864d26f21884997942106520cac3ad80eb2631050687e8fdb123a4d4458e413ba476438c54d410d80021d4c2c1816121ba084409d8397021a200c43886d7235a46ac1c281148277440449d84f7141903760e687530c7103160f08ab0818305342b140b38f3e2ca4002858315f602bc2d987a1164e031453b8753029e02cc67286d702c2363a059cafb14ee053c56a872301662ab421c8f0b10d221b47f380c081670b1c19a8a7715aa43745918621021a28bc0598373208e28dc50381bd036e220a059c3890e4603749b38a0710f202ca086c75328b1037622893f1121503162d98753212e0e4436b8ce50a35030643f869d0bda281c059d1730c662c640d69322815f00143cf85b30b0640843d080c501662adc56b8af915ee139429a873f26a2132c63d80af119502ce0a680b3164a2ba40608655110902ce0a6869b0166304439b93fb15690316810806116522bec5768ad50e7645440a68c7b1ca2496c0b08867212e0b7452b40af95e2213c43782dd0d224e140498a3c80131a6c3508b1c800b00242c592eb015e002400292eb078a1e7c3d0899b1382279c4db89e302da2144429883b117a11f479d89a90c3218849c689de815f163c0d740058f360012016cb1f07ce2baa00fc001028100163d085b3000a0024975858b0f3e06bc975858b078a02bc00f8b25159e29c45748737005a05b200fc58b018a05a40478237003e024c16683a507524d0c76e91c70e5d03160a2818a815f074c2b88447164e29dc54c8061155a052c2578e48800b000400485b325d6162c3cf813d01ba05042c5813d0ae24bac1e281d3212e00145678a5102762292002c58b027a15c497583c50d360e448f9819903c61cdc00287870892232c06284d7015d0016250849f000a1afc35b80ef04d204340b241e395a22a5c5298541140903762c5815b25d6023c999917b05b20df4861807d09b6033c8ba8edd1c42354406e8bab173a06743ac895a83a72c9c54c8b2915aa2bb40b6885110a620ec45e847d1e762ab4310849f0d6e2c8a0d7c7532409062e9758571268a0f64040842522ea0014827805b08860ec44b5890082d3029c96e8990828b4d148bd808507b105061608ff4826b05349a48a68825b060c6fc411b8d4218742ef40098f420022076ca7306f22812074c2c70641034695484848183053439b856510da21ac7f388cf220228a40608a711fb6076458e40c18e6e4404514838d1e423eac50193df163902e658f81d91455) (q (ReplayFast.packedGroup 6 0x33d20aac70f05e6091206cc6190fed02c63a882d3002500364d4800d0162036434e89eb13ce272c39b8f99136d03664db800d13d602c44f386811a2626a4218823b01b225c44e7873702aa0d9c4bc846103b209240118fe882ab00344f580b113ce1a0468989a9086203644b8898902aa01740d3898482ab1a0468980b113ce26a434e800d13d610c411d80d912e226241998979139e270427c802313be181c1fc40d993d6279c39b885b13d6279c34e88cd10fa1b1c31089df27be0a6c4bc40b1936e1e7c05889a90862344c0aa89d901b2277a0aac44f0b1a003436184d9016226a41ba836f0e8a1a746898681139e277c19f873d1fb63b946398619065623342d28531107613b442f83c502a902c61ba836f0e8a26a4689879f08621a74340829b12f21ae405888cd0f1a273c1c3835d04e90dd600689ea86df00344f589a91a262704218903d12ae0a6c46689df092625e2124c9df04922702006c00d089e008c2c6400d801a1e5c4f3400d93521d5400689b70f3626b43d489ca801b26dc3aa8d13089e1b0c3cd84d902023b7c006855325ae3acc3a5859b09da1eec5518f6d22ea06bc3338679072a0eac12f80f886d304042d7433387160a541994367852a0d421b2c87b12f10d4e348835286c707348c0435f89ea00d205cc67701710d7644d8ef9107e429a14ec37f05390bd62ca82f524010d4e21e81e8869b44ec1c6836e867f12c439e91b2829b053492d433787321aba16ec2bd05b90a2622f82888663320c053432983d60f4a0b2c16511dd0c76340867f15050c261c6947286071ee424483e883e707cc1d142fda00a0c6a164c337037a20820fec0f103f90ace19a831a84674f2437d838d218d087e25991431fb506263a68dd680b30fdc2ca82f50a4d015602c87a105921cdc4db87230a62278c02a85950466277c310875b0c0a22ca02ac9b705921cdc39180550a6226a442d88cb10de1d7c3ad83270c42277c3a788f080ab01543d0854b056614c49ef897900b2278c4f389890e6e083c1c58f8909be23244ec881b22e60db44c282fb20920dcc0a486412692163c8f684ed0b02253c03940558f3627ac15982f50f4215342a4854b00aa25e44f189e7131225c44d4838b064648da02ac0551de20e5c98491a90a320fd43838715043e062217ac59504650ace3d082b30593152c4f342b393c6277c4db89890e4614c43108059071a0bfa119c3f704650436338866901e20432144c6a90cbd008e2d985bf0b7a09b200bc023002d09fe011830284fb008c17e40b9804602e213ac023059109b6011828884ab008c13e424d804609fa117c02304e900160118004815b008c056413d804604f200dc023003500ae011802a8443008c19f41f1804635120e1c02303e106be01187308313008c0d741218046144a08fc02307a9036e01188e28177008c46e407380461272038c02311b101be01188c28023008c008406d80461fd202ac0230fdd014e01187d680a3008c3df404380461eba01ac0230069009e76585ad1d890096341826c80470f1c01380230b6601b4012805102ba01bc038807314ca070c021405191c201bc012805116020e9408f8d76808723840288c5906be322a013c027066201440538a6502423a1c021402780da01cc01380bb09c2238402a80530a4e06444908189122102ee037806d004a008c11080bb01b506260298055004a008c028834d056614346b381850312391c3b083288443008c01282210b060486028830c80a708bc029806f00e615741dd855480a7014c039806f045e47b42ac80250046485c090815c845f0094011822180a2057c0534053804601b405d8052838747cc7f0417181be0c2a06dc11f0085014e532804391c2014417a81710089009e02191f30f3208bc4b0896900a2010c58d88f70d5223b4029802700e20e3c1c88221059e0c9449989510dfe1d4c1938335126223ec0e187a70e4a233443f84851292095406d422f80860486029889280870c740218055049a25443cc89690e7a25a447b890511c20c244ae88fa80870c744708053004a008c028807100e624144b088f7008623b4158815d02961e641108951024223ec8b989490c8a187469e8e30824325844b4873712ba2382021c31d11ee0484470806d0046089c419890506f2083c012805102ba052c1c48451103e1fc43fd8353121a258c48b80c904e234d4644822f1a5e0c040218d0a86a723840368023044e20cc029805101564c84644826b19690486470806d0046089c419806f004a04841c2815d02290c761cb831c86a31a6c365433b8cfe5092199c945246d0cae7998786865301547608e0f0a1a3b2a191ca4311990c7e10583f2863b014c0288aee86270e347d9430f8d224e82184c05301d31d1c19d80e885230e4406b422180aa014c356914a802f3c440ad8159088e16643c086b10d16005c0f4829104420fc413a8a890a2d0c0e0848d2d02b90bfe39b91f5246d08ce8848fa903f21d3c35b86172262501c06384f10a9a08ca17ec09310ea004a10ac695042a005a06cc61b01b102e6049821904fe02e466f42f98e561be214dc6a701920a6a06bc47901ae12da062c0c90d5609c4062827285ef35940bf8e1285e331245f442ef8d7e409a172c41b23250b760a5805683d7027c0f541759c7605d466182cd82a2029a063cfb5018d) (ReplayFast.packedGroup 6 0x236c39b869b0ef2049c1c6824b1f122284099825b05fe07b446688cb11921024075813f10362454035913b057a20dc40290f90a16505c1dc847b25c9049e31087370d361de4327867f01ee33044ec9173130a0af41c68f8911962324285881b138241248f69348822f045c3cd8436822f045c51591f302621b0c17387a3037a049c8f98299052e1a7c4ad895f165229cc107814b03ca294c8b983350c662c540d6820115d61e9c14488cd0dde21fc2ed86c50c4a328475385b91d49080602e827702c235e20f2c377000e45942b48aeb085e3fa457c41bda3e619fc5948a73162a052c8b98a5312ba1bd41444127a3e60dcc5948a7302963cb208bca0503fa2ca44f38a2b03fa089c361811701da049c0de87ed27fa2a5c3d1849b0ad22bac8f68af8824f29cc08bc1fd0d861e8c51581fd13ce425c529837b071e0e4408b8aeb052a09dc74a83b11d59045e361838f14a60dec105869f052a1a0c18a873f0f4e0d443d1824b0f1e2334465895b12be2aac20a85ab0c3207340f287f110ae46049ff8359163e133c54b93170bf2045c09391510a2907f63cd8380837b083c1c586a90f1106de011937081a71cb406941b1872a426a0d7c1af20ba0dc2045c08b04d905d65ea8174835f087484c40c780b2031a0b2c78106be09f20a1c5911101014e2b981ae8037014c34c801b06e2112c22682d7006903f66bb8165191502e65e4856d0c7500061c1806501721acc34787990ce200041c1866d056222a494d8895014d02e61c18f9d070603f4158833500ca1e643ce868f045217fc647867701720c5c0d882bf036e050c2ad802a836f086433b81b7038206f412285890086080c2d38add0a4102e61c182b1045217fc33b8335036e03f452680650f3a1a3c11386e103fa1b34122831f06321b4405c82010782183a18fc7e1036a0b64361892913a2204c3f34229870603f403287990d1e090444a929b0002029a07ec229072e03f2185c1910d3628645048a1f0e7e001c507879f061628ac3c388cb10de4c5450a430b87220b3c185913714550c2e1c8832726a2232c4378a151e7618849128a24833b35440ce8e2084ef0954185827701c90c2e13b82d584aa108213bc58f02c209dc165c9731e1109de12a85950616163c210827702c1039e3ba80e682ab1e0c8b580d520ba42646578c5900fa05541b8425781ca1082006c98d001a2692108cadb05a9034e2348fa6809f1a2418f404b809e012c28a408d811a095a05dc2cb0421011e06985d8802719e4337844d0896343405d804709ea004a1abcc8b074a33ca06ccfa901b2442211cc20b0fe2223411c433f8e7a17ec8098fc684630af41c68356843708c410d8d0c84b71a6c12d86c680230044230857886671cfc272833285fb0e4497f82fc86671cac8354329871a055e0ab846a864751c495485fa862b0e3c1918876861741740724305866a0b1c9af40b58882160c34a80b509a10bce39282bd0be10b163cd8a98825b2eec0bf812c8117022c237413b82760ffa15dc7430c2905ee391873702f6139c37282bb058a0c9c185884b26d50ae678a802a838b1a2444841459afa05fc68a4143828600aa08bd1ed0b22111c3c085830d22485c8168fcd060a130423992c9012e042c1eb8145023e045c10d929a83870c2c31b81c502121a2c0e1426b945e0324556425f8426097c33282b884cf099c0b98da51b3a09ac68a42e780461e8a082cf4920c204141b542bf8d1a11c2150d221040d0a063ce87a10eed09260778f0920cd091608188950e71090e6ae8e0a805300a401787530f9d05be4d489e702de278a119c9271192206c32b886b046508ee4cd800d13c5080e2b5804283ff2cfc14085a2830b21dc46588b710ae061428841fb9eaa086405d832081fb0e0c07e41b1836233b20f0c6950651077627989ea839f147c64541a18dba06820e1c775040505563838154837f4e54150418984aa263a0c3c399031102b638d80ac825f16ec002411d8e9a0472036c77d025d0056036801482f71dec46b405180a2070a0b4c2e712b104c654881dc81cf03945e8817b16dd0396072815101ce04341d78b40821b03940868bd102a10436072919b01ce0afc0a88781026903f651b8335037d039e41680e58fb61492046c49103f604340b4408b8286473a034c3af063500e6361918e801f022c0348c2d1656171c0078c370846023401c894b1706050c06f87430e9e1562046cba51882039461d856d001e30dc2d881811856039c61985c90b8e1e4c60e85a308f212642848c31080e0fb441b808c81cf07fc5d240e581fa2e92007cc33082616b40078b8318822e9401c808d02fe2d840738c3b0a6204c4430800501c9003e5d2817902fe2f045b08c41001e30ea073c069185a2e94284850d210230c2034c0e70b921714034840d079e115459d844f174a4b740ff40fd82f22f02073cc3301172e940bc817f17822d8479f8c4080d300f45d2882f10521fac073840300d2103c2068411080a30dc6198c451862022c5c181cf01e207fa045cba50096172c2e480fd0f4a05fc045818716c1073e2e585c7028613340e740e7904a00f4046cba5009604c40bc817f03022f045b08c2b011a3014073806b03da078460c831517e907fe0bf8b6083631094410824303fe17a43a381b0826304c45d241cf839e2fd20d3c2eb02a2))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c0178753018e125a050ce0703023ab2049c6c305cd022e5ea8167169501de58090370de101cea399117164901be07f828480db01bc787404b820a03e201ec0e11e7e1b3201bc461033100ce15480cd05dd00963cb8776803319e401780330356179c0e4400f8376244a000c001138100363cb800d0f3a278a006c00113821e7c4f5869b131201740b0838d061223343fd800d12f2083c0748587039a4efc210400d872e46da000c0a113d600041a0879d0e7e003c4c4877d13c61a6c0068985057a0e343d388cb1192206c00c81cd136e139417c8333127a277c32d89d927be075c824869301a625e4298818480332624006800f00020d0400c8979072e0c6a00cc79d13c61a6c1c687a71196215c4c2815713960af43a383410e7e0bec47a837302920c8438d82d305a202b4039857f04aa273c4db84e50a6616d2006c001001e2624284838301d2073431981ad22e627641a08ced01261e744f1869b0e8e1cfc1c687a7236e23341cb887f12f222dc061879f001a18647bc80df0eea2cfc03b400d8cfe288c4db4001804a003c01b838300320eac2848037001e0e0c8b982c700021cfc4c4802512f20e2c35488c51192206c7d280a10f42008c0068161007a278c77e831d00da272201ec38300ca1a5401e93412536108201ec5a9014e461c821808a801b0004011800f006e0e0c3d082c70c0e00349b8823b158a1c3405a400d8002008c007803707061e8403282450d2a03cc0068f1303a600040078037070601941228695004a1e848b989790e7e26241c586a9118a0524079800d0b222254081815d013a1b3446588570a1e012c011860705920cd416c80bb0c920f6c5ce82f7007a0672079c479047502ee0a1823a80db271c0e889c4806f000439f8989004a25e44c282fb13ce01d43d089e28003273c00089e70e7e2624012897907161aa446288cb10de003c01b898505f601d44f14037a2e6278c07989d88003273c39f8989004a25e41c586a9118a232440d88cb10de215c007850913ce14dc00089b709ca3cd48438f3b030a17e44ef4001841e10cc8248373130a000451b4025801e26241518213006e0e5c9ef802513be50340e687330fb226a430c820504a6272c20c899a806f0e344c4402580d6278a007c0370f3e01b408e80bb0e7e26243be800f12f21aa41c59127119a232440d89e312e2279c14a899b004a0d5411c400f823a278c05d800f060a01ae03589e6801f02ec4c4898501f20e1400789e7057a1df44db806b2706453a036c11d01761cfc4c489e3136e139409489e700d614d40988979060a46244c280f9070a1864007806c826314d439180bb0d3625c44c4838b22fe0cbc41184df05fe232c464898513b218b440d80930d22097428141298f3e00da08ec7a1006f028401b87a3014227ac01b89e312e226249d288c9103623343fd838d227626141638747068246dc1908397039a0d9204ac7210c3a087a01bc50901421e7404a8989017604741b980f900ca043c4db803713cd04764db80bb0f3a142405080951312273c1c6878b1196232442b881b12e23bfc0bc8138817702844f540b58f0202ec0cf8165038202d2050c7970142262408e81610b56142466b89e7269214dc2c38e4e823b16ac284812919ae1b0c4c489e707321d3429b93cb135208ec0b7811d024e27644ef897926124d949ef83050e0e487a094c79913c5049e23c826527c24174051411d93c60f9c35189cf13ce14dc46340eba312277a06ec5871d5500966608075130a0dcc361898904760b1c51b864313d61cdc03586b7060a1d444bc917f071623340e8802513b207044b840a18f36273a03ac07505b203e44ef80a101ba0e6483e40dd870e262415e86c3246e4f7c3a888cb119225e440d90f51396037411d89370d6e27049f189b681bb0af491b88c9103643d44e588cb136e03744d489370d6e4f8c4e040dd857a48dc464881b21ea272c01889b702a6083c46787ab119621bc42b88cd0ff61cdc34d877d11b61c941388297053203744e084a306663cec86885cb0c5604a2050c989057a01d44ef82d901f21c9436180a113d64f7c4bc917f1192233c40d87ab006203ac08e823b135226dc9a480dda3da03744e7411d926e4d22075c98905b203e403a89df0e4a0af405093df12f227ac8bf88cb07161cdc3be89c110de1c9416c89b709ca4c5462688ab05c60db45c340a1a7be262405089cb0f36273c4bc80eb25ce05844d493490712032469b84b1208638f2075c9c10e7617c2050c79b139e1d2435a91830efe1b0c9e5859b047626a44e08cd71e8a1a5429b897901424f8203ac2d901f20dcc2fb862100d641f4075832705c20b8c1cc807507321dfc151825f02a20e8203ac5f700e903ae16c85f700d641f44c480f90e4a41bc9bc81cd116622f429e87ab12f20e643a6879b139e51ac4e593cb135226dc06ec4b106d101d6605811d063607cc0fc8d9a80d7277c310873701d601ac4c4812712f20e4c03a89a910b622e446689c1158e222c19380dd26f9049e88088cd10fa04c203ac06b1312049c22383930d7e07a433e8075119a4d4203ac88b10fa4df499781cd052601d2093c6210e6e1a6c3c388cd111621f49be81cd024e25e4098c90b23e625c2093c3930d7e0a7403a80f7097d03ae39189b680d701ac3aa8785094d01ae31085c711be) (ReplayFast.packedGroup 6 0xf9200ac0231e29002600380090b1e448a004c009155202e4593801514520084538813d02b60a42010c0151452001c02e8a5101722c9c15e9123015a23d439b8942802b001c02e8a5101722c9c0048aa909da00842c08fd5088229c454a838d0226280c2768581089a19bc3338753072e4f7c10d801480430084501800700ba29443a989e30dae00c48f68a9525c61504567403183222c1a010d1f301722c9c538838d0292001c02e8a5127be2c747d588c910360082004c0b9164e001c2768f11280e052458e800914e20e347d588c910360174528802181f608c2004c009145208740038f1102b2056c35f8f1500420fbc097812103aa08ba010cf09073a3c440ac815b088e07a435f8f1509da0ec433081d5006a08bc1f88465287900260038f11029202e459384ed280e2c7439e91011192206c0048a7113c60e3c3a9805d0722294436b80471b8d002605c8b27071e001c057805d14a1001e5748007145200240e680b9164e1cfc354838f118a23343fd803100422aa406488b704e629c41048f90804300c44f18007145202e459386a915d21cfc1c788c51192206c7d28021160e00240198a51058e0cd484b8a710296143c0698a370da21d4402480c115ed01263c0937102e20012019c03113c6001c51480b9164e1aa4574873f071e23144648fa500422c1c4ae8a710066164409e403393c6053457b4031800e28a405c8b270d522ba439f838f118a23247d288cd0ff600845838009039a00c4538839123e6425c501820b04e603245548a5113c62b3c4ed84e50222031c2c88dc68063278c0038a2901722c9c3548ae90e7e0e3c46288c9103600845838009039a0d3c4ae88b708a2058452880c301920dcc19a8aa919da164495b8005061900864f18007145202e45938ae90e7e0084538895d14a20cd413788c91036232c42780d3029633b4018810f0dde115c567402181722c9c574873f000e28a484b8a512202232c4278463159d00763cd80248013002459383990f2e2c940c38a510e9a001c514801d15ee0c941678a7107321e6c574874d27962aa43cb829f000e28a40938389051e035458082eb0ada1bc200ecae90e761d3419282cf05e629c2004cae90e7e001c514801d0bee278c0108a5112ba44041c78a71119a232c8f98893001221fc4068a03164a1bfc2428b1313c600cc8f9889307220c6c193833d1e9201a434892e3009244940e7406994a22c9439289e31fba4bc40d682ed008f04445674033912647cc1c886991f2219a42f7833d063500864f1801d0bee001c51486a915d21cfc84b9101004229c4466814b1e7223d443f888b14061bbc319917301d206b458984cf0c7e2c942ed9411012a13542ee8e590cfa2a545838aa9078a09547e6402182920cd44f1801d0bee2ba439f80071452440484b88cd119229c443f881b1e4223d40698a030dde33b451b80e922e6040c44a82b3035a2c4c26783ab0bb619f439c401d963a1d4400e82c728a9007658e8751001229c40038a2915d21cfc528895d13c500261c88020800f2ba406d8a5101722c9c39f800914e20e340038b1d27be280c847913a800f294435080068013002457480b9164e036c528839703b247cc7ea821d163a280c0ac815b13c623cc59280ef00d2073456781230a6a04440238aa90d7e00cc0c680b30d222a54055801d224a32a2034c39700d23c22077ca0314a203bc188901127ee072a077cb1303662c7459284cf0c7e02542428e75160e21e42c8885509aa2aa2004cae901722c9c06d8a5115ee0ca453881d91faa00240a4888515ed02e63cb879b0171036e06d8643164d034e4f1838301a5036e182800915d22c743a0909714e20e3446288c91036278c84b8a71066a0e5c790945b1405034e7908a02818f2bdc06089e2800f001c4f140b98eee278a056c14b13c501be6ac81831d59009e3d086e70f3a2a4c1d88281055625e415883ab015a01bc19b823716d2009c2c38285212e02e2037c2ab056e0eac0378ba90b0e163451d8b010f021a340f580ce80df02b43ce8a9307620a041558979056a0eac3fe83b30f3201ba056c3b105561e741d58553018e02b42c386f100c61492056c51d07561e6414082ab12f20ac415a87810b32037c51d83b305421b540e1806f21b202b2063c28107560ec415882ab056a08dc95b806307661b540e180c71309032e0858b410636032c2a240b9817207741c780270ada1ff2066cd4f02fe37ea063d3371aa20b8c02240b5a32e11a47b740ad82d20c1c4c240a1849a348204fc15104f2010c08a40898112008c22085868113027c01183af074a02242c3409f84f2010e0568237075602841b980ad0046010c06380b5013d031e0c882248087054464788a90b1a348410a8042813f0284011858d06e602b41d480a10046027c0c8823481771194046409f82a2323c1238d210087027c0218586816b036c2c340ad86e602b405a809d020605741da90971e9102d604e810306e609240ae40ad813a040c3b040a186e605446578cd3013a040c13f803502ba057c15080a1256e0dcc2e19091072a0ae482e40a186e60544657809d0206334c0ae827f21222a22025c1511916008c3bb402f805e08dc82e9207253620d407791f300fe0ed47879097154a02840ee804b08861b4c0bb402f846e4a6c82e9447020600bc2218000805f)) (q (ReplayFast.packedGroup 6 0x1dd4004808d288e05440818c8b026e008c05d858c811b004c99b40898756004c00787750012022407c80db048a0234022c1730089023606d8151011a059a044c775266e511c0798103009500ee0b087750e0a1c342b780fc802700ec01f8373001200740c880128077015c01d8009011216e40979014811300240078161070a00ec01f8057011216dc045c023202902263ba800504da2e341d883a50f3e15dc2c88cd90d8a331c378905d209e04c40a686b918fe2b0202bc9db001d00fe079808f001100ee007877502a202a41d280770686069a007c00f007603741d2887102a20d1a01dc00900760954073800f02a22c041d280dc8077003c06e80090eee1e5c01d8151025500ee3bb87090e261e0459f8075035214ac24c8b52802700245358a3f05ba2c2a007c057002604ac00740138012004c3c080e721e2022a009c0090076004c67c899106da00140448588807703741c2822700ae00241d783b101de1ddc3aa80f30f2e03942c6810701c202d424c81e1031e07bc067807d0582049401f8c9b19461f1c05e803b149e104c80f89e501e102d6077800901ca16341c286950b0e11043bb80f3020e11c42b58797075e169c0d48745016a14aa083c695091e47040f182df0072223c2ea826081e30024535814b126a24e45858f2d100903be004825504ad037602b800904f2003c0c880dd04aa043206ec0dd070e00245358a3f029642cc0ba8fe70f261ddc4688b0b28e603ca06ec8e900af002402b80c581e6023e059877680eb169413b85a880af002402b805f8f36241a02bc00900ae017c09a908d00ea0e1ca3988c91f4a438c0478119029e297a047c00900ae04d41b9817504aa32bc61f8151084101d61b9800900ae04d40ba8191023209546578c3f02a22c0202fca3d06ee29a202bc01306e6002402b8caf04aa241a02bc78102a2004c02b82d50231015e0c88008806b29641bb8a34805315fc6bb81d30055004e004808f0f020b344c840098052004c0b0800901e626244c282bd2692279c4f5838d0e6e23d44bc83971c862f1407789eb0e6e4d2415e89cb11ea25e42d5841912ca16944cd818f12e100a600480c08027261400480010026163c02a81068027030401480f313ce262415e800113d625943a98971002625e4144814927d5004e01380128053009c07989e7131200042cc859b13d625943a98971005225e4009c397002500a64f589a90626232c43788cd0ff61cdc4e78965071a1a9c46f88db041e26dc0808ff925f2031420a832a801300243cf80290012261400080350b2e27ac4c482bd2692279c03a8056806b00043a9800100120154014852700020154136803501e2106c245822109de45149af9042806b000402a800502c20a1a014c0090002163c276875300aa09b40149205000a106c0388207037d0026000803509da26144c4800913d6166c3a587972156279c4bc872500ea1a7c9cd881f103a222c4378ae528c2277a004c7811312261415e80010d360d344b8805f1e223c540a48289001225e202fc69b13120d3400089cf135212c40bc8309119e1eac466887d111621143fd869b071a26dc2d7853903260654298810113ce1d1402f8979041e0a6c064864d04e6120ca1381cd07c617e430c82bb13bd017e4b888df11b609947a289df067627643968f770c3222b41a4864a806b017c4c48161139e26149a489cb01ba00d44f540dd931200043a587972156279c4bc8075071238ec1d28e4280bf273c4c4898500be037403a89cb13ce1e5c01a908c81bb05844c48001023a167c60e80dd0b0e05f471c405f939e26244c2800106e60e1408e859f269226a44e5805f107a210202fc43909621a7485d862300be25e208ec9eb057a4d2402b40ef8166273a057c05d00010126024897880e703cc3bb401384261e0408e80ef028604fc06d816d015e45ac2f58013054e05da034c6c300d100de3618072800f00dc003417b8d8617820bcc6c3047505de9bd800682e31b0c1724017802e001a0b7cfc3000d009e013800682db098c00341698d861a920b3c345000d059618b800682bb2c6c0034157845a001a0a9c1a1000d053636183388287218c003413f840a001a09cc6c315a504ce3618a4a82631b0c13441298fbe001a093c60b000d048e99f800682431b0c781411d8316001a08dc16d000d019e3618066822b1b0c3b541138d863d0a07dc6c30c8d03ce3ce800681df1acc00340e98d62001a06dc68f000d035e345800681ab1b0c36040d38d86138a063c4c3000d03063cc800681731b0c32440b38f42001a057c6e9000d02b63cc806986b61e5c3cd80690eee25e2034c06907662682055cb6312a901a61cf806916021d3405592f506c22d0a055cb0117521bc2034c00700d20a543cd82650e9a02ac8e080ad004a3cbc15789cf096225bc2ce85870a4902b63cb905d0b3a44ac08481b10eee25c2055c2370d764172034c79b04ca02ac3c980e3187241742ce859f2256335c08487970eee01a2055c2650e9a332c5da852d20b901a64e7874d035e4f2c2c391c11d31012614a8970808f14ec0bd4035871a08ca019c4350d521e344648fa50ac21bdc37981c480631c8408d402184ca035a004c18f0b19001e4f180310012001c011802113c609dc0b0833080431e6c593800700420e3c1658a288043001c4f182770046) (ReplayFast.packedGroup 6 0x425c00cc00923e6007c0048069130a27ac4b8803513ce01ac00c89d90366137414981630091006601a89e7001201a44f5806b094e0104026821d072600641d891a8809b1864004806913d625c44bc861312150106004806913d600d44f3806b12e201049a88979001201a44f588cd0ff60e3c886887b06c626a2020c035001201a44f5918900d500d600489710f3e00d4020805100aa2764396804d00d227ac31a8fdb13bd01564e7800900d227ac34d89850e5206cc02a86190b4212c44d48fdb1f6a277a02ac00900d227ac4c2833f01d50146004806913d601041c980350d3625c407b8985119a21fc43e805113b217ec13a89de80a3233443e8041001201a44f5879f139e03dc0288619284e474c4d48353133501463968009008200d4026cf09075e0a92020c00900d227ac4bc90fd119a1fec0264035801201a44f5879f139e1a6c4b8801f130a27049d288cd0fe221f401a89790092010403c890b284627640d68619245a266a01ac0090726202200fc00900d20dcc01a805103ba007c4e084a7274a23343fd8f09009b25c44bc838f03ee21ea01ac373001206e4026800900d201440ee90fd071e23343fd803512e101468f98008809b00248f9801f001201a4253837303ba25c402889df22121d9c0264051801201a42538985067e2764396804d872201b2021c58f0009007e00480690f3e47cc0ee869b13ce01ac4b887370086270400f804c8087002403481dd0e6e25c434d8373008601364ec86d9119a1e1a021c971003225e4880838f119a03643fd8035a21a26a200fc0090f3e47cc03481dd13ce0e440118373130a002491085570292007c4e58015000a056c0ac81790b72047a00fc7250e6e1de427485fd0ace4e944598659119622ac4db82db26290066004839321223eec35c92210e0e1c6c084814900a205e44cd801505ea272c16189c08017002c7a78cae802300540bc80050c32163c2c980150032004456a4019800a16e412a858f0b26005400c82c5155a1e7c25780611dbd006600282550c32163c00a879f04ae007c01a904f1372253408786f1070e51cc46688cb10fa213c00c935315020a3454f403580fa45ec4bb818106ad007e8ba92e3029a47cc0098009006a141a00cca97051a2aaa008ca7d156a2a6c2be828c800b00448aa801100ba002401f8159009a1d4c27680150c1a010c136801f000a4b247f480710032209a021c01100ba002401f815b23da47cc05f87530dae008c80a805480230054021803f22d6004400094470206022a008c023007e0054021801120b9010e011830c802b1e6c021859101661e7c04992c9036e016c00a805f04da09ec667906680bf2a2401c40438b2202cc3cf8093036e3c4c386805b0f02010c06f826d15120c3202dc0b30f3e16440498f1300220e5c38687650011015e05780088097018c01c404582c200fa012c79b004a011454981fd0f5206444db404589fe2a4a012c79b004a272a021c3a507220194004403f807e008c687400d80120034253403f807e161c687403f8f0204f401f8001046e029c1d2809e807f04f402e80088077068c121403986860baa01bc1170d8a03343ac8ede806b025c10b8241112a00249a281f080570bc407186c50155004e1c1837f0011003e683862e801300ac009800f001200dc01a805f0012003c009802b006e00d407c803f02c200e41da8f49068200ec25380930af2202c78986670cde140445d40398012003c009802b006e00d407c82a31176276c3ba84430152069a01bc009005600dc00781610ada004c1d98057129a002c47782ad0546032a01bc00f02c215b401580130eea00241da8f490fca054403b40358eea01bca2381510206110a015c013001e058400480430056276c4a6402b801e058402185770ada0eac00982070eea0024477889502a200ac3c980c5006a05ac04c871f006d00d600788ef02121dd40a88097112a05842bb85750ada004c1038009006a00dc1158e93054e325c07e8601026100d62dc848d01ea1ddc2d3817102720efa015c00f11de04243ba8151012e22540b080430aea15b41d5801300120314015930f106602fc01b808100fe08ac05c80fb0eee1a440cd85e5016100ae0048043018a1e4c1d483ab070e004c742803500861e4c1d4800f11de04243ba8151112a05842ba856d0756004c9a28009006e16e407a813b0eee044c87d874701fa07ec3b48039060600aa01bcc95006e05cc0a2403781221b146a4403580263a1400788ef02121dd40a8889502c215dc2ba856d001208ac3bb80b31e2616e42db814726361864007877502a222540098009211a069401b88cd10fa0a3401a8695016e11b40a0834b04ce2882021c013001e1dd40048043112a054402293368087016c0218013001e1dd400494470212042c081822b0095016e1d580130012110c009800f040e3d3c99b808301f24ebc12240438756004c00782070eea0024044808d01f2010c043808f11520964647805b1e9e09440418ac1038d023e44a8044810f003c0b0808711de3a1c1ff810b08ba15e2043c043011a03e404483ab010e004c00793451e9e486c081830d010a01f400280a101a5021e00984430011010e04680f901120eac009800f040e1dd400481510086322c4548c8f00b6008c0b48a89017604540438210811b02241d58013001e))) (q (q (ReplayFast.packedGroup 5 0x5400c80430b722aac5758fdb064600b44668b1505d221140e6807b26062a5c98392fd061d002e00080f3016610da003c0010eaa1ddc0008755000e005c1c380ad003e47cc00a80190086006c0ad8021004a0ec40999227212e002a010d0970041009613583e11a8d00861c7830a803f000425380150032055200bc755000e02b400b8005094d005e8618755000e1e041c380010eee095400a801b0b72005c8288151209e01f47a78b8d19b216dc3628cc7029a0c3c00840178eaa00043bb8255001b0e1c3784007818a0006006804112e2011c4f58001004a005c1c3838f003e25e44f38027043a430c0b781d9000e26140e689df01ae276406887f8802f00340598031002e011c2d38021007d00c600680250086008400f8047139e27ac4f38737002e26a435388c5119e1eac0008027136e0a0c08085af0c3212ac01a4021939e008402389eb003e279c39b801713521a9c46288cd108a0094000800d043a05740ab80c31b8a266a010c031000200940ad804713d6005c4d4897920ba0324010856d1abd00c61c88000802f007c4f380250002011c4f5800d222e2334465888b10de00cc4e084ed002e166449b89d913be1d4c0184033801a02cc4e7801f13ce000428485370aa600cc1c880a2806b05947c84033808e27ac00f89e7222e232c437800107220004012815902b6003401380b3139e111c074804713d6425c4c28725032e12cc1938619076a0a2c12789df01ae02544ec4025804a007c4f34025808e27ac4e58737004a26a40ef89b6804b272c0008783001a011c4f58025071e25e410e811b133610d4013816313be1a847ea81490f590096006804713d6272c0008783008225c40248149007e00942d18587222e233401a811b133600cc4bc8fd5000100d643f800d01d200043c1804713d601044b882090cf208744bc86a9009a27642e286870e4224244cd8123018e00d2026c001043a25e4006804112e204a44ef804f1336048c8cd84208093011c4f589cb004a0132000c04713d601044b8800d01e62624000805702c2279c106838d2692272c01f8737009226a42ca804d939e229c4db4049871a501443288c90df6440a023c00d0181010600680c1001a02cc8f98009001a03cc02b801313d6272c4f389cf008e26da01ac153024d009600680b2803f0034079401984aa0012006c019003e2624000800d0f3e1e6c02e89e713d6272c39b806b060a01641c6934912f226a42878864801b00344f58399003e000400689eb25ce26a401a89790f2e26240648389004a272c44f859b27d100962af8024806b007c3cb80010e020e6c9e68024801b007c3c2800c803f) (ReplayFast.packedGroup 4 0xebc011880a800f23cc84b839123e6000c912831b0166008c0038019002e07e4006401980021e0c0a889db039d005e17580e3015616e436282f0801b000409880fb09fa02147a781ce800f0e4418d83b103ea03fa001c003000223cc3bb4003870e003401f80030046012c01c929b002e0ed41be8006802f0e1c006803900060ebc017400da12e1e7c2db85b90166008c001800d002e00041c38019020a3d3c04180fe80330e1c645929b0de1005e8f9800d0002000c1c383b1075e489400b929b09fa038c09880370155005e000909700060e1c056922513b61bc467e801f05f9003600183870d323e4488f8223075e002e0ed86271601001e2fa80008007430c7ea89db00161d54000877723e6001c78483b1001a0ebc001400d8002466c00b40039faa3c2400080070762008c056853f19b207b400c8075007a16dc0068479093218f4542800312ed006680a80008017001c00580011e123f54081815f013a0ec400b400b9e120ec48618001070e001c005879f14a6257c00b80190a360444568401980021e0c0a888eb1faa02b403a803d04aa16e424c8cd9171a2a1420387e5175e407c29f4017815a0bbc03a83428017002c4798b08801706440004007a18608740ec8fd523e60e1c056815b000e002c4798b29140a294c58f84a7000a)) (q (ReplayFast.packedGroup 3 0x3606283a5002e00740018009058e0ec41d7801316861c343a387530ea21ddc04985b90b6e00340b080e5101d00363bb8009002a181c20080190136006c180800d047a095a006c0e100120b6418d800d036a00ec09680e31756104c0f686c5065a02ac4ce81f90241006e0088cfc80331ddc562801923361bc200cd3a108de05ec67e823d0055005e0018045000a005c00c874d0e8e129a00cc003008a0014039401780060f74004400d855e0bc43ba816102a2511c0818b8d0ada1122005c0030011001e15180d503cd000e0018f910446447c1c883af1faa1a64005400391e600043bb90970722001c7a480010006) (q (ReplayFast.packedGroup 2 0x1942dc85b704ae1dd444a810302c2511c0528575002a2b740048c99193a0eac003803b025a003c3ac80ec8013019c237801080070034001800900ca190c3bb8013002e0064531823f0312095a00cc7470f020174029823f031200a200bc00902c201740ff4013801200fc02287750206511c11f856f0619) (ReplayFast.packedGroup 1 0x2002c0019097000e0014022400780061e6c84b800d066a1e7c0598023146e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29941 : (runProg 6 (evenMask 217) (s29941,get4 s29941 0) p29941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h16 h46 h47 h62 h64 h75 h78 h79 h91 h96 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29941 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1013 68),(R (R Z5185 u62 62) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,Z6442,Z1817,Z1817⟩,⟨Z2644,(R Z7248 u75 75),Z2644,Z2644⟩⟩,⟨⟨(R u68 Z170 68),Z3782,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,(R (R Z5678 u62 62) u126 126),Z1172,Z1172⟩,⟨(R Z2001 u47 47),(R (R Z6690 u46 46) u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2756 53),Z7633,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4414 u62 62) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1331,(R (R Z5841 u62 62) u126 126),Z1331,Z1331⟩,⟨(R Z2159 u46 46),(R Z6874 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u16 (R u15 Z711 15) 16),(R Z4795 u78 78),(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨Z1531,Z6126,Z1531,Z1531⟩,⟨Z2347,(R Z7051 u75 75),Z2347,Z2347⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R Z5301 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z6510,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R (R Z7284 u47 47) u75 75),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1209,(R (R Z5730 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2025,Z6740,Z2025,Z2025⟩,⟨(R u53 Z2817 53),Z7688,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4596,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 (R Z1391 u75 75) 91),Z5867,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨Z2226,(R Z6908 u75 75),Z2226,Z2226⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z840 65),(R Z4852 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1597 91),(R Z6186 u75 75),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2449 u79 79),Z7108,(R Z2449 u79 79),(R Z2449 u79 79)⟩,(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨(R u117 Z1905 117),(R Z6557 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2714,(R Z7366 u46 46),Z2714,Z2714⟩⟩,⟨⟨(R Z280 u78 78),Z3868,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1253 57),(R Z5775 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2058,(R Z6775 u46 46),Z2058,Z2058⟩,⟨Z2857,(R Z7779 u47 47),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z586 68),Z4683,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6002,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2259,Z6972,Z2259,Z2259⟩,(R u57 Z3013 57)⟩,⟨⟨Z908,(R (R (R Z4874 u62 62) u78 78) u126 126),Z908,Z908⟩,⟨(R u65 Z1700 65),Z6253,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2497 128),Z7135,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1127,(R Z5550 u106 106),Z1127,Z1127⟩,⟨Z1962,(R Z6618 u47 47),Z1962,Z1962⟩,⟨(R u117 Z2737 117),(R Z7509 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z4044 u62 62) u78 78) u126 126),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1299,(R (R Z5805 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2081,(R Z6835 u46 46),Z2081,Z2081⟩,⟨(R u128 Z2902 128),(R Z7834 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4724 u62 62) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1479,Z6061,Z1479,Z1479⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7006 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z976 4),(R Z4898 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),Z6366,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,(R Z7178 u75 75),Z2598,Z2598⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5206 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u4 Z1827 4),Z6455,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R Z7259 u75 75),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z174 68),Z3787,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,Z5695,Z1177,Z1177⟩,⟨Z2008,Z6715,Z2008,Z2008⟩,⟨(R u53 Z2763 53),Z7645,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4499,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R (R Z5850 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2189,(R Z6884 u75 75),Z2189,Z2189⟩,(R u121 Z2935 121)⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4824 u62 62) u78 78) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),Z6138,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7062,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5308 u62 62) u126 126),Z1077,Z1077⟩,⟨(R u68 Z1863 68),Z6526,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,Z7333,Z2681,Z2681⟩⟩,⟨⟨Z228,Z3835,Z228,Z228⟩,⟨(R u96 Z1216 96),(R (R Z5748 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2029,(R Z6745 u47 47),Z2029,Z2029⟩,⟨(R u53 Z2821 53),(R Z7728 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z506 15),Z4609,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1409,(R (R Z5872 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2238 u75 75),(R (R Z6913 u46 46) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4857 u62 62) u78 78) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6202 u75 75),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2453 u79 79),Z7118,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,Z5408,Z1115,Z1115⟩,⟨(R u117 Z1913 117),Z6570,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2718,Z7383,Z2718,Z2718⟩⟩,⟨⟨(R u15 Z301 15),Z3882,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1268 121),(R Z5780 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2062,Z6796,Z2062,Z2062⟩,⟨(R Z2881 u64 64),(R Z7787 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4688 u62 62) u126 126),Z599,Z599⟩,⟨Z1436,(R Z6018 u47 47),Z1436,Z1436⟩,⟨Z2273,(R Z6979 u47 47),Z2273,Z2273⟩,(R u121 Z3036 121)⟩,⟨⟨Z915,(R Z4880 u78 78),Z915,Z915⟩,⟨Z1726,Z6266,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7143,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R (R Z5564 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1966,(R Z6638 u46 46),Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z7520,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4175,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1311,(R (R Z5812 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u57 Z2095 57),Z6843,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,(R (R Z7843 u46 46) u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u16 Z655 16),(R (R Z4732 u62 62) u126 126),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1495,Z6078,Z1495,Z1495⟩,⟨(R Z2321 u47 47),(R Z7023 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u4 Z984 4),(R Z4902 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,Z6382,Z1787,Z1787⟩,⟨Z2602,(R (R Z7184 u46 46) u75 75),Z2602,Z2602⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3582,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R (R Z5256 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),Z6462,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z7263 u75 75),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1181,(R (R Z5700 u62 62) u126 126),Z1181,Z1181⟩,⟨Z2013,(R Z6728 u47 47),Z2013,Z2013⟩,⟨(R u117 Z2785 117),(R Z7649 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1340,Z5856,Z1340,Z1340⟩,⟨(R Z2212 u47 47),Z6894,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u16 (R u15 Z762 15) 16),(R Z4842 u78 78),(R u16 (R u15 Z762 15) 16),(R u16 (R u15 Z762 15) 16)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6150,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2429,Z7066,Z2429,Z2429⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R (R Z5338 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z6541,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2692,Z7341,Z2692,Z2692⟩⟩,⟨⟨Z251,Z3854,Z251,Z251⟩,⟨(R u96 Z1223 96),(R Z5756 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2038,(R (R Z6761 u47 47) u75 75),Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R Z7750 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4616 u62 62) u126 126),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5962 u75 75),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2242,Z6920,Z2242,Z2242⟩,(R u121 Z2981 121)⟩,⟨⟨Z879,(R (R Z4863 u78 78) u106 106),Z879,Z879⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z6218 u46 46) u75 75),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2481,(R Z7124 u46 46),Z2481,Z2481⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,(R (R Z5413 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1928,(R Z6586 u46 46),Z1928,Z1928⟩,⟨(R u53 Z2726 53),(R Z7389 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3886,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2067,Z6818,Z2067,Z2067⟩,⟨Z2891,Z7803,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4704 u62 62) u126 126),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1450,(R Z6034 u75 75),Z1450,Z1450⟩,⟨Z2278,(R Z6989 u47 47),Z2278,Z2278⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z942 u27 27),(R Z4888 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1736,(R Z6280 u46 46),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7160 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1153,(R (R Z5582 u62 62) u126 126),Z1153,Z1153⟩,⟨Z1973,(R Z6658 u46 46),Z1973,Z1973⟩,⟨(R u117 Z2745 117),(R Z7553 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4239,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1319,(R (R Z5826 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u121 Z2125 121),Z6850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u16 Z663 16),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1499,(R Z6090 u47 47),Z1499,Z1499⟩,⟨Z2330,(R Z7032 u46 46),Z2330,Z2330⟩,(R u128 Z3096 128)⟩,⟨⟨(R u4 Z990 4),(R (R Z5113 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,Z6402,Z1802,Z1802⟩,⟨Z2609,(R (R Z7224 u47 47) u75 75),Z2609,Z2609⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R (R Z5283 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),Z6493,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R (R Z7275 u47 47) u75 75),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1192,(R (R Z5707 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2021,Z6736,Z2021,Z2021⟩,⟨(R u53 Z2807 53),(R Z7674 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z466,(R Z4579 u106 106),Z466,Z466⟩,⟨(R u91 Z1385 91),(R (R Z5862 u62 62) u126 126),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2217,(R Z6901 u75 75),Z2217,Z2217⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z814 1),(R Z4846 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6170 u75 75),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2438,Z7087,Z2438,Z2438⟩,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1100,Z1100⟩,⟨(R u53 Z1885 53),Z6550,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2703,(R Z7358 u46 46),Z2703,Z2703⟩⟩,⟨⟨(R Z275 u78 78),Z3861,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1231,(R Z5768 u106 106),Z1231,Z1231⟩,⟨Z2053,Z6768,Z2053,Z2053⟩,⟨(R u117 Z2845 117),(R Z7760 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4667 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1423 91),Z5986,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2253,(R Z6928 u46 46),Z2253,Z2253⟩,(R u57 Z3001 57)⟩,⟨⟨Z897,(R Z4869 u78 78),Z897,Z897⟩,⟨(R u1 Z1674 1),Z6238,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u128 Z2488 128),Z7131,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3721,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1123,(R (R Z5530 u62 62) u126 126),Z1123,Z1123⟩,⟨(R Z1948 u46 46),Z6602,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),(R Z7395 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z334,(R Z4039 u78 78),Z334,Z334⟩,⟨Z1288,(R (R Z5800 u62 62) u126 126),Z1288,Z1288⟩,⟨Z2077,(R Z6825 u46 46),Z2077,Z2077⟩,⟨Z2898,Z7810,Z2898,Z2898⟩⟩,⟨⟨Z644,Z4719,Z644,Z644⟩,⟨Z1471,Z6046,Z1471,Z1471⟩,⟨(R Z2292 u106 106),(R Z6998 u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3072⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1760 u106 106),Z6350,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,(R Z7168 u46 46),Z2581,Z2581⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z5663 u106 106),Z1161,Z1161⟩,⟨Z1977,(R Z6674 u46 46),Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z7568,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4306 u62 62) u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1326,(R (R Z5835 u62 62) u126 126),Z1326,Z1326⟩,⟨Z2140,(R Z6860 u47 47),Z2140,Z2140⟩,(R u57 Z2927 57)⟩,⟨⟨(R u16 (R u15 Z706 15) 16),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨Z1508,Z6106,Z1508,Z1508⟩,⟨Z2342,(R Z7047 u75 75),Z2342,Z2342⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5176 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,Z6414,Z1813,Z1813⟩,⟨Z2623,(R Z7239 u75 75),Z2623,Z2623⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),(R (R Z5188 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z6450,Z1818,Z1818⟩,⟨Z2646,(R Z7251 u75 75),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z171 68),Z3783,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1174,Z5681,Z1174,Z1174⟩,⟨(R Z2002 u47 47),(R (R Z6692 u46 46) u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2757 53),Z7641,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4415 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1332,Z5843,Z1332,Z1332⟩,⟨Z2160,(R Z6875 u47 47),Z2160,Z2160⟩,(R u121 Z2932 121)⟩,⟨⟨(R u16 (R u15 Z713 15) 16),(R Z4796 u78 78),(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨(R u96 Z1537 96),Z6129,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2376,Z7056,Z2376,Z2376⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z5303,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z6514,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R (R (R Z7287 u46 46) u47 47) u75 75),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R (R Z5736 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2026,Z6742,Z2026,Z2026⟩,⟨(R u53 Z2818 53),Z7699,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4600,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 (R Z1392 u75 75) 91),(R (R Z5868 u62 62) u126 126),(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,⟨Z2232,(R Z6910 u75 75),Z2232,Z2232⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z843 65),(R Z4853 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1634 96),(R Z6190 u75 75),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2450 u79 79),Z7109,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3683,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,Z5404,Z1110,Z1110⟩,⟨(R u117 Z1907 117),(R Z6558 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,(R Z7367 u47 47),Z2715,Z2715⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨(R u57 Z1254 57),(R Z5776 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2059,(R Z6776 u47 47),Z2059,Z2059⟩,⟨Z2859,(R Z7783 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4685 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1429 91),Z6006,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2264,Z6973,Z2264,Z2264⟩,(R u121 Z3027 121)⟩,⟨⟨Z911,(R Z4875 u78 78),Z911,Z911⟩,⟨Z1706,Z6254,Z1706,Z1706⟩,⟨(R Z2502 u80 80),Z7139,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1128,Z5556,Z1128,Z1128⟩,⟨Z1963,Z6622,Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z7510,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4143,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5807,Z1300,Z1300⟩,⟨Z2082,(R Z6836 u47 47),Z2082,Z2082⟩,⟨(R u128 Z2903 128),Z7835,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4729 u62 62) u126 126),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1481,Z6066,Z1481,Z1481⟩,⟨(R (R Z2318 u46 46) u47 47),Z7007,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4899 u62 62) u78 78) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨Z2599,(R Z7179 u75 75),Z2599,Z2599⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1027 53),Z5207,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),Z6456,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,(R Z7260 u75 75),Z2658,Z2658⟩⟩,⟨⟨Z175,Z3789,Z175,Z175⟩,⟨Z1178,(R (R Z5696 u62 62) u126 126),Z1178,Z1178⟩,⟨Z2010,Z6719,Z2010,Z2010⟩,⟨(R u117 Z2780 117),Z7646,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4506 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5852 u62 62) u126 126),Z1337,Z1337⟩,⟨Z2191,Z6885,Z2191,Z2191⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4825 u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1568,Z6142,Z1568,Z1568⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7063,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5310 u62 62) u126 126),Z1082,Z1082⟩,⟨(R u68 Z1864 68),Z6533,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2683,Z7334,Z2683,Z2683⟩⟩,⟨⟨Z248,Z3837,Z248,Z248⟩,⟨(R u96 Z1217 96),(R (R Z5750 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2030,Z6746,Z2030,Z2030⟩,⟨(R u53 Z2822 53),(R Z7737 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4612,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1410,Z5914,Z1410,Z1410⟩,⟨(R Z2239 u75 75),(R (R Z6914 u47 47) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u57 Z2956 57)⟩,⟨⟨Z859,(R (R Z4859 u78 78) u106 106),Z859,Z859⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6206 u75 75),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2454,Z7119,Z2454,Z2454⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,Z5409,Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z6578,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R Z7384 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z311,Z3883,Z311,Z311⟩,⟨(R u121 Z1270 121),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2064,Z6797,Z2064,Z2064⟩,⟨(R Z2883 u64 64),(R Z7788 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4701 u62 62) u126 126),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u96 Z1438 96),(R Z6020 u47 47),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,Z6983,Z2274,Z2274⟩,(R u121 Z3037 121)⟩,⟨⟨Z916,(R (R (R Z4881 u62 62) u78 78) u126 126),Z916,Z916⟩,⟨Z1729,Z6270,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7150,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5570 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1968,(R Z6642 u47 47),Z1968,Z1968⟩,⟨(R u117 Z2742 117),Z7522,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4182 u62 62) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,(R (R Z5814 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u57 Z2097 57),(R Z6844 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2914 57),(R Z7844 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z657,(R Z4751 u78 78),Z657,Z657⟩,⟨Z1496,Z6082,Z1496,Z1496⟩,⟨Z2322,(R Z7027 u46 46),Z2322,Z2322⟩,Z3092⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R Z6386 u46 46),Z1789,Z1789⟩,⟨Z2605,(R (R Z7185 u47 47) u75 75),Z2605,Z2605⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R (R Z5266 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),Z6470,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,(R (R Z7269 u47 47) u75 75),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z193 1),Z3806,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1182,Z5702,Z1182,Z1182⟩,⟨Z2014,Z6732,Z2014,Z2014⟩,⟨(R u117 Z2786 117),Z7650,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z461,(R (R Z4545 u62 62) u126 126),Z461,Z461⟩,⟨(R u91 Z1369 91),(R (R Z5858 u62 62) u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2214 u47 47),Z6895,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u16 (R u15 Z765 15) 16),(R Z4843 u78 78),(R u16 (R u15 Z765 15) 16),(R u16 (R u15 Z765 15) 16)⟩,⟨(R u96 Z1581 96),(R Z6154 u46 46),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2430,Z7083,Z2430,Z2430⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z5339,Z1093,Z1093⟩,⟨(R u53 Z1877 53),Z6545,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2693,Z7343,Z2693,Z2693⟩⟩,⟨⟨Z254,Z3858,Z254,Z254⟩,⟨Z1224,(R Z5758 u106 106),Z1224,Z1224⟩,⟨Z2040,(R Z6762 u75 75),Z2040,Z2040⟩,⟨(R u117 Z2836 117),(R Z7755 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4642 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z5966,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2243,Z6921,Z2243,Z2243⟩,(R (R Z2998 u106 106) u126 126)⟩,⟨⟨Z882,(R (R Z4864 u78 78) u106 106),Z882,Z882⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z6222 u47 47) u75 75),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2483 128),(R Z7125 u47 47),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1120,(R (R Z5415 u62 62) u126 126),Z1120,Z1120⟩,⟨Z1931,(R Z6590 u47 47),Z1931,Z1931⟩,⟨(R u53 Z2727 53),Z7390,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z330,(R Z3987 u78 78),Z330,Z330⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5787 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2068,Z6819,Z2068,Z2068⟩,⟨(R u128 Z2893 128),(R Z7804 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4713 u62 62) u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1452,(R Z6036 u75 75),Z1452,Z1452⟩,⟨(R Z2289 u106 106),Z6992,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z948 91),(R Z4889 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1738,(R Z6282 u47 47),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7163 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1155,(R (R Z5584 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1974,(R Z6660 u46 46),Z1974,Z1974⟩,⟨(R u117 Z2747 117),(R Z7558 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4246 u62 62) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,Z5829,Z1320,Z1320⟩,⟨(R u121 Z2126 121),(R Z6852 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u16 Z664 16),(R Z4767 u78 78),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1500,(R Z6092 u47 47),Z1500,Z1500⟩,⟨Z2332,(R Z7034 u47 47),Z2332,Z2332⟩,(R u128 Z3097 128)⟩,⟨⟨(R u68 Z999 68),Z5114,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,Z6406,Z1803,Z1803⟩,⟨Z2610,(R Z7228 u75 75),Z2610,Z2610⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z5284,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),Z6494,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R (R Z7279 u46 46) u75 75),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5715 u62 62) u106 106) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2022,Z6737,Z2022,Z2022⟩,⟨(R u53 Z2808 53),(R Z7675 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z469,(R (R (R Z4581 u62 62) u106 106) u126 126),Z469,Z469⟩,⟨(R u91 (R Z1388 u75 75) 91),Z5863,(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,⟨Z2220,(R Z6905 u75 75),Z2220,Z2220⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4847 u62 62) u78 78) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1588 96),(R Z6172 u75 75),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2439,Z7093,Z2439,Z2439⟩,(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R (R Z5388 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u53 Z1888 53),(R Z6553 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2706,(R Z7359 u47 47),Z2706,Z2706⟩⟩,⟨⟨(R Z276 u78 78),Z3862,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1235,(R Z5769 u106 106),Z1235,Z1235⟩,⟨Z2055,Z6769,Z2055,Z2055⟩,⟨(R u117 Z2846 117),(R (R Z7763 u46 46) u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4668 u62 62) u126 126),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1424 91),Z5989,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2254,(R Z6929 u47 47),Z2254,Z2254⟩,(R u57 Z3002 57)⟩,⟨⟨Z899,(R Z4870 u78 78),Z899,Z899⟩,⟨(R u65 Z1689 65),Z6242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z7132,Z2491,Z2491⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3722,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1124,Z5538,Z1124,Z1124⟩,⟨(R Z1949 u46 46),Z6606,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z7501,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4041 u62 62) u78 78) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1289,Z5802,Z1289,Z1289⟩,⟨Z2078,(R Z6826 u47 47),Z2078,Z2078⟩,⟨(R u128 Z2899 128),(R Z7815 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z645,(R (R Z4721 u62 62) u126 126),Z645,Z645⟩,⟨Z1472,Z6050,Z1472,Z1472⟩,⟨Z2293,Z7003,Z2293,Z2293⟩,(R Z3073 u64 64)⟩,⟨⟨Z966,(R Z4894 u78 78),Z966,Z966⟩,⟨Z1761,Z6354,Z1761,Z1761⟩,⟨Z2582,(R Z7170 u47 47),Z2582,Z2582⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1163,(R Z5669 u106 106),Z1163,Z1163⟩,⟨Z1978,(R Z6677 u47 47),Z1978,Z1978⟩,⟨(R u117 Z2752 117),Z7576,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,(R (R Z4308 u62 62) u126 126),Z387,Z387⟩,⟨Z1328,(R (R Z5837 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2151,(R Z6865 u46 46),Z2151,Z2151⟩,(R u57 Z2928 57)⟩,⟨⟨(R u16 (R u15 Z707 15) 16),(R (R Z4789 u78 78) u106 106),(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨Z1517,Z6114,Z1517,Z1517⟩,⟨Z2344,(R Z7048 u75 75),Z2344,Z2344⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5181 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,Z6418,Z1814,Z1814⟩,⟨Z2634,(R Z7242 u75 75),Z2634,Z2634⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),(R (R Z5190 u62 62) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z6453,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2647,(R (R Z7253 u46 46) u75 75),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z172 68),Z3784,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1175,Z5693,Z1175,Z1175⟩,⟨(R Z2003 u47 47),(R Z6694 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2759 53),Z7643,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4416 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z5845 u62 62) u126 126),Z1334,Z1334⟩,⟨(R Z2161 u46 46),(R (R Z6878 u46 46) u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6130,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2395 u106 106) u126 126),Z7057,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R (R Z5305 u62 62) u126 126),Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R Z6518 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,(R (R Z7290 u47 47) u75 75),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3831,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1212,(R (R Z5741 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2027,Z6743,Z2027,Z2027⟩,⟨(R u53 Z2819 53),(R Z7719 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4604,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 (R Z1393 u75 75) 91),(R (R Z5869 u62 62) u126 126),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,⟨Z2236,(R Z6911 u75 75),Z2236,Z2236⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z845 65),(R Z4855 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z6193 u75 75),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2451 u79 79),(R Z7114 u46 46),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z5405,Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z6561,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,Z7368,Z2716,Z2716⟩⟩,⟨⟨(R u15 Z289 15),Z3880,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1256 u27 27),(R (R (R Z5777 u62 62) u106 106) u126 126),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2060,Z6777,Z2060,Z2060⟩,⟨Z2878,(R Z7784 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4686 u62 62) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),Z6010,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2266,Z6976,Z2266,Z2266⟩,(R u121 Z3028 121)⟩,⟨⟨Z913,(R Z4877 u78 78),Z913,Z913⟩,⟨Z1712,Z6260,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7141 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3735,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R (R Z5557 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1964,Z6630,Z1964,Z1964⟩,⟨(R u117 Z2739 117),Z7513,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4167,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z5808,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6839,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2904,(R (R Z7837 u46 46) u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4730 u62 62) u126 126),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1485,Z6070,Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7013 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3086⟩,⟨⟨(R u4 Z980 4),(R Z4900 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,Z6374,Z1773,Z1773⟩,⟨Z2600,(R Z7182 u75 75),Z2600,Z2600⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),Z5227,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z6458,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,(R (R Z7261 u46 46) u75 75),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z176 1),Z3799,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,Z5698,Z1179,Z1179⟩,⟨Z2011,Z6725,Z2011,Z2011⟩,⟨(R u117 Z2782 117),Z7647,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4508 u62 62) u126 126),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1338,Z5854,Z1338,Z1338⟩,⟨Z2198,Z6889,Z2198,Z2198⟩,(R u121 Z2937 121)⟩,⟨⟨(R u16 (R u15 Z759 15) 16),(R Z4838 u78 78),(R u16 (R u15 Z759 15) 16),(R u16 (R u15 Z759 15) 16)⟩,⟨(R u15 Z1569 15),Z6146,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7064 u46 46),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,Z5311,Z1087,Z1087⟩,⟨Z1865,Z6537,Z1865,Z1865⟩,⟨Z2684,(R Z7339 u46 46),Z2684,Z2684⟩⟩,⟨⟨Z249,Z3839,Z249,Z249⟩,⟨(R u96 Z1219 96),(R (R Z5752 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2032,(R Z6748 u75 75),Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R Z7738 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z546,(R (R Z4613 u62 62) u126 126),Z546,Z546⟩,⟨(R (R Z1415 u27 27) u32 32),Z5954,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2240 u75 75),(R Z6915 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u121 Z2974 121)⟩,⟨⟨Z864,(R (R Z4861 u78 78) u106 106),Z864,Z864⟩,⟨(R u96 Z1643 96),(R Z6210 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u16 Z2472 16),Z7122,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,(R (R Z5410 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z6581,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),(R Z7385 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z317,Z3884,Z317,Z317⟩,⟨(R u121 Z1271 121),(R Z5783 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2065,Z6798,Z2065,Z2065⟩,⟨(R Z2884 u64 64),Z7789,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4702 u62 62) u126 126),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 Z1439 96),Z6022,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z6985,Z2275,Z2275⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z917,(R Z4885 u78 78),Z917,Z917⟩,⟨Z1734,Z6274,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7154 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R (R Z5575 u62 62) u126 126),Z1151,Z1151⟩,⟨Z1971,Z6646,Z1971,Z1971⟩,⟨(R u117 Z2743 117),(R Z7528 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4184 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1314,(R (R Z5816 u62 62) u126 126),Z1314,Z1314⟩,⟨(R u121 Z2121 121),(R Z6845 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),(R Z7846 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z658,(R Z4752 u78 78),Z658,Z658⟩,⟨Z1497,(R Z6086 u46 46),Z1497,Z1497⟩,⟨Z2325,(R Z7028 u47 47),Z2325,Z2325⟩,Z3093⟩,⟨⟨(R u4 Z987 4),(R (R Z5071 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1791,(R Z6390 u47 47),Z1791,Z1791⟩,⟨Z2607,(R Z7186 u75 75),Z2607,Z2607⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R Z6478 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,(R Z7272 u75 75),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z202 65),Z3808,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,(R (R Z5703 u62 62) u126 126),Z1186,Z1186⟩,⟨Z2016,Z6734,Z2016,Z2016⟩,⟨(R u117 Z2789 117),(R Z7657 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z462,(R (R Z4546 u62 62) u126 126),Z462,Z462⟩,⟨(R u91 Z1372 91),(R (R Z5860 u62 62) u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2215 u47 47),(R Z6897 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u16 (R u15 Z767 15) 16),(R Z4844 u78 78),(R u16 (R u15 Z767 15) 16),(R u16 (R u15 Z767 15) 16)⟩,⟨(R u96 Z1583 96),(R Z6158 u47 47),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2432,Z7085,Z2432,Z2432⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5361 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u53 Z1879 53),Z6546,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2694,Z7353,Z2694,Z2694⟩⟩,⟨⟨Z264,Z3859,Z264,Z264⟩,⟨(R u96 Z1226 96),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2044,Z6766,Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R Z7756 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4665 u62 62) u126 126),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5974,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2245,Z6922,Z2245,Z2245⟩,Z2999⟩,⟨⟨Z885,(R (R Z4865 u78 78) u106 106),Z885,Z885⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z6224 u47 47) u75 75),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2485,Z7126,Z2485,Z2485⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,Z5416,Z1121,Z1121⟩,⟨Z1937,(R Z6592 u47 47),Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R (R Z7392 u46 46) u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4027 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2071,Z6820,Z2071,Z2071⟩,⟨(R u128 Z2894 128),Z7806,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4714 u62 62) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1469,Z6038,Z1469,Z1469⟩,⟨(R Z2290 u106 106),Z6995,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3052⟩,⟨⟨(R u91 Z954 91),(R Z4890 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1744,(R Z6284 u47 47),Z1744,Z1744⟩,⟨Z2560,(R Z7164 u47 47),Z2560,Z2560⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,Z5585,Z1158,Z1158⟩,⟨Z1975,(R Z6662 u47 47),Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R Z7564 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4247 u62 62) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,(R (R Z5830 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z6853 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u16 Z666 16),(R Z4772 u78 78),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1505,Z6094,Z1505,Z1505⟩,⟨Z2334,(R Z7042 u75 75),Z2334,Z2334⟩,Z3098⟩,⟨⟨(R u68 Z1002 68),(R (R Z5163 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z6409,Z1805,Z1805⟩,⟨Z2611,(R Z7229 u75 75),Z2611,Z2611⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z5290 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),Z6502,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R (R Z7280 u47 47) u75 75),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1207 u32 32),Z5718,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2023,Z6738,Z2023,Z2023⟩,⟨(R u53 Z2809 53),(R Z7678 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4582 u62 62) u106 106) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1389 91),(R (R Z5864 u62 62) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2221,(R Z6906 u75 75),Z2221,Z2221⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z819 1),(R Z4848 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u91 Z1590 91),(R Z6178 u75 75),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2441,(R Z7103 u46 46),Z2441,Z2441⟩,(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R (R Z5395 u62 62) u126 126),Z1104,Z1104⟩,⟨(R u117 Z1900 117),(R Z6554 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2707,Z7364,Z2707,Z2707⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨(R u57 Z1242 57),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,Z6773,Z2056,Z2056⟩,⟨(R u117 Z2847 117),(R Z7764 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4676,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5990,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2256,Z6930,Z2256,Z2256⟩,(R u57 Z3010 57)⟩,⟨⟨Z901,(R Z4871 u78 78),Z901,Z901⟩,⟨(R u65 Z1694 65),Z6246,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2492 128),(R Z7133 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1125,(R (R Z5540 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1954,Z6610,Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z7502,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z4042 u62 62) u78 78) u126 126),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1291,Z5803,Z1291,Z1291⟩,⟨Z2079,Z6829,Z2079,Z2079⟩,⟨(R u128 Z2900 128),(R Z7824 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4722 u62 62) u126 126),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1473,Z6054,Z1473,Z1473⟩,⟨(R Z2294 u106 106),Z7004,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3074 u64 64)⟩,⟨⟨Z970,(R Z4895 u78 78),Z970,Z970⟩,⟨(R Z1762 u106 106),Z6358,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2584,(R Z7176 u75 75),Z2584,Z2584⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,(R (R (R Z5670 u62 62) u106 106) u126 126),Z1167,Z1167⟩,⟨Z1984,(R Z6678 u47 47),Z1984,Z1984⟩,⟨Z2753,Z7586,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),Z4407,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,Z5838,Z1329,Z1329⟩,⟨Z2152,(R Z6870 u46 46),Z2152,Z2152⟩,(R u57 Z2929 57)⟩,⟨⟨(R u16 (R u15 Z708 15) 16),(R Z4793 u78 78),(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨(R u96 Z1527 96),Z6118,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2345,(R (R Z7049 u46 46) u75 75),Z2345,Z2345⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z1010 68),Z5183,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,Z6426,Z1815,Z1815⟩,⟨Z2635,(R Z7243 u75 75),Z2635,Z2635⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,(R (R Z5192 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u4 Z1825 4),Z6454,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,(R (R Z7254 u47 47) u75 75),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z173 68),Z3786,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,Z5694,Z1176,Z1176⟩,⟨Z2007,(R Z6702 u47 47),Z2007,Z2007⟩,⟨(R u53 Z2760 53),Z7644,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4491,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R (R Z5848 u62 62) u126 126),Z1335,Z1335⟩,⟨(R Z2162 u46 46),(R Z6879 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z717 15),(R Z4798 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1553,Z6133,Z1553,Z1553⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7058,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5307,Z1076,Z1076⟩,⟨(R u68 Z1862 68),(R Z6522 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,Z7330,Z2680,Z2680⟩⟩,⟨⟨Z225,Z3833,Z225,Z225⟩,⟨(R u96 Z1213 96),(R (R Z5745 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2028,(R Z6744 u46 46),Z2028,Z2028⟩,⟨(R u53 Z2820 53),(R (R Z7727 u46 46) u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z500 15),Z4607,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1394,(R (R Z5871 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2237 u75 75),(R Z6912 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z849 65),(R Z4856 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1637 96),(R Z6194 u75 75),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2452 u79 79),(R Z7115 u47 47),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1114,(R (R Z5406 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z6562,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2717,(R Z7380 u47 47),Z2717,Z2717⟩⟩,⟨⟨(R u15 Z290 15),Z3881,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5779 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2061,Z6794,Z2061,Z2061⟩,⟨(R Z2880 u64 64),Z7785,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R (R Z4687 u62 62) u126 126),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u96 Z1433 96),(R Z6014 u46 46),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,(R Z6978 u46 46),Z2267,Z2267⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z914,(R Z4879 u78 78),Z914,Z914⟩,⟨Z1720,Z6262,Z1720,Z1720⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7142 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3737,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1132,Z5558,Z1132,Z1132⟩,⟨Z1965,Z6634,Z1965,Z1965⟩,⟨(R u117 Z2740 117),Z7517,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4171,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1305,(R (R Z5809 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u57 Z2089 57),Z6842,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2905 128),(R Z7838 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4731 u62 62) u126 126),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1487,Z6074,Z1487,Z1487⟩,⟨(R Z2320 u46 46),(R Z7019 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4901 u62 62) u78 78) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,Z6378,Z1782,Z1782⟩,⟨Z2601,(R Z7183 u75 75),Z2601,Z2601⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R (R Z5233 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),Z6461,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R (R Z7262 u47 47) u75 75),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,Z5699,Z1180,Z1180⟩,⟨Z2012,(R Z6727 u46 46),Z2012,Z2012⟩,⟨(R u117 Z2783 117),(R Z7648 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z440,Z4520,Z440,Z440⟩,⟨Z1339,(R (R Z5855 u62 62) u126 126),Z1339,Z1339⟩,⟨(R Z2210 u47 47),Z6892,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u16 (R u15 Z760 15) 16),(R (R Z4839 u78 78) u106 106),(R u16 (R u15 Z760 15) 16),(R u16 (R u15 Z760 15) 16)⟩,⟨(R u15 Z1573 15),Z6149,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2428,(R Z7065 u47 47),Z2428,Z2428⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5312 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,⟨Z2691,(R Z7340 u47 47),Z2691,Z2691⟩⟩,⟨⟨Z250,Z3840,Z250,Z250⟩,⟨(R u96 Z1222 96),(R Z5755 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2033,(R (R Z6760 u46 46) u75 75),Z2033,Z2033⟩,⟨(R u117 Z2834 117),(R Z7744 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4614 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u27 27),Z5958,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2241 u75 75),Z6918,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u121 Z2976 121)⟩,⟨⟨Z869,(R (R Z4862 u78 78) u106 106),Z869,Z869⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6214 u75 75),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7123,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z5412,Z1118,Z1118⟩,⟨Z1924,Z6582,Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R Z7388 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2066,(R Z6803 u47 47),Z2066,Z2066⟩,⟨(R Z2885 u64 64),(R (R Z7791 u46 46) u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4703 u62 62) u126 126),Z609,Z609⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨Z2276,Z6986,Z2276,Z2276⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4887 u62 62) u78 78) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1735,(R Z6278 u46 46),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7159 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1152,(R (R Z5579 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1972,Z6654,Z1972,Z1972⟩,⟨(R u117 Z2744 117),(R Z7536 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4187,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R (R Z5821 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u121 Z2123 121),Z6846,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2918 57)⟩,⟨⟨Z660,(R Z4757 u78 78),Z660,Z660⟩,⟨Z1498,(R Z6088 u46 46),Z1498,Z1498⟩,⟨Z2328,(R (R Z7031 u46 46) u47 47),Z2328,Z2328⟩,(R u128 Z3095 128)⟩,⟨⟨(R u4 Z989 4),(R (R Z5086 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1796,Z6394,Z1796,Z1796⟩,⟨Z2608,(R (R Z7212 u47 47) u75 75),Z2608,Z2608⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R Z5276 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),Z6486,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z7273 u75 75),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),Z3809,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1189,(R (R Z5705 u62 62) u126 126),Z1189,Z1189⟩,⟨Z2018,Z6735,Z2018,Z2018⟩,⟨(R Z2805 u126 126),Z7662,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z464,(R (R Z4548 u62 62) u126 126),Z464,Z464⟩,⟨(R u91 Z1376 91),Z5861,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2216,(R Z6898 u47 47),Z2216,Z2216⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R Z4845 u78 78),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6162,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2433,Z7086,Z2433,Z2433⟩,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R (R Z5371 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u53 Z1881 53),Z6549,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2697,Z7357,Z2697,Z2697⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R u96 Z1228 96),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2052,Z6767,Z2052,Z2052⟩,⟨(R u117 Z2844 117),(R Z7759 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4666 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1422 91),Z5982,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2248,Z6923,Z2248,Z2248⟩,(R u57 Z3000 57)⟩,⟨⟨Z895,(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),Z895,Z895⟩,⟨(R u1 Z1663 1),(R Z6226 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2486 128),Z7128,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3719,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1122,(R (R Z5417 u62 62) u126 126),Z1122,Z1122⟩,⟨(R Z1945 u46 46),Z6594,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2729 53),(R Z7393 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4035 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5794 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2072,Z6823,Z2072,Z2072⟩,⟨Z2897,(R Z7809 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4715 u62 62) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨(R Z2291 u106 106),(R Z6997 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3062⟩,⟨⟨(R u91 Z958 91),(R Z4891 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1750,Z6286,Z1750,Z1750⟩,⟨Z2576,(R (R Z7167 u46 46) u47 47),Z2576,Z2576⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,(R (R Z5586 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1976,Z6666,Z1976,Z1976⟩,⟨(R u117 Z2750 117),Z7567,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4248 u62 62) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R (R Z5833 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2138,Z6854,Z2138,Z2138⟩,(R u57 Z2926 57)⟩,⟨⟨Z669,(R Z4777 u78 78),Z669,Z669⟩,⟨Z1506,(R Z6102 u75 75),Z1506,Z1506⟩,⟨Z2336,(R Z7044 u75 75),Z2336,Z2336⟩,Z3102⟩,⟨⟨(R u68 Z1004 68),(R (R Z5170 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,Z6410,Z1808,Z1808⟩,⟨Z2613,(R (R Z7235 u47 47) u75 75),Z2613,Z2613⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R (R Z5296 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),Z6506,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,(R Z7281 u75 75),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),(R (R Z5723 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2024,Z6739,Z2024,Z2024⟩,⟨(R u53 Z2810 53),(R Z7679 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4583 u62 62) u106 106) u126 126),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 (R Z1390 u75 75) 91),(R (R Z5866 u62 62) u126 126),(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,⟨Z2223,(R Z6907 u75 75),Z2223,Z2223⟩,Z2946⟩,⟨⟨(R u1 Z825 1),(R Z4850 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u91 Z1592 91),(R Z6182 u75 75),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2444,Z7107,Z2444,Z2444⟩,(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3680,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1107,(R (R Z5401 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u117 Z1903 117),(R Z6556 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2713,Z7365,Z2713,Z2713⟩⟩,⟨⟨(R Z279 u78 78),Z3866,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5774 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,Z6774,Z2057,Z2057⟩,⟨(R u117 Z2848 117),(R Z7766 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4679,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5998,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2258,Z6952,Z2258,Z2258⟩,(R u57 Z3011 57)⟩,⟨⟨Z903,(R Z4873 u78 78),Z903,Z903⟩,⟨(R u65 Z1698 65),Z6250,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2494 128),(R Z7134 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1126,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1126,Z1126⟩,⟨Z1961,(R Z6614 u46 46),Z1961,Z1961⟩,⟨(R u53 Z2736 53),Z7503,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4043 u62 62) u78 78) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,Z5804,Z1296,Z1296⟩,⟨Z2080,Z6830,Z2080,Z2080⟩,⟨Z2901,(R Z7833 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4723 u62 62) u126 126),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1476,Z6058,Z1476,Z1476⟩,⟨Z2295,(R Z7005 u46 46),Z2295,Z2295⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),Z6362,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,(R Z7177 u75 75),Z2585,Z2585⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1169,Z5677,Z1169,Z1169⟩,⟨(R Z1998 u47 47),Z6682,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),(R Z7593 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4413 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,Z5839,Z1330,Z1330⟩,⟨(R Z2157 u46 46),(R Z6871 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R Z4794 u78 78),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨(R u96 Z1528 96),Z6122,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2346,(R (R Z7050 u47 47) u75 75),Z2346,Z2346⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z1012 68),Z5184,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,(R Z6434 u46 46),Z1816,Z1816⟩,⟨Z2639,(R (R Z7245 u47 47) u75 75),Z2639,Z2639⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29941 ok29941)
