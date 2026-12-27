import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s35688 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 120957285204000) (lf 90117)) (node (lf 2751782949) (lf 1135026961791287386) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 9298194953222417596492) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 1044959921408114758) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646737) (lf 3408241) (lf 990895283120865316) (lf 1646737)) (node (lf 105015240155279) (lf 1080963973643681836) (lf 105015240155279) (lf 105015240155279)) (node (lf 745555) (lf 1022399588314824718) (lf 745555) (lf 745555)) (node (lf 2007251) (lf 999876089398886412) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 139647037456428) (lf 990900781484392496) (lf 1220629)) (node (lf 1499191) (lf 8855401021365870575662) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 124805710135328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056379) (lf 675621310113693716) (lf 2056379) (lf 2056379))) (node (node (lf 120958896734348) (lf 1135007170581987382) (lf 140751448555582) (lf 120958896734348)) (node (lf 17114325179) (lf 8043699250522946633782) (lf 17114325179) (lf 17114325179)) (node (lf 8781695141208057757862) (lf 124809335144496) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293461) (lf 8191093041535610290198) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3457357) (lf 14764408864) (lf 1335431)) (node (lf 1044931881915957412) (lf 1144039658134208519) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14698504387) (lf 9298239994716249522262) (lf 14698504387) (lf 14698504387)) (node (lf 1040495) (lf 1130525566756962392) (lf 1040495) (lf 1040495))) (node (node (lf 10403045515) (lf 3416479) (lf 999920074561929252) (lf 10403045515)) (node (lf 62125695688745) (lf 1144026463994478636) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531287650886516756) (lf 140754333843470) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 8389566517) (lf 140752253452300) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429905047) (lf 1035923580867362862) (lf 114361826246712) (lf 14429905047)) (node (lf 1107986125593821334) (lf 9372026949020989390894) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523604055) (lf 124809065988128) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 140747420729364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581216882830) (lf 1035930175722176519) (lf 120960239321158) (lf 999903581216882830)) (node (lf 17248542897) (lf 9371927874227233570870) (lf 17248542897) (lf 17248542897)) (node (lf 132506789404873) (lf 124809065988152) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359011) (lf 1044917583901818902) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1351813) (lf 3440987) (lf 140750776483872) (lf 1351813)) (node (lf 33538393350181) (lf 1135039056553410672) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 9372026978707803340900) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792527921200) (lf 6051198665889813790732) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11745222795) (lf 126452763508743) (lf 7231970444888118886438) (lf 11745222795)) (node (lf 3557187619) (lf 1135033558256893996) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 1044959918052671508) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 6125057700878335901710) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757524684948) (lf 963869285229969460) (lf 120960775290936) (lf 118757524684948)) (node (lf 9224227824150620029082) (lf 7896125296833490157620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 1022425978070679588) (lf 1892579) (lf 1892579)) (node (lf 17249050865) (lf 855765297222058004) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274378863047984037892) (lf 1035940073407561804) (lf 140753059315816) (lf 88255274378863047984037892)) (node (lf 6778560579) (lf 9371864826031473524794) (lf 6778560579) (lf 6778560579)) (node (lf 909387) (lf 972880880249536572) (lf 909387) (lf 909387)) (node (lf 3359023) (lf 1153040261929697302) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335889) (lf 3539301) (lf 8191102056431446442020) (lf 335889)) (node (lf 34637904994319) (lf 1135002771930857516) (lf 34637904994319) (lf 34637904994319)) (node (lf 1504262754990112838) (lf 124803965452300) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 9445818464106941382832) (lf 999876089398689804) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1204243) (lf 119855693643820) (lf 140752253665318) (lf 1204243)) (node (lf 31339638464533) (lf 9297978763947629002798) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 1022439171270885398) (lf 119311374549144) (lf 119311374549144)) (node (lf 16443580633) (lf 1044913185855307790) (lf 16443580633) (lf 16443580633))) (node (node (lf 14698111115) (lf 837769595174993974) (lf 120960239239228) (lf 14698111115)) (node (lf 16980091067) (lf 9371972909123995729972) (lf 16980091067) (lf 16980091067)) (node (lf 9003056068993060733092) (lf 124809335062566) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227913) (lf 1044949472692207636) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 1035945568885194757) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 9371981919621785370682) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 140752723623998) (lf 1859787) (lf 1859787)) (node (lf 3522871) (lf 1153018271965249562) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 855775192826560544) (lf 286727)) (node (lf 3288670245) (lf 1144034161046044762) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 9372081008709192351820) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 124809066971224) (lf 16980484325) (lf 16980484325))) (node (node (lf 7379454317793767374980) (lf 3506545) (lf 8191210142822503530532) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 963872580610506796) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 1022408384407977998) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 8191210129628363997196) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 819750798753185838) (lf 120960239140912) (lf 12147925139)) (node (lf 65425170178103) (lf 8486484154289517969454) (lf 65425170178103) (lf 65425170178103)) (node (lf 16980353229) (lf 15234170912) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756220) (lf 1153003977911222292) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12819062927) (lf 1144014369366392839) (lf 1153043563148984382) (lf 12819062927)) (node (lf 1564847) (lf 9298077847537477845046) (lf 1564847) (lf 1564847)) (node (lf 62129454243941) (lf 1044959919931719728) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227927) (lf 990883187553255446) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3440975) (lf 114361826246688) (lf 1597579)) (node (lf 3959791659) (lf 1080990361923141639) (lf 3959791659) (lf 3959791659)) (node (lf 1495254455082893380) (lf 8855464095949909688410) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 17114734831) (lf 138004280344680) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 3539325) (lf 792724797640802342) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1135024762163740716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 1022408384810631188) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072821) (lf 1153002877996924942) (lf 2072821) (lf 2072821))) (node (node (lf 2214797335) (lf 1135002772535476270) (lf 120959030247480) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 8043600170231632674868) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587351) (lf 127558583386144) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 936838892378947604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 87650737709102135901454371) (lf 1135009369000722437) (lf 999920076843630662) (lf 87650737709102135901454371)) (node (lf 140750240579760) (lf 8855473083357955145782) (lf 140750240579760) (lf 140750240579760)) (node (lf 132506789388489) (lf 127558583386168) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 936853186164539414) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3318163) (lf 17181573152) (lf 188423)) (node (lf 33538124849165) (lf 1144046255808168048) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 9372081023002843512934) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507191877809) (lf 8191020978444014092300) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 95666437472300) (lf 936853187238281254) (lf 2214731791)) (node (lf 12550840499) (lf 1144052852273938476) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 124804636344342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023607) (lf 1153011674090078222) (lf 2023607) (lf 2023607))) (node (node (lf 1270046982567772170) (lf 1026919677798285319) (lf 127558113624120) (lf 1270046982567772170)) (node (lf 1548349) (lf 9298077846437966217268) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1022439172210409508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 999880487445397524) (lf 3162371) (lf 3162371))) (node (node (lf 810740302977712260) (lf 1135019264605519877) (lf 140752388325470) (lf 810740302977712260)) (node (lf 97926681079912863791333380) (lf 9298122885732774887482) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007691) (lf 1022439173821022268) (lf 1007691) (lf 1007691)) (node (lf 3522863) (lf 8560289131788860375062) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 936845490522554404) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 963869282075574316) (lf 34637770711055) (lf 34637770711055)) (node (lf 1504262754990080014) (lf 1022424876948422668) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 958547) (lf 8191093036038052151308) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 125353386082348) (lf 120958090674224) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 8043618181331607306286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696389844703002698) (lf 140754333909014) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140753999134936) (lf 990896381156114446) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 14832328853) (lf 963870384741597238) (lf 1153040264479834172) (lf 14832328853)) (node (lf 16980091061) (lf 9298239976024551850036) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 140752723427366) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178765) (lf 1153049057888632852) (lf 3178765) (lf 3178765))) (node (node (lf 127005338443943) (lf 1080981567373705302) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 8043744298613848326220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 1022435875822960708) (lf 1663147) (lf 1663147)) (node (lf 3277113) (lf 8191210137324945391642) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 114361020842016) (lf 548875)) (node (lf 7046832169) (lf 1035953267547095140) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 16846127312) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3473779) (lf 8191237164420267802660) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 1080966172666970156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 981902380672499858) (lf 1022420479036063758) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 8191246158425383026700) (lf 2056371) (lf 2056371))) (node (node (lf 10256632912558071889926) (lf 918829990421299246) (lf 990910677089189936) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 8486529190285791756334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 124807320944672) (lf 778331) (lf 778331)) (node (lf 141304224522429) (lf 738671705165398036) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14966513807) (lf 963872583764852794) (lf 972891881875374148) (lf 14966513807)) (node (lf 12819325111) (lf 8486466144289054965814) (lf 12819325111) (lf 12819325111)) (node (lf 62129454227497) (lf 140754334122032) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162395) (lf 990888685111476246) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 114361960480800) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1135033558995271782) (lf 11745452195) (lf 11745452195)) (node (lf 1495254455082844172) (lf 9298194960918998990938) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 17114718383) (lf 140753059471464) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270329483268) (lf 3441023) (lf 1153018272770555942) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 1080983764853276716) (lf 11879702673) (lf 11879702673)) (node (lf 122610110882003) (lf 1022424877485293588) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 936831195394785294) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 1144009971790233646) (lf 999906875724562488) (lf 3825410069)) (node (lf 1531963) (lf 9371765743541136310324) (lf 1531963) (lf 1531963)) (node (lf 193520355442720) (lf 747687706351681572) (lf 193520355442720) (lf 193520355442720)) (node (lf 9445881521099197104318) (lf 7231871355800711905300) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11476983971) (lf 1144016568860000314) (lf 999917878491463768) (lf 11476983971)) (node (lf 4765294659) (lf 9372026953419035902006) (lf 4765294659) (lf 4765294659)) (node (lf 16175145161) (lf 1022421581634715708) (lf 16175145161) (lf 16175145161)) (node (lf 3260711) (lf 1153029266813255702) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3473761) (lf 17181671456) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1144052852877934716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 1022395190134030348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057660081) (lf 8191029985643268849676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288604689) (lf 98964972404780) (lf 8191246172719034187814) (lf 3288604689)) (node (lf 12282388643) (lf 9297969756748374245422) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 124804636540950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 792711603501269006) (lf 16577781975) (lf 16577781975))) (node (node (lf 1532059) (lf 1080962875541815348) (lf 1153025970828460092) (lf 1532059)) (node (lf 68723570810925) (lf 9298122882434240004148) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 1022413883576811558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326211) (lf 8191201126827155750932) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682362613892) (lf 1144026464464650316) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412634141899923931268) (lf 8855419042361449857082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 140752723607612) (lf 1941731) (lf 1941731)) (node (lf 3309873) (lf 114359544315930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384583) (lf 3309929) (lf 855774093315080228) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 1135006070465789996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955422757064) (lf 138002669076492) (lf 131955422757064) (lf 131955422757064)) (node (lf 974899) (lf 8191102043237306908684) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 131950321729580) (lf 1153024870511509552) (lf 12013707411)) (node (lf 99517816152213) (lf 9297996778346138517550) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825607806998102042) (lf 1022420479841370138) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056315) (lf 1153030365788028942) (lf 2056315) (lf 2056315))) (node (node (lf 12684796045) (lf 981884783385329718) (lf 1153043563014766652) (lf 12684796045)) (node (lf 69823216705583) (lf 7896044233139708969014) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 1022420481317765168) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 855766396733489174) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298467) (lf 1144031962157006934) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 9371909871923351961676) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 1044959921273897028) (lf 8389533805) (lf 8389533805)) (node (lf 3391803) (lf 120960238960666) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 140749299908640) (lf 1204357)) (node (lf 15637749927) (lf 1135032458745249797) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 9371972927815693402198) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 127558584238184) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3187075) (lf 999913477492162596) (lf 9597722763)) (node (lf 1450033) (lf 981896874993221676) (lf 1450033) (lf 1450033)) (node (lf 1531287650886631492) (lf 124808529559566) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 9224480056518695862450) (lf 140751448145932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12282175639) (lf 981880385204600878) (lf 140752253747248) (lf 12282175639)) (node (lf 135801968320663) (lf 8855473078959908634670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1040479) (lf 138001997414432) (lf 1040479) (lf 1040479)) (node (lf 9445872513899808129212) (lf 114359141662740) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122056126677134) (lf 1026922978548154426) (lf 140751448604740) (lf 122056126677134)) (node (lf 140200551833775) (lf 8412697182392592056374) (lf 140200551833775) (lf 140200551833775)) (node (lf 132506789404901) (lf 124807723647032) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178785) (lf 891795194289520662) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3424599) (lf 140750642249760) (lf 303109)) (node (lf 12550758539) (lf 1144040758250029158) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 9372081016405773746266) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992432) (lf 936826797213990924) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 95666437472263) (lf 999890383050047526) (lf 1171471)) (node (lf 1080961229026295952) (lf 1080989262411497516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653084887) (lf 124808529608724) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 792711602964267022) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 837768490630152197) (lf 14765654072) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 8412553066105004310580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 1022420480512458788) (lf 843875) (lf 843875)) (node (lf 17249067261) (lf 936845489448812564) (lf 17249067261) (lf 17249067261))) (node (node (lf 29140078338083) (lf 981896877879017548) (lf 127558114476136) (lf 29140078338083)) (node (lf 13624729795) (lf 8412634134196832010298) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 1022425979681292348) (lf 893027) (lf 893027)) (node (lf 3440941) (lf 120960238927894) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204807) (lf 3391845) (lf 6936723459416915230756) (lf 204807)) (node (lf 34637904994347) (lf 918829986595848236) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898083468) (lf 124803965255692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107210014928) (lf 1153006176397639692) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456909) (lf 102258474057735) (lf 140751448358950) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 7896026214343152943150) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729161) (lf 1022425977131155478) (lf 729161) (lf 729161)) (node (lf 17249001689) (lf 8560081961807954444302) (lf 17249001689) (lf 17249001689))) (node (node (lf 14698111115) (lf 1144013269854748677) (lf 936857586761252924) (lf 14698111115)) (node (lf 1548475) (lf 8855419039062914973748) (lf 1548475) (lf 1548475)) (node (lf 128108474179749) (lf 1022421580158320678) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567))) (node (node (lf 30239724199971) (lf 981902372551442439) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 9298185936127558189114) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 124808529952830) (lf 1958115) (lf 1958115)) (node (lf 3473717) (lf 1153011674895384602) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384581) (lf 3457387) (lf 140748494667812) (lf 1384581)) (node (lf 105015240155307) (lf 963870381587218476) (lf 105015240155307) (lf 105015240155307)) (node (lf 131955422724240) (lf 1130525561656688652) (lf 131955422724240) (lf 131955422724240)) (node (lf 111830139851395718072385586) (lf 8191147079233580695564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 138546786959367) (lf 1153025970023153712) (lf 14161207443)) (node (lf 1098981675319574676) (lf 8486421103894734667822) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956933029675210) (lf 1044959918455324698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007675) (lf 999920073085534222) (lf 1007675) (lf 1007675))) (node (node (lf 103364428988556) (lf 1080963975053443126) (lf 990900782423916606) (lf 103364428988556)) (node (lf 1432213954964668462) (lf 8855274924974350483510) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 131407143297191) (lf 124808529838128) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 140747554947094) (lf 3326223) (lf 3326223))) (node (node (lf 8486322021408760414342) (lf 1035947770123173978) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 8855464088253328293964) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 138002669551686) (lf 7315693645) (lf 7315693645)) (node (lf 3522875) (lf 999920073890840602) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 999889283538255904) (lf 155653)) (node (lf 3288670247) (lf 1135026961187028999) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 9371981929517390020684) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 140752723689542) (lf 16175177957) (lf 16175177957))) (node (node (lf 1384601) (lf 3441009) (lf 8191201135623248773156) (lf 1384601)) (node (lf 131404458762415) (lf 1135007169977434156) (lf 131404458762415) (lf 131404458762415)) (node (lf 680003) (lf 124804099473422) (lf 680003) (lf 680003)) (node (lf 2007219) (lf 140746884055052) (lf 2007219) (lf 2007219))) (node (node (lf 3556941843) (lf 810743599364210734) (lf 8191246178216592326704) (lf 3556941843)) (node (lf 31339772796967) (lf 9298122879135705120814) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766861) (lf 137999849668640) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072701) (lf 675621311724306452) (lf 2072701) (lf 2072701))) (node (node (lf 10403111055) (lf 1135007170716205110) (lf 990910678028714046) (lf 10403111055)) (node (lf 12819292335) (lf 8412634131997808754742) (lf 12819292335) (lf 12819292335)) (node (lf 9076843046387410583718) (lf 138003474677808) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 1153011674626949142) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3490125) (lf 122052099375136) (lf 1597575)) (node (lf 1400875) (lf 1144039658738401380) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 9372026971011221946454) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 124809469722718) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476787339) (lf 3441021) (lf 1044956070835716132) (lf 11476787339)) (node (lf 62125695688721) (lf 981902372551442476) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 124804502126612) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 1153043559793541132) (lf 958565) (lf 958565))) (node (node (lf 7896026202252887867526) (lf 1080959577006932014) (lf 1044938474622779448) (lf 7896026202252887867526)) (node (lf 1107989974220062870) (lf 9372080992216517935150) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140202699612375) (lf 15235514400) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 6125057704176870785044) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 158331889188880) (lf 1080966174076698682) (lf 999913479773864006) (lf 158331889188880)) (node (lf 17248526513) (lf 8486529194683838267446) (lf 17248526513) (lf 17248526513)) (node (lf 15638257865) (lf 15235514424) (lf 15638257865) (lf 15638257865)) (node (lf 3195173) (lf 140747555143702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3473755) (lf 14765654048) (lf 1613957)) (node (lf 26941055082509) (lf 1144046255204073477) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 9372081021903331885156) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192074449) (lf 6493920523659648335884) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 783705509597364358) (lf 131950321729543) (lf 8191201136722760400934) (lf 783705509597364358)) (node (lf 3557187603) (lf 1144040757645852716) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 140752723279892) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 6493992582353198022670) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 981883683739484212) (lf 999917870841004088) (lf 1269787)) (node (lf 9224227824150619963546) (lf 8043699249423435006004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 114360215953444) (lf 1859779) (lf 1859779)) (node (lf 2105597) (lf 114359141859348) (lf 2105597) (lf 2105597))) (node (node (lf 88255274414891845003001860) (lf 1035940073541779532) (lf 999920078051590232) (lf 88255274414891845003001860)) (node (lf 5167980613) (lf 8043744288718243676218) (lf 5167980613) (lf 5167980613)) (node (lf 909355) (lf 120958896332860) (lf 909355) (lf 909355)) (node (lf 3408175) (lf 999920073622405142) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598033) (lf 3359079) (lf 1153012775078117412) (lf 598033)) (node (lf 61027123601455) (lf 1144009971319816236) (lf 61027123601455) (lf 61027123601455)) (node (lf 1504253957554880526) (lf 846753702403866636) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 9445818463007429755056) (lf 140746883858444) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1543675923) (lf 119855827861548) (lf 1153043561538371622) (lf 1543675923)) (node (lf 33538661720085) (lf 9371765740242601426990) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 1130525562327777302) (lf 1794139) (lf 1794139)) (node (lf 17248887001) (lf 140747018272782) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698373275) (lf 837769590141796359) (lf 999913479102775356) (lf 14698373275)) (node (lf 1548469) (lf 8855473082258443518004) (lf 1548469) (lf 1548469)) (node (lf 9003074083391570215076) (lf 1022439172344627238) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260681) (lf 140751448211476) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952419553286) (lf 1035945570965700694) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 9298239979323086733370) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 140754334236734) (lf 1859755) (lf 1859755)) (node (lf 3178809) (lf 999883785980280858) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 999890383049900064) (lf 548871)) (node (lf 3825541157) (lf 1144034160575987719) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 8412697199984778100822) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 138003206504536) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 3359091) (lf 1153025969217847332) (lf 1138699)) (node (lf 131403384938639) (lf 981886979388424236) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1022413881966198798) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1153025967607234572) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 837765197128482862) (lf 999913478297468976) (lf 12147957909)) (node (lf 31339772698647) (lf 8855419035764380090414) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553297944780) (lf 16844783648) (lf 138553297944780) (lf 138553297944780)) (node (lf 1711436586065690684) (lf 936833394820726804) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14966546575) (lf 1144014369970962486) (lf 1153049060707205182) (lf 14966546575)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498697) (lf 140749300326448) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277079) (lf 8191102048734865047574) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3457359) (lf 120958896013344) (lf 1335443)) (node (lf 3959808043) (lf 1135033558256893957) (lf 3959808043) (lf 3959808043)) (node (lf 1495237412451287052) (lf 9298185953719744233562) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194287) (lf 17181728988) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 7010555472807673069606) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 1144031961552699436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 124804502323220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 6124994650483552600078) (lf 2007269) (lf 2007269))) (node (node (lf 3825410071) (lf 1135002771930857479) (lf 999903577189630008) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 8486322028001467220020) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139652943790294) (lf 17181728800) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445881521099734106334) (lf 8191093040436098662420) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11208532131) (lf 1135009369605242938) (lf 140752253927494) (lf 11208532131)) (node (lf 17181425840) (lf 9298194941127789690934) (lf 17181425840) (lf 17181425840)) (node (lf 132506789388457) (lf 17181728824) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 990896381692985366) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3375457) (lf 140751984590880) (lf 319495)) (node (lf 59927477723173) (lf 1144052852273938437) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793800333) (lf 9372081028500401651824) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856721) (lf 1153002877862707212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473615) (lf 95660598984711) (lf 990896382766727206) (lf 3288473615)) (node (lf 12148170915) (lf 6862999539014284247086) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1022407285433204758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 7305658328797149446158) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064574753816586) (lf 1035926877187244037) (lf 17181671480) (lf 1270064574753816586)) (node (lf 33539064504365) (lf 9371864822732938641460) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 1044959919126413348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195139) (lf 140747420925972) (lf 3195139) (lf 3195139))) (node (node (lf 1026913085091496068) (lf 1135019265209892940) (lf 140753059414120) (lf 1026913085091496068)) (node (lf 125907840311491) (lf 9371909862027747311674) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 1044938474623098940) (lf 614443) (lf 614443)) (node (lf 3211569) (lf 1153043560464629782) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1106053) (lf 3539303) (lf 8560081973902582349860) (lf 1106053)) (node (lf 91276186993368266130636814) (lf 981883680853491756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879004368910) (lf 1130511268005314572) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 958515) (lf 1153011673955860492) (lf 958515) (lf 958515))) (node (node (lf 3422740499) (lf 126450682658821) (lf 999895880608186416) (lf 3422740499)) (node (lf 93091568025198314593222676) (lf 8412553062806469427246) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765696389844703002650) (lf 1022407285701640218) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 135256306680024) (lf 936856484162600974) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12684845197) (lf 963870384875814966) (lf 999920076172542012) (lf 12684845197)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 140754334040102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195149) (lf 936833394954944534) (lf 3195149) (lf 3195149))) (node (node (lf 127005875314855) (lf 1135024762768031830) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789254) (lf 8486466156383682871372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 124809335308356) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309881) (lf 936857584479551514) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 120958090608672) (lf 286739)) (node (lf 7046897705) (lf 1035953267681312868) (lf 7046897705) (lf 7046897705)) (node (lf 630859) (lf 9371927891819419615318) (lf 630859) (lf 630859)) (node (lf 7584211047) (lf 122059750137950) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812062219) (lf 3506547) (lf 1153029267752779812) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 1135009369000722476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973368901) (lf 1022424877082640398) (lf 5973368901) (lf 5973368901)) (node (lf 1859795) (lf 1153030365653811212) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 963865986695086126) (lf 8191327243009885143088) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 8855464071760653877294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604059) (lf 124807723647008) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513900345131228) (lf 792714901499150356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966841495) (lf 963872583899070522) (lf 120960239304772) (lf 14966841495)) (node (lf 12819325103) (lf 8855401025763917086774) (lf 12819325103) (lf 12819325103)) (node (lf 13282128667113555558440) (lf 103360737280056) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195163) (lf 8191147084731138834454) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3490133) (lf 120959030247456) (lf 1089541)) (node (lf 12550791339) (lf 1144040757645852677) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 9371981937213971415130) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788341934) (lf 639588115048153100) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13758472331) (lf 3473791) (lf 855775192826708006) (lf 13758472331)) (node (lf 16174686383) (lf 1135026961187029036) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 1130511268542185492) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 8191029986742780477454) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893717) (lf 1144009971319816199) (lf 140750642249784) (lf 5972893717)) (node (lf 34638710399003) (lf 7527109350565335220276) (lf 34638710399003) (lf 34638710399003)) (node (lf 23623090208) (lf 1022413883442593828) (lf 23623090208) (lf 23623090208)) (node (lf 9408965512754617893054) (lf 8191102047635353419796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013854883) (lf 1144016568389681159) (lf 1044953874765250648) (lf 12013854883)) (node (lf 13356277955) (lf 9372080996614564446262) (lf 13356277955) (lf 13356277955)) (node (lf 16175145129) (lf 882808887701962812) (lf 16175145129) (lf 16175145129)) (node (lf 3309863) (lf 936857584211116054) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3490145) (lf 1044957166320730144) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 810743593928343596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 1022398488668962828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419314385) (lf 1153003977374351372) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956877) (lf 100064484048940) (lf 1153030367398641702) (lf 9731956877)) (node (lf 12282388627) (lf 9371756733043346669614) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 846759199962005526) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7231916388498450808846) (lf 16577781943) (lf 16577781943))) (node (node (lf 1794203) (lf 1135006070465789957) (lf 936856487249608764) (lf 1794203)) (node (lf 1423171021246464044) (lf 9371909858729212428340) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 130307766132933) (lf 124805710282790) (lf 130307766132933) (lf 130307766132933)) (node (lf 3416479) (lf 1153024868632461332) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 1144026463994478599) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9298140900131284402234) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056429) (lf 140754334220348) (lf 2056429) (lf 2056429)) (node (lf 3326257) (lf 999883785980084250) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1646727) (lf 3342697) (lf 114360215601188) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 1144013269854748716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912656949392) (lf 1022435872064864268) (lf 114912656949392) (lf 114912656949392)) (node (lf 811091) (lf 1153012773467504652) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 131950455947308) (lf 936853187909369904) (lf 14161191059)) (node (lf 103915996881045) (lf 9371783754641110941742) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350219) (lf 1022424877887946778) (lf 122610379350219) (lf 122610379350219)) (node (lf 1024123) (lf 120960238862350) (lf 1024123) (lf 1024123))) (node (node (lf 14832279693) (lf 1026920779524898870) (lf 1153049060572987452) (lf 14832279693)) (node (lf 69823216672815) (lf 8043618185729653817398) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 1022421580829409328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 114359275880470) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 1026940570734198874) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286983) (lf 8855419052257054507084) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 140752723673156) (lf 7584194637) (lf 7584194637)) (node (lf 3440955) (lf 1044949473094860826) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 104457765847072) (lf 1335429)) (node (lf 11879653541) (lf 1135032459349426276) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 8855473100950141190230) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 138004280246376) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 3219847) (lf 1044949473765949476) (lf 10403029131)) (node (lf 26941189365801) (lf 1026932871938015276) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531272257321074708) (lf 138002669092878) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2007157) (lf 990910674673270796) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 981880385338818606) (lf 1153043562209460272) (lf 14429659287)) (node (lf 855784546461073558) (lf 9298194936729743179822) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087639) (lf 13959454752) (lf 6376087639) (lf 6376087639)) (node (lf 9335178535360133824700) (lf 972858889278324756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122058542629014) (lf 1026922978682372154) (lf 999920076709412932) (lf 122058542629014)) (node (lf 17114325175) (lf 8486484158687564480566) (lf 17114325175) (lf 17114325175)) (node (lf 15638257893) (lf 13959454776) (lf 15638257893) (lf 15638257893)) (node (lf 3211553) (lf 114359276077078) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3473751) (lf 114362497417248) (lf 565253)) (node (lf 837765199679471754) (lf 1135039055815114757) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 9298194966416557129828) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992432) (lf 8190993956846249820172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3154255887) (lf 100064484048903) (lf 1044926379994841126) (lf 3154255887)) (node (lf 1466419) (lf 1135032458745249836) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 138002669142036) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 114358739009550) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 837768495663366196) (lf 122059750096952) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 8855274923874838855732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811075) (lf 1022421580024102948) (lf 811075) (lf 811075)) (node (lf 17249067249) (lf 990888684977258516) (lf 17249067249) (lf 17249067249))) (node (node (lf 55528357437477) (lf 981896878013235276) (lf 17181671632) (lf 55528357437477)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 114361826566204) (lf 893003) (lf 893003)) (node (lf 3457325) (lf 999913476552638486) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335879) (lf 3424613) (lf 7010510435711887654948) (lf 335879)) (node (lf 26941189349391) (lf 981880382318559276) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375956551) (lf 1022407284762116108) (lf 6375956551) (lf 6375956551)) (node (lf 9445818464107210014896) (lf 792710503452639244) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940557) (lf 102263641554988) (lf 8191327237512327004198) (lf 14026940557)) (node (lf 1482805) (lf 8043600166933097791534) (lf 1482805) (lf 1482805)) (node (lf 729113) (lf 138002669158422) (lf 729113) (lf 729113)) (node (lf 16577798361) (lf 1153018271159943182) (lf 16577798361) (lf 16577798361))) (node (node (lf 14698373275) (lf 1144013270325116980) (lf 8191246184813662093372) (lf 14698373275)) (node (lf 16980091067) (lf 9298140896832749518900) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 1022424878693253158) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3383707) (lf 972891878654148628) (lf 3383707) (lf 3383707))) (node (node (lf 56628540203047) (lf 981902375571374166) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839069255) (lf 9371972912422530613306) (lf 5839069255) (lf 5839069255)) (node (lf 2056431) (lf 124809335259198) (lf 2056431) (lf 2056431)) (node (lf 3506485) (lf 6936723453919357091866) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646725) (lf 3506539) (lf 7010609514903689986084) (lf 1646725)) (node (lf 97318524510351) (lf 981884780365135916) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823225868432) (lf 1044959917515800588) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023669) (lf 1153018271025725452) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 138547525812268) (lf 8191237171017337569328) (lf 12013756563)) (node (lf 1098977826827436180) (lf 9298077843139431333934) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675162) (lf 140752723329050) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072827) (lf 140752253468686) (lf 2072827) (lf 2072827))) (node (node (lf 120956615032972) (lf 1080963973643681799) (lf 8191246185913173721150) (lf 120956615032972)) (node (lf 12819325111) (lf 9297996782744185028662) (lf 12819325111) (lf 12819325111)) (node (lf 135805189808295) (lf 114361021456432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178773) (lf 738672806019235862) (lf 3178773) (lf 3178773))) (node (node (lf 8486322024707362447494) (lf 1080983766262743130) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047159881) (lf 9298185946023162839116) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 1022435875957178438) (lf 7315693613) (lf 7315693613)) (node (lf 3178813) (lf 140752253567002) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 140748494503968) (lf 90119)) (node (lf 3825541159) (lf 1135026961925505114) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 9298239989218691383372) (lf 14027399365) (lf 14027399365)) (node (lf 16980517101) (lf 140754334302278) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646745) (lf 3457393) (lf 1153024869706203172) (lf 1646745)) (node (lf 131403519221903) (lf 1144014369366392876) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 137998239006734) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 1153024868095590412) (lf 2056439) (lf 2056439))) (node (node (lf 3556974613) (lf 819750798618968110) (lf 1153030368069730352) (lf 3556974613)) (node (lf 34638441930791) (lf 9371909855430677545006) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853197) (lf 124806381305888) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065756268) (lf 936831195797438484) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819062935) (lf 1144014369366392837) (lf 999920076306759742) (lf 12819062935)) (node (lf 1564855) (lf 8486421108292781178934) (lf 1564855) (lf 1564855)) (node (lf 9076870067985174806694) (lf 1022439173015715888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 7305658333195195957270) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3359055) (lf 127550328602656) (lf 1204363)) (node (lf 3154485291) (lf 1080990361923141637) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 9372081014206750490710) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 138003609256030) (lf 909359) (lf 909359))) (node (node (lf 13624270987) (lf 3473789) (lf 140752253648932) (lf 13624270987)) (node (lf 62125695672361) (lf 1026938369496236076) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 137998641659924) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564533) (lf 1153049057351761932) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 1080959577141149742) (lf 140750105313336) (lf 1253401)) (node (lf 9076653868811560468630) (lf 6863008549512073887796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070935) (lf 124809468690464) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902398014) (lf 6936714443421567451156) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1335331) (lf 1080966172666970119) (lf 140751448621126) (lf 1335331)) (node (lf 12752224432) (lf 9298185933928534933558) (lf 12752224432) (lf 12752224432)) (node (lf 15638257833) (lf 16846127160) (lf 15638257833) (lf 15638257833)) (node (lf 3227941) (lf 8191201127926667378710) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3490139) (lf 122059750096928) (lf 1105927)) (node (lf 33538393350157) (lf 1144046255673950320) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 9298240003512342544486) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192074417) (lf 7231790286609372577804) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 138547391594503) (lf 1153024869840420902) (lf 1187857)) (node (lf 3959873587) (lf 1135039055815114796) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 140754333892628) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 936838891976294414) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 981883683873701940) (lf 140751984590904) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 8412634130898297126964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 124808529739812) (lf 1859747) (lf 1859747)) (node (lf 17249050865) (lf 972858889278521364) (lf 17249050865) (lf 17249050865))) (node (node (lf 125905424130211) (lf 1080976069681348684) (lf 140752254074968) (lf 125905424130211)) (node (lf 6778593349) (lf 8486466146488078221370) (lf 6778593349) (lf 6778593349)) (node (lf 811083) (lf 124809335242812) (lf 811083) (lf 811083)) (node (lf 3440943) (lf 1044956069896192022) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598041) (lf 3408231) (lf 792723698129174564) (lf 598041)) (node (lf 25841409253391) (lf 819754091852234796) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262753647902734) (lf 1022420478901846028) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 974965) (lf 7231862344203410636812) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 125353251864620) (lf 1153049059096592422) (lf 1812111379)) (node (lf 64324987297813) (lf 7527109347266800336942) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232909840411) (lf 1044959918186889238) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153056760913527000) (lf 1153024868229808142) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10403094669) (lf 837769595309211702) (lf 140751448539196) (lf 10403094669)) (node (lf 16980091061) (lf 9298194940028278063156) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 8191327227616722354196) (lf 3293449) (lf 3293449))) (node (node (lf 96218610196643) (lf 1035945571099918422) (lf 96218610196643) (lf 96218610196643)) (node (lf 963880284776317062) (lf 9372026955618059157562) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056395) (lf 1022425980218163268) (lf 2056395) (lf 2056395)) (node (lf 3211577) (lf 140747823579162) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 140748628738080) (lf 155659)) (node (lf 7046766629) (lf 1144034161180262490) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 8486484176279750525014) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 14765654115) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 3391859) (lf 936856485638996004) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 1026922976333217836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569923) (lf 124804099670030) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 936856484028383244) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 837765192095219719) (lf 1044949474571255856) (lf 810731505810817156)) (node (lf 34638307581975) (lf 9298140893534214635566) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 103360737280032) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 8191048004439824875540) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841499) (lf 918836587491065914) (lf 936857587298123844) (lf 14966841499)) (node (lf 2089151) (lf 8043744286519220420662) (lf 2089151) (lf 2089151)) (node (lf 62129454243913) (lf 140752723509296) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293463) (lf 1153012774138593302) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3490127) (lf 999902477677985824) (lf 1597587)) (node (lf 3959775267) (lf 1135033558861054054) (lf 3959775267) (lf 3959775267)) (node (lf 1495254455082893324) (lf 9371972930014716657754) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 17114718439) (lf 17181925596) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 8191147093527231856678) (lf 9887797105876965343236)) (node (lf 11216124826914660876304) (lf 1026940568519524396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151126) (lf 846758100450377748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 6493929531958414721038) (lf 2007221) (lf 2007221))) (node (node (lf 5972893719) (lf 1135002772669693998) (lf 140750239547448) (lf 5972893719)) (node (lf 1405154423445192728) (lf 8855256909476329340980) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6376071201) (lf 17181925408) (lf 6376071201) (lf 6376071201)) (node (lf 9445881521099734106302) (lf 1153011674492731412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11476967587) (lf 1135009369739460666) (lf 1153049061244076102) (lf 11476967587)) (node (lf 17181409456) (lf 9371981917422762115126) (lf 17181409456) (lf 17181409456)) (node (lf 15638241481) (lf 17181925432) (lf 15638241481) (lf 15638241481)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3408225) (lf 122060555403296) (lf 581639)) (node (lf 90671650296583557193433100) (lf 1144052852743716988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 124805710831654) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057856689) (lf 6493929530858903093260) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 95666571690028) (lf 8191210143922015158310) (lf 2214731789)) (node (lf 12148170899) (lf 8043591159733843034158) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1022408384944848918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 936839991487938574) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269907) (lf 1035926879268028468) (lf 140752387293240) (lf 1269907)) (node (lf 68723570860085) (lf 8043744285419708792884) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 140752723410980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227907) (lf 7010609506107596963860) (lf 3227907) (lf 3227907))) (node (node (lf 8412526037914533249156) (lf 1135019264605519879) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 8412697184591615311930) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133264657432618) (lf 1044959920737026108) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244337) (lf 1153049058022850582) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187975) (lf 3178857) (lf 1153018272636338212) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 1026919677798285356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 1022425976460066828) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 6936723446222775697420) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 126452763508780) (lf 1044931877552980016) (lf 10134659219)) (node (lf 103915996995749) (lf 8486340039101441851438) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696389844702937114) (lf 1022408385213284378) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140753999036632) (lf 1153029266276384782) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14832328845) (lf 981884783251111990) (lf 140752253845564) (lf 14832328845)) (node (lf 34638576148527) (lf 9372080995515052818484) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 124806381371440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 1153006177068728342) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360931) (lf 1135024762902249558) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575395639430) (lf 8855401037858544992332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 1022439174357893188) (lf 1941613) (lf 1941613)) (node (lf 3326265) (lf 8191246166121964421146) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 999895880608120864) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1080989263820882020) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 8855464093750886432854) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 124809469624414) (lf 8523751535) (lf 8523751535))) (node (node (lf 2885902347) (lf 3252619) (lf 8191246171619522560036) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 1144016568389681196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5570600981) (lf 1022425976594284558) (lf 5570600981) (lf 5570600981)) (node (lf 1859763) (lf 120960238845964) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 963865983540641799) (lf 1153040263674527792) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 9298185929530488422446) (lf 105015642841255) (lf 105015642841255)) (node (lf 778327) (lf 138001863180320) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 81367618813972) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966841487) (lf 981886979388424199) (lf 999913479639646276) (lf 14966841487)) (node (lf 17114325179) (lf 9298122883533751631926) (lf 17114325179) (lf 17114325179)) (node (lf 13282160193960348811304) (lf 124807186710584) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3244315) (lf 8560081966206000955414) (lf 3244315) (lf 3244315)))) (node (node (node (lf 106501) (lf 3539285) (lf 999903577189629984) (lf 106501)) (node (lf 11745452171) (lf 1144040758115811430) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 9298239996915272777818) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974385) (lf 6493893502061884063756) (lf 1974385) (lf 1974385))) (node (node (lf 13758505101) (lf 3506559) (lf 114360349818918) (lf 13758505101)) (node (lf 16174686377) (lf 1144034160575987756) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 1022425976996937748) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 1144009971924451374) (lf 999907975236206648) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 7896044232040197341236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520355442720) (lf 124805576065060) (lf 193520355442720) (lf 193520355442720)) (node (lf 17249067261) (lf 8560036929110215540756) (lf 17249067261) (lf 17249067261))) (node (node (lf 8338730055520019054755) (lf 1144016568994218042) (lf 140751985573976) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 7896125300132025040954) (lf 13624713411) (lf 13624713411)) (node (lf 8855486620552901755048) (lf 1022424880169648188) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326247) (lf 8191246163922941165590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3514795) (lf 140752387293216) (lf 1630343)) (node (lf 1433647) (lf 819750793317302316) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1022399588180606988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789224625) (lf 936833394283855884) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 102258474057733) (lf 120960239058982) (lf 11879456911)) (node (lf 12550824099) (lf 6863008546213539004462) (lf 12550824099) (lf 12550824099)) (node (lf 729175) (lf 1022420479572934678) (lf 729175) (lf 729175)) (node (lf 16577650871) (lf 936845489046159374) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 1135006071070359604) (lf 8191237177614407335996) (lf 12550627475)) (node (lf 1423205656064065580) (lf 8412697181293080428596) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 130307766132901) (lf 846767996055027750) (lf 130307766132901) (lf 130307766132901)) (node (lf 3482023) (lf 936853186030321684) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 1144026464598868044) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878448541828) (lf 9371927876426256826426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941707) (lf 1022424880303865918) (lf 1941707) (lf 1941707)) (node (lf 3375413) (lf 140747823382554) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187973) (lf 3359083) (lf 120957285367844) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 837769590141796396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080978823225868432) (lf 124809334849548) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 811059) (lf 936845488911941644) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 138546786959365) (lf 990896383437815856) (lf 10403111059)) (node (lf 846776247694688404) (lf 7896125293534955274286) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610379350171) (lf 124808529657882) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040507) (lf 140751448162318) (lf 1040507) (lf 1040507))) (node (node (lf 14832607381) (lf 1035927978779656246) (lf 1153029269497610302) (lf 14832607381)) (node (lf 1432213954964701238) (lf 8412553067204515938358) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 135805324288167) (lf 1022424879364341808) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260687) (lf 120956345647126) (lf 3260687) (lf 3260687))) (node (node (lf 6715398561535624495238) (lf 1026940570868416602) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 9298140910026889052236) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 140754334285892) (lf 7584194605) (lf 7584194605)) (node (lf 3473723) (lf 140751448260634) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 13959102496) (lf 1597573)) (node (lf 15637749925) (lf 1135032459483644004) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 9298194958719975735382) (lf 14698520779) (lf 14698520779)) (node (lf 909415) (lf 17181728976) (lf 909415) (lf 909415))) (node (node (lf 11476770955) (lf 3375485) (lf 140751448342564) (lf 11476770955)) (node (lf 26941189365777) (lf 1080976068271767596) (lf 26941189365777) (lf 26941189365777)) (node (lf 1531287650886631444) (lf 1044959917650018318) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 8389566565) (lf 1153040261258608652) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282159251) (lf 1026916381478387758) (lf 1153049059767681072) (lf 12282159251)) (node (lf 1107989974220161190) (lf 9371981913024715604014) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364451415) (lf 15235416096) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 120956211429396) (lf 2089087) (lf 2089087))) (node (node (lf 122058542629006) (lf 1035930175722176517) (lf 140752253911108) (lf 122058542629006)) (node (lf 12819341489) (lf 8855419040162426601526) (lf 12819341489) (lf 12819341489)) (node (lf 128108608659625) (lf 15235416120) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244321) (lf 120956345843734) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3359067) (lf 120959567183904) (lf 1155205)) (node (lf 26941055131661) (lf 1135039056419192944) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 9371981942711529554020) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657386792662171696) (lf 1152999579327774732) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9961448974183116652550) (lf 117656804573189) (lf 140748628885542) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 1144039658134208556) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1022439171136667668) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 120955808776206) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 837768490630152199) (lf 127557308317752) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 9297996781644673400884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811043) (lf 1022424878559035428) (lf 811043) (lf 811043)) (node (lf 2105599) (lf 8191147083631627206676) (lf 2105599) (lf 2105599))) (node (node (lf 55528894341157) (lf 1026932874152804428) (lf 1044957173300133982) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8855355991966666555450) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 124808529936444) (lf 892971) (lf 892971)) (node (lf 3506477) (lf 1044949472826425366) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598023) (lf 3457381) (lf 7231871364596804927524) (lf 598023)) (node (lf 34637904994343) (lf 1026916379263352876) (lf 34637904994343) (lf 34637904994343)) (node (lf 5033746447) (lf 1022408384273760268) (lf 5033746447) (lf 5033746447)) (node (lf 8892402629997261095088) (lf 114358604791820) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027202705) (lf 112159112134700) (lf 1153040263003439142) (lf 14027202705)) (node (lf 33538930286629) (lf 8486322024702932336686) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384969) (lf 124809334931478) (lf 14564384969) (lf 14564384969)) (node (lf 17248985321) (lf 114358739206158) (lf 17248985321) (lf 17248985321))) (node (node (lf 12550627475) (lf 1144013269854748679) (lf 1153030368875036732) (lf 12550627475)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229092) (lf 1022425978204897318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178761) (lf 120960238911508) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 1026938371710943318) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6912925767) (lf 8855473085556978401338) (lf 6912925767) (lf 6912925767)) (node (lf 1958091) (lf 138003474792510) (lf 1958091) (lf 1958091)) (node (lf 3522869) (lf 8191102050933888303130) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3285391) (lf 7231970443788607258660) (lf 1253521)) (node (lf 105015240155303) (lf 1026920777309929516) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 140752723214348) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 114358604988428) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 139646903238700) (lf 1153029268558086192) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029609626) (lf 140754333941786) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089211) (lf 1153043559927758862) (lf 2089211) (lf 2089211))) (node (node (lf 120958896783508) (lf 1080963975187660854) (lf 120960239255614) (lf 120958896783508)) (node (lf 12819325103) (lf 9371783759039157452854) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 138002669371440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195157) (lf 936838892513165334) (lf 3195157) (lf 3195157))) (node (node (lf 8486322024707295297670) (lf 1080983766396960858) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 9371972922318135263308) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 124809335324742) (lf 8389501005) (lf 8389501005)) (node (lf 3244349) (lf 855774093314916384) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 91263223513120) (lf 155655)) (node (lf 7046766631) (lf 1144034160575987717) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 9372026965513663807564) (lf 14564270277) (lf 14564270277)) (node (lf 16175177933) (lf 118761215254616) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646761) (lf 3482023) (lf 936853187104063524) (lf 1646761)) (node (lf 96218744414351) (lf 918836583665713196) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 1022407284896333838) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 936853185493450764) (lf 2023651) (lf 2023651))) (node (node (lf 10182836929063844724740) (lf 819750793317302279) (lf 972891880533196848) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 8412697177994545545262) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980353243) (lf 138000520839200) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347516) (lf 8191029990041315360788) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966546583) (lf 1144014369836744758) (lf 1044956072580546622) (lf 14966546583)) (node (lf 17114325175) (lf 8855355989767643299894) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 1130525564072607792) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 936839992024809494) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3408207) (lf 17180327968) (lf 1335435)) (node (lf 3020251171) (lf 1080990363332509798) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 8486529214475047567450) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 127558584336488) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 1153043561404153892) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 1080981565829988396) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1022407285298987028) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 8559955861018387841038) (lf 958517) (lf 958517))) (node (node (lf 1677910037) (lf 1135002771930857477) (lf 114361960480824) (lf 1677910037)) (node (lf 31339772813337) (lf 7527091336166825705524) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587355) (lf 138003608223776) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544365527102) (lf 7010501419716539875348) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2617548835) (lf 1080966174210916410) (lf 8191327255104513048646) (lf 2617548835)) (node (lf 17181425852) (lf 9371972910223507357750) (lf 17181425852) (lf 17181425852)) (node (lf 16175145189) (lf 124809468690488) (lf 16175145189) (lf 16175145189)) (node (lf 3260709) (lf 1153024868766679062) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3539291) (lf 127557308317728) (lf 122887)) (node (lf 59926672416781) (lf 1144046255204073479) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 9372026979807314968678) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419363537) (lf 936830095748923404) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1140973581) (lf 139646903238663) (lf 7231979452087373643814) (lf 1140973581)) (node (lf 12282405043) (lf 1144046255204073516) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 1022401787874983958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023639) (lf 8560027918612425900046) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707979) (lf 1026919680013271092) (lf 122060555403320) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 8855355988668131672116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 124809335046180) (lf 1876069) (lf 1876069)) (node (lf 2105585) (lf 120956211626004) (lf 2105585) (lf 2105585))) (node (node (lf 125906229436579) (lf 1080976069815566412) (lf 1044957174105440350) (lf 125906229436579)) (node (lf 6778626117) (lf 8855401027962940342330) (lf 6778626117) (lf 6778626117)) (node (lf 811051) (lf 999902478013808700) (lf 811051) (lf 811051)) (node (lf 3457327) (lf 140752253534230) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3424615) (lf 7231916400593078714404) (lf 598057)) (node (lf 34637770743823) (lf 918833285130780716) (lf 34637770743823) (lf 34637770743823)) (node (lf 1504262754990112782) (lf 1022421578413490188) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 958563) (lf 936838891842076684) (lf 958563) (lf 958563))) (node (node (lf 5570207763) (lf 125351036813319) (lf 114361020907568) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 7896044228741662457902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033349713947) (lf 140752723296278) (lf 50033349713947) (lf 50033349713947)) (node (lf 140753999134952) (lf 936853185627668494) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12684845205) (lf 918834388467810358) (lf 990910677894496316) (lf 12684845205)) (node (lf 2072765) (lf 9371981916323250487348) (lf 2072765) (lf 2072765)) (node (lf 65427989127207) (lf 1044959919260631078) (lf 65427989127207) (lf 65427989127207)) (node (lf 3326217) (lf 999920073488187412) (lf 3326217) (lf 3326217))) (node (node (lf 100617059377319) (lf 1080981567239487574) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 9372080998813587701818) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 124808530001988) (lf 2056363) (lf 2056363)) (node (lf 3227961) (lf 1153024869035114522) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 96760781733920) (lf 286731)) (node (lf 3825606697) (lf 1035953265466703877) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 8855419057754612645974) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399366860) (lf 15235514576) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1812045835) (lf 3424627) (lf 990899681167441956) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 1035930175722176556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 846754801915494414) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 837765197262700590) (lf 140751448440880) (lf 1237015)) (node (lf 65425170161703) (lf 9371927869829187059758) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087639) (lf 124807186710560) (lf 6376087639) (lf 6376087639)) (node (lf 141304224653533) (lf 1153006176934510612) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12819030159) (lf 918836587625283642) (lf 1153030369411907652) (lf 12819030159)) (node (lf 105015911309487) (lf 8412679167994082541622) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129454227529) (lf 140749300523056) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326231) (lf 936845489583030294) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3424597) (lf 140750105313312) (lf 1597603)) (node (lf 3959775243) (lf 1135033558256893959) (lf 3959775243) (lf 3959775243)) (node (lf 12249124496039062568972) (lf 8855473103149164445786) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 140754334498910) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 8560081975002093977638) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 1035947767908483116) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038389123694614) (lf 1022420479438716948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 7305586271203111387150) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797333) (lf 1144009971319816197) (lf 114362363183160) (lf 2214797333)) (node (lf 1405154423310975000) (lf 9297978767246163886132) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 23623090264) (lf 1022408385884373028) (lf 23623090264) (lf 23623090264)) (node (lf 9445881521099733975230) (lf 7010510426915794632724) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013838499) (lf 1144016568389681157) (lf 120960776274008) (lf 12013838499)) (node (lf 1597507) (lf 9298239977124063477814) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 855787289937690684) (lf 15638241449) (lf 15638241449)) (node (lf 3227943) (lf 8191237156723686408214) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3440993) (lf 127558113624096) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 1144052852273938439) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 138001326563388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419347153) (lf 936831195260567564) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3288473613) (lf 98959536521221) (lf 8191237165519779430438) (lf 3288473613)) (node (lf 12550856883) (lf 8855247898978539700270) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061472918) (lf 1022413882503069718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 1153012773601722382) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 1035926877187244039) (lf 8191210156016643063868) (lf 1269899)) (node (lf 68723570860077) (lf 8855401024664405458996) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598382910851810972958756) (lf 140754334023716) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260675) (lf 936852086518677524) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682161262724) (lf 1144026463994478597) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 918844288368394372) (lf 8486484160886587736122) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958125) (lf 140750105632828) (lf 1958125) (lf 1958125)) (node (lf 3260721) (lf 792718200034033690) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253511) (lf 3228009) (lf 846766893926121508) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 1080962874132037676) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132505178579089) (lf 124808529543180) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 7010510422517748121612) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 126450682658823) (lf 140749299974192) (lf 10403094675)) (node (lf 103915996995733) (lf 8855274920576303972398) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696388194831515674) (lf 846761398985261082) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140753864818904) (lf 8191246159524894654478) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 14832607387) (lf 981884780365135879) (lf 8560289152679581302844) (lf 14832607387)) (node (lf 69823216705591) (lf 7527109351664846848054) (lf 69823216705591) (lf 69823216705591)) (node (lf 108202919607636519910162470) (lf 846773493613166640) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3162383) (lf 82467130441750) (lf 3162383) (lf 3162383))) (node (node (lf 127005338427555) (lf 1144031962022789206) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 9298122895628379537484) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 1130525565414785092) (lf 7584194661) (lf 7584194661)) (node (lf 3359035) (lf 1153030366593335322) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1044931877552914464) (lf 1138821)) (node (lf 11879653543) (lf 1080989263955099748) (lf 11879653543) (lf 11879653543)) (node (lf 745547) (lf 9298185951520720978006) (lf 745547) (lf 745547)) (node (lf 925807) (lf 138003609157726) (lf 925807) (lf 925807))) (node (node (lf 5033385995) (lf 3449251) (lf 1153030367264423972) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 963882476215304236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973254165) (lf 114358739558414) (lf 5973254165) (lf 5973254165)) (node (lf 1728691) (lf 1044949472155336716) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238889312262) (lf 963865986829303854) (lf 999920075367235632) (lf 10256777044238889312262)) (node (lf 100617327796375) (lf 9371972905825460846638) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 124807857881120) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 855765297221861396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 104463940632718) (lf 981886982408585274) (lf 1044949475913433156) (lf 104463940632718)) (node (lf 12819292335) (lf 9371909859828724056118) (lf 12819292335) (lf 12819292335)) (node (lf 13282160193960214593576) (lf 124807320944696) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277083) (lf 1153018271696814102) (lf 3277083) (lf 3277083)))) (node (node (node (lf 172037) (lf 3408215) (lf 999906875724562464) (lf 172037)) (node (lf 12550758563) (lf 1144040757645852679) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 9372026973210245202010) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792662171752) (lf 6936615359831718608908) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918813498284261508) (lf 3539327) (lf 120957419585574) (lf 918813498284261508)) (node (lf 16174686353) (lf 1035953265466703916) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 114359142211604) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 1153006176531857422) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 819754097153851444) (lf 118761215164472) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 8043618184630142189620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 846766896543399972) (lf 827491) (lf 827491)) (node (lf 141304359002353) (lf 1153012774004375572) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351717) (lf 963882479369502796) (lf 122060556337246) (lf 1351717)) (node (lf 14161584323) (lf 8043699252721969889338) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 891816086956720188) (lf 909421) (lf 909421)) (node (lf 3375405) (lf 1153030366324899862) (lf 3375405) (lf 3375405)))) (node (node (node (lf 139271) (lf 3375461) (lf 140753058463776) (lf 139271)) (node (lf 26941189349415) (lf 837765192095219756) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 1022401787203895308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419117745) (lf 8191048000041778364428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14026940559) (lf 102263507337260) (lf 999913477626380326) (lf 14026940559)) (node (lf 12550824083) (lf 7527091332868290822190) (lf 12550824083) (lf 12550824083)) (node (lf 5973401625) (lf 1022424877619511318) (lf 5973401625) (lf 5973401625)) (node (lf 17249001705) (lf 990888684574605326) (lf 17249001705) (lf 17249001705))) (node (node (lf 12550627467) (lf 1135006070465789959) (lf 1153029269363392572) (lf 12550627467)) (node (lf 12685107381) (lf 8486484157588052852788) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644005) (lf 1022420480646676518) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 1153029266679037972) (lf 3514795) (lf 3514795))) (node (node (lf 56628540153895) (lf 981902375437156438) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878649892996) (lf 8855464078357723643962) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941675) (lf 1022425979815510078) (lf 1941675) (lf 1941675)) (node (lf 3424565) (lf 8191093043734633545754) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3391851) (lf 1044925280483213348) (lf 1253509)) (node (lf 97318524510375) (lf 918834384642424876) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422757008) (lf 1022439170599796748) (lf 131955422757008) (lf 131955422757008)) (node (lf 679987) (lf 990888684440387596) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 138547391594540) (lf 8191210149419573297200) (lf 12013723795)) (node (lf 1098981675319574692) (lf 8412634127599762243630) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610245066955) (lf 138002669191194) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007707) (lf 1153040261392826382) (lf 1007707) (lf 1007707))) (node (node (lf 14832607373) (lf 1035927978913873974) (lf 936857586895470654) (lf 14832607373)) (node (lf 1432213954964701230) (lf 8486340043499488362550) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 128108608413863) (lf 114361021259824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293455) (lf 999881586956828694) (lf 3293455) (lf 3293455))) (node (node (lf 8486285992611741450374) (lf 1035947767908483077) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 9371927886321861476428) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 124808530018374) (lf 8389501029) (lf 8389501029)) (node (lf 3506491) (lf 8191327230915257237530) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 118753161838624) (lf 1138823)) (node (lf 15637815465) (lf 1144039658604183652) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 9371981935014948159574) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 17181925584) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 3391869) (lf 8191327236412815376420) (lf 13624254603)) (node (lf 62125695688749) (lf 1135019264605519916) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531287650483863572) (lf 140752723230734) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 1024117) (lf 999920072951316492) (lf 1024117) (lf 1024117))) (node (node (lf 14429642899) (lf 1035923580733145134) (lf 855787287454646328) (lf 14429642899)) (node (lf 1107989974220161174) (lf 9298239972726016966702) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523604059) (lf 16846028832) (lf 8523604059) (lf 8523604059)) (node (lf 69826975227967) (lf 999880487445200916) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 122058542596238) (lf 1035930177802911802) (lf 1153049061109858372) (lf 122058542596238)) (node (lf 17248542909) (lf 9298140897932261146678) (lf 17248542909) (lf 17248542909)) (node (lf 16175145191) (lf 16846028856) (lf 16175145191) (lf 16175145191)) (node (lf 3277089) (lf 999881586957025302) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3391835) (lf 999907975236206624) (lf 1220741)) (node (lf 33538124898341) (lf 1135039055815114759) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323589) (lf 9298240002412830916708) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662138928) (lf 666609712812425228) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11745239183) (lf 126452897726469) (lf 7010609516003201613862) (lf 11745239183)) (node (lf 3959857203) (lf 1080990361923141676) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1130525562193559572) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 140747018076174) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 918833288956182580) (lf 17181573176) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 9371783757939645825076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 1130511269615927332) (lf 1876195) (lf 1876195)) (node (lf 17249067249) (lf 1153018271562596372) (lf 17249067249) (lf 17249067249))) (node (node (lf 88253503491431971867082756) (lf 1035940071326973957) (lf 140752388227166) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 9298077849736501100602) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 138002669469756) (lf 909411) (lf 909411)) (node (lf 3522861) (lf 140751448227862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204817) (lf 3506533) (lf 7305658340891777351716) (lf 204817)) (node (lf 26941189316623) (lf 1080959575597105196) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375923727) (lf 1022413881831981068) (lf 6375923727) (lf 6375923727)) (node (lf 9445818464107209818288) (lf 120955674558476) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 936845489248256140) (lf 117656670355500) (lf 999920074696146982) (lf 936845489248256140)) (node (lf 33538930286613) (lf 8855256906177794457646) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384921) (lf 138003474464790) (lf 14564384921) (lf 14564384921)) (node (lf 17248985305) (lf 120955808972814) (lf 17248985305) (lf 17248985305))) (node (node (lf 14698111123) (lf 1144013270459334708) (lf 972891881338503228) (lf 14698111123)) (node (lf 139100906021045) (lf 9298185932829023305780) (lf 139100906021045) (lf 139100906021045)) (node (lf 8707908163813707907236) (lf 124808529756198) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211529) (lf 999913476418420756) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 1026938371845161046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9298194943326812946490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 1044959920871243838) (lf 1958059) (lf 1958059)) (node (lf 3473719) (lf 8191147086930162090010) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384593) (lf 3375473) (lf 936852087592419364) (lf 1384593)) (node (lf 97318524477583) (lf 1035927976698888236) (lf 97318524477583) (lf 97318524477583)) (node (lf 712787) (lf 140754333827084) (lf 712787) (lf 712787)) (node (lf 2007267) (lf 120955674755084) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 139646432804871) (lf 936857585955946544) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 8043744282121173909550) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224362949183415074970) (lf 124805575901216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 1153049057485979662) (lf 2056411) (lf 2056411))) (node (node (lf 120958896783500) (lf 1135007169977434117) (lf 999913479236993086) (lf 120958896783500)) (node (lf 1564859) (lf 7896125297933001785398) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266394278) (lf 1022435874480783408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 990882088041611286) (lf 3277077) (lf 3277077))) (node (node (lf 1384489) (lf 1135026961187028997) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8855473095452583051340) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 1130525565549002822) (lf 8389500973) (lf 8389500973)) (node (lf 3162431) (lf 114360215437344) (lf 3162431) (lf 3162431)))))))
set_option maxRecDepth 524288 in
private def p35688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222962c83f10ee4b528ecc70106fe0d0a8ebc70123ae0d148ec82d505ae4b12617c7010e2e1c643418c2e8f2322643c853138f3e1d8e3b18068a3af1c042f482370472475a988c79d0fcf22543f352fd86b24bf2987c35902a24c02986c8771142209a3f5c8490fd54c2e3038658a6131854390530790f21732982c6290e554c0e366872aa5871c0434b82d505ae4b0c28047538ea6227a980c70104660df41a152ff846617aa3adc6f710a61d6c95d52fd82a24bb2972d2e510711d6e41e87210eb6199444e8704a5f722b441e52bb8dee13b427585c125751c9e37a8726a5f3213429952f78c421c9a97ac6290e6148269048824a5e71aec39248538de622ac457875b0ea6227441f92f28eaf1d5c429526b80d249ac19752f389da13ac2dd86690e094bc630a86bb0e414bbe26a84aca5db1c04167839106814b762ff92dd0e414bae38083950e654ba63808163256d133e36a812106491326267868909914b9e31186f50d760dcc39152e5912e22c2971c6f50e0a4b863f892df8dea1adc30d87228ae314e42b852dd8fe21c2a96dc3990e594b6610c82150ab94b5e2a0854503ed47b68f68720a5ab13a433985cca5a71d6c43a85cc8f871734136887711421f0a968c5cd113a22b443a48458eae2112967c5fd25954b362ff92cb8a3e1bd49648705113a1d6c41e88ab24154b2628f84170c421bd433286690e4211dc27452c7914220fa962c4232587108401852c1883e106c01852bf8e4211de23b883ea57b4a6445852bb8cde1c8295cc5430a8a00c295bc4870a4a140295ac6b90a421c82959c8a51043221c41052b18c724abe44f88a111014ab6109820d20e14aae8ef887ea5531854953c6f50e454a9630585eaa54714fc35786090ab94a860d982cf03f94a7e14f863ca53b1b54090831e8fe349f445547c98a72173443b87530f86219445782750ae2117c39447558a721fc43fa87530eaa1f0c432887904ea1f242b8529b8d2e13423e4c45d0b991d663ac87c88f8b1f1494cc89710cd4a5e115826ca52b089414f826ca3d747ac2e6529387ba15c2948c869110e20ea947c72924f209b2946c5cd10864a2e4438878a5130b1419a52878b7a172c31e825b08cd4a1623f84aaa507121c36a852502421342390c6f50e414a0641e88ad103549fe41e927d915a22723e3c8870f8d49ee37a822b06e209d439492798f8e221c459527783ea18bc0fc527581da0432939c05303ea18bc91e52718d921baa937c05307fa494c934526d865a01a4935c7e90ec721f43b1526987660f9a17fc041042a06ac0e642f585ea1a0c17f526780a6085c13e81f4a4cb226c3cd5263890e13ea930c0cd0345497e07980f10d31497600280070291496e164833ea4b30b1c18f51d38da6474a92bc3ff08e940963458697098d405e25884b90d31403e812900f0426405a812c20f0422409292ac57708064912929c5410af217aa928c1ab0396072435982f8a49f06ac0e5524b80aa492a926c34f23e5492e1dc83e4a4930ff41ff844ea48b014c9225247801e000410581bea48b07e401783e8a4870ffc23c52418ca611ea91fc055080602223d1c89b0f4548ee029923aa47b085402981ab03f148e613e9238a47707e400d8088a473014c10b81fa901f226440752378dfa1b0c91852358eb648ce44e870ca46318c41c5872ca45f1bec30486af0e2948b61c183a6a45710340445229a4521c3444e875b0fde222c19a85c70cf148a62dc85bd0cf2489e19a9225911e225c3f9522380fa1382910c8230b9a1d5c43d416188fe1354255415f82be0584018521f890e1bfc280842107cd487645687eea42b1bd416286bb067a47f43915205a40a14ba904c8ad109511de3a988ae88e311c40408476a3eb104c21651d5a3aa14028eec5370d4a17ec8fa4c2f8bae0cfa60dc12109952ffe05c819c957f0b2417e470f957e477462292090eb6212c62385190e1e30bc28381530df6306c2928bfe983713ec2438bff98362ea626a852e8e1f2afc8ee8c45188e1bd42898367242a2ffc41f8753115e1c3c1b587250e4e1aec3118ba9072e2c62387c6a924361c3c1d3521b8df61d0c38a52198a7e156a90bc789112a1dca90acabf23ba3114901c3672405484e1d281b724230a64127520d8dfe107427f51dd988e1bd4904875b113a4772904cc47107a22ac28c8c4724121bd431087270e420dac33786b90d76483460d8ba9241f04840cd520d8286054c2758c2ea41314349048c2f24171bd431084170e4219bc27452098a1a1bd42928c1b0d7218843904bff8dea141c617851309022ffa903c4070dc948168ef884a97ff141c2848c2f17fe105427452038d521bec3a18716a4030f2c01851ff8d4217fc1a88706a3f31bd48ff51f38dea47e43ad889d23e61fc43a988af23ff1c9439386650b6e1c1a8f9c3370cd647ca8fec8af23f722843f851f98dea1fbc45583370ce21c928fbc2bf066947d60de8550a3e70ce42de8706a3e30d6419f51ef8dea20f441f875b0ea6227445787050b6e1c828f6c5cd115e47ae4508876a3d30b1419d51e7859e0b540fc51e58dee478e24084e8a3c30ecc1fe86ab07a5477e45688aaa3bb17fc34f8704a3b71d5c45a51d989fe1a5c1a251d789fe4756246848f0061474e2a0862f03e616128e8c3b907d9473e3678732a39b145420983dd08c1) (ReplayFast.packedGroup 6 0x1f2441f89808f9301ec00e806b0aca0f9c35b82250c421bd401e804106e6076c3e4928f0482090c736487780f201ac00d856503ee01ec00e83e70d6e17ec4948225002e01d406186210dea01041a4883f13020dcc0ed87c90eaa06f4944895506ae26aa3e4c6b70c421bd41b981db1d82417c22e87c8907f1b24373455b8a7e156a378c621008610442f485dd0bc2156c50d8537107e161c2cf8655145a1adc47b85fb10f2188437a8929044a173443b88a1104e22bc378846090f30e24147829303a602e42b6846710cf219c44b8828907f010c2f0855b143614dc2ee84110c421bd432d82b311ee24a42fd82250b9a21e443d888710aa22cc416846107b21bc4362857c8de324a431086f500d6006c03c8a2d03ee1adc1ee872913d60dac1b883730d8e26ac4c082cf0639156e35585a70ab519f641f8e2d0b3e161c4f986ff0dfa1bc42f385db0e0219f432a8a011a7e31ac47e4d3f8bee1bfc63592cb11c1280629b8a01149a26ac51688f704521adc30d85fb0a26105c96288a1104e219445784670ada1ca405c826903a60a444944c6b807a01046354cb3910e2172635cd911a9e090c63f467d907e00f40218e2d0b3e161c4f986ff0dfa1bc42f285db0e02197c229937d056619f24dcc51325b919f634e803f00821bfc37e86f10d221c0433e8c6b13a227044c688dd1372244435b834f09020dc491482bf05f624fa635c69d0bee00fc01e8041008614dc37886910cfa0f1c2a58c6b196634fc42d889711461c341a4824905c60bf4468537d8a6e280452689ab145a272c35b861b056617e420a88f7125208a41b885cd10f2221c459851f0e514d4e30d856a8ec322543b080689c5f1a742fb853705f60be40db83491c0b15343838d6b90b6225c451483f93e620fc9a98d6b0bb6197c70286ff0dfa1a1433e93471c5e1ba29bdc27d03ed4de625b84bd033d1e1644c8784a6eb21a44214d6b8bee35aa9b4c8a1111a19e26b5c05300a21bfc37e86910d0a0c849b48ce91ad60c2c6d64d6b80a635aa9b4c9712596262a9a9ce2d1c0a1a1433e93530dd14d9e9b487888efb226c3be535794e60d3454a53538dfe4d5c32a85b326a6176c02785e700a60a4402886850d220c846d68d9119d232846b5830b04be24229b2c0e302254d4e37f86fd011238be26f852b1bc738bc63cc5110dfe1bf4609c5190a2a304a41fce2d0b3e16cc2c389f31c0a176c9a9865f1bc60e24342867d0dd2176c2f386910de21bf437f937326ca20fc9ba80d70112049426f813f26ce035c37f86fd018611cc295808b013210946c38d27197e31e40688037015a49960d1876ba4ca1daa41fcb23161a2c6c289861b0d6e20fa9bac6851bc6176c2f386910de21bf437f937326ca4dd46b58ca104be36429bbc3f124d94dd61c281faa6cb14dc028804f00a628145288a3105220c8430d86b7125a260c0ed851326ca15b26f1cde326e70dac1d5537186e62bc29aacb7b26aa2eca9b7c6b70d7e2eca9b6c2bf058a2cba9b5c6a5111f225c44786788edf22643b75369912a1e729b3c6ff0dfa4d6e9ad8c390a3630929a9c6850cfa4d4c3745365a57a1ca29afc8690fe94d4e71685b326a6381437e8a5126be1bfc15b808909be14aa9b1c36d17654d8635e84ab252215aa9afc6fd0dfe30e42888e2ea6bb226c3b5535b8a3e148460853538dfe4d4c502851926b54d4e716859f0e02144c34286910de24d4c9adce051c5e1bfc37e852b09be4d1a9acc36f26ab0dc457053538a26014402989ad14620c8430d86b713060dbc41f534d869e0d3446849f38d0a19f49a589f29c0b1a142ed867d0b62196420586e493e738144f986850cfa1b9c2d88dd326a64d341a5834d15754d4e380935307594d36348867d269a0be401f9359143a4d529acc34f007e23a49aad34707594d365af834f14d938b6342867d0dcd27ce696867d0d0a1b9c374934d1b5a4d5470289f31c3d33163b5889b0f0d27ce09a85b10b661bfc32a8d9101a238b428584e1084a11bc222817502de128c4f98c7f198a33f42898035011e039471780ad09761dac674889b00921e1c0894e05a6aa19f434286e70b3e16c4374934d00de137c09e8ce90dfe1bf429583eb1c5e381428f84a918154d56342867d0dd24d3437f86fd185a4d6426f8c190a1e4d529acc6fd269a19f434286e70b6616c49a786ff1446287c2ed93470cbe4d5e237850b1c594d562958e2e93e727d44f98088a6a7266c4cc9346a6a3013c14b47a5912a1e929a7ca1f144602229a6c6850cfa4d2e2d386e6a3c7035c044483f882e1ca445788a1107e478a9a4c2b307554d1e15b82b501110ce6114834f06714d163158292a687479434f85bb0e094d0619c933909e14cfe24383bb07c94cf60b79032a6770b5c16a92c0a6731fe44018846a66f1bf4365862d0e594cd637c836f25e520e644b8838a66713548e2530d8c2e17349868460a3db185428e86b923d94cc606e8088a65f200c3fc4869910e21a2945c5cd25161fd2944c6f906de4a22996c8ab0fde1c8e37a87230ce20cd2995d21d11394ca631c8299051d4c9e242850f09d14c96122863ca6472284426532186b2056c9804825915a2092949c53925254c7e1ac9300a63b1adc30d8720a637178434984fea6330f742b552bb90a64aea98bc6050e8a1c5298ac701059e0dec1a352d58812)) (q (ReplayFast.packedGroup 6 0x215a6a7c5ff0de61a7482d82291a9e256c4a692e18c361fba6a7c229037a0afc6a79394a0b7010482d893aa4fb19f403c806b053a0acc43b859f23ce48dc37888d111da235c47e86a123e2234c1b792e10086156c9ce88e4a3e30e0c1d551e7856618ac119837d051e479c8f8429d807e0104446829ca4230dc41b68986a18f234c464836d11ad1c3629c861f0d7e4e82383c8ed11a6232446b85390c3e1afc0ed822b27010a7633e86f10e1a010c2ad90b3053a4e5c3838903128e24ec4ad85f70d3a3cbe11587ba9d831b2476047078cfa0a749cb86f10e1a42cc021855b0d423cbc2ff8707123a266450f82250f770dc493e47078cfa1bc438690b3053a3cbc0de87bb121608a438347bb8de242cc11281bd0e0f17fc35086f30e0e229444387bb24220eaa82dc1bd21153cbe79788c8913f4c8c44f4f2fa72e1c3479788d706e223f214ec6f10cfa1c3485986f30086156c035801b00f20dac14e830103ea27cc82d8903128e24ec4a685f704560b149c38334a0b701ac03c801b0cfa1bc438690b3053a0c040fa89f306d61bcc021855b20b617fc863891d1332284411291f7270f076c35f87558c3e1d52863c6f10cfa1c34859829d20b60af41b586f3270e431c48553878cfa1bc438690b3053a416c00d85ff0d4201ac03c830103ea0dac3799387246a47da9c3c1bd13e601049c3899ea743076c2b650b3a69a24ec1a888d6853b0dac38680430ab642cc2ff829d1206251c49b893b044a1a741c3895b24fb188c3f7c6f324f90a762ff836b0de6010c2ad80330d420e144b089731176241411582bf23ee14dc0de87ef115a215c3db87d50a9a154412782e705d208441fc829d273304c493650c784520cd485fc7ef115a48ca859c8d120b70dac797c70d0d421bcc021855b1192235c47291f70bee48d2737c681096a1ba2386cabf00d601e400d807b003a4e640fa89f3008200f4021855b06fe4e5c9d4870d1e5e0d44481895b129a0dcc0ed905b049239ba797c03f0082232447e88d111da0dcc0ed905b05c63cba386c06b00f2006c0fa803d0082010c85f93a10d761c344818947129a188c11283730a6e076c863905b1cde1524121856d0f8b1f14136470d80d601e400d81f5007e0104386891d14220dcc0ed905b1e5e0b84859470d8bfe06f415e86a100d601e400d81f500824e9c38682e7060a418a386c6f30fba200c454870ca7430104498895b143e28d40de93a0a17f232447e88ed06e6076c1ac90bea75325cc49b890511a617dc0de822506a24ea4127890500d601e400d81f500824e9c12e9062a7531bcc3df8803115247fa9d3c04121154e9629b88570a9a4e8e2c386e6a4671a742fb86f324654e860ed835920b14e7e34e939d8bee4e6e379870693e715044f953998d920b3c1bd8f35063e4b5c0fb859f0c4e1bb42be84bd07c94e5e36187c8a72b14dc42b87b70a9a093c2c382990cb54e4e3ec9391910e1eea9c7d0851ea60b84892538d882e479255fc35d007e01043568abe8e131bcc38451f7845647da4f9c59f0d8a27ca9c5d32d03a60a641365389837a4212996c59f0c4e196a93ec70724fa4cb2415c88710554df628e8720a46b48d43f7535f85b21a62791c6ad26f9218637c822b06da0cd2378c6f10b0e010c2ad8a1b0a6e218447b85fb056648dc5268d3112aa1a940de854d10ae22b43f783ab07060df44c089ab04520d2c9444d31807e01044464c6b90ba221c3ec48618de2167c01f806b0036010403c892903ee4d7c4308955111b0d8c17a48618de2167c516861f0b0e010c2ad8a1b0a6e00fc02086a510c2260435f81db057a34c482e8f230ada2194450888d092a19e2430c0430ab6286c35286f10b0e14dc9c483ad075623dc1a4836b070e0dec2fd8225149a26ac2a686f5057e31ac43053898d4a14dc14c88f70bf608942a6885b112e1ee4127834906960e9c1bd89aaa70f076c8315385849e4e0e42d88970f714d7e378859f145a24a430f85870086156c50d8537007e01049c189550d5a4df417a82fb13020d241ab82bb0d7e076c47b89ab0ada089437c836d26bd4e0e021855b143606f447b53818ada4d7e9af8334a6ff1f1c3fa5225a44a19e29bec03f00820b1c17d47c1915a1f02962c1bd1a711bc637880411a9a1bc4021855b143637cc2a48e30a44f08046b3505f84f60a041a34f3586f60c72798c3c721252806082926c8f9318a439646f18de21f2450089810d0619ec760c385063938b61c283aa9a9f22b43f783348de31bc4035801b00f221dc0fb46f1940226043e4867b13e607cc31386590afa1a0c00b806b0036007403d867d07ca353c52685190de21bb42f584bd04760dec18f4d4fa60a12dc3764a0186021f2435689550d3619ec021855b143601ac00d80790cfa21dc0fa89f3140228b269fc1bd20b128065008a4d0c520e343964a0190ee24a40ed806b00f2006c18081f5057a1bd435d862306e6280418887e1100622dc28c8720940300fc0208043140241741708f30940314dc01f80411402416c791837f05be12544d586790456489a635d32f066928062a482e11e6927ce313857e8f931f2452686c30dcd20f641e88ad109614ba43cd28108511f2628c87c910ef18ac159865a8f93010c2ad8a1b11ee1f2451686c50dcd1f262fd801700d601d40618929003601e42b281f710ee) (q (ReplayFast.packedGroup 6 0x4f1e1ae8344a78b0a4c14a823103f14f0e119833ea78306f493d53bf8b9e48629dec0d10fa31d7c3e882aaa5bb17e496e53bba64e47929dcc8af258e47929dbd27f27354ed62ff939aa3ab4b1c3a991d4a7670f1c26a847f0d461262928c22924a11cae361872aa7630ac41578088a75f105443d4731871618c439853ad8a9612649d5c83310bd4ea62fe8704a74f183438a53a58a12183438c537b8eae14ba9b2c60d0a121c4a9b0c41509d14d4e35486e6a687087c2da5341882e13a2993c499105e210298cc5fd25c54c3624384f8a60f0d9c38a52f3843e1aac2da52dd878e152a414c22b067912ae414883909554b6e1128870a52b2114274528f826a49b2943c7490ea1479620a91e4a4f71a949d24707a18e1c1a717c6f31c5d494637c9340a3db1bd48f6522988264c3290fc625250d485637a928ea4171bcc96e51f78de648a28f4c53926c126e637989b8a3ab1bcc9a151cd8dfe475282fc04124a1408e35e93189e6b188c93d4e6f80aa487a456c51f241522861b79214913718748e648998a72408a44bc6891cdd225637e92da91271c0482f48918df247da445c04926c9221e29c9352910b014c9bd487d859e3cd2378c6c70de10ce637c833890f71bdc99348738c324a52437c6f525e515be29c856e8a9714dc2a54107806e041a2b5c5390ad5070601c81c0838700e40e141bf807206fa1e4c03b079102be01a80ae815700d405540ad806a02b2058c0350161045602481148227012408941178092045a088c049022102f602380bc83bf012c0ef41e1809607820eec04b03b9078e02581e290b31be48f443df809a0f7a392c6f50e4915b629c856c903b228440e4855914221623b2c8ad0ec906a645681a88e9f21f43a747b190fa1ec23d3c87d0f4d1f3e43e87ce8eeb21f43ba481590fa20523a6c8950e99204e44a886e9013225440447af912a1eba3c4c8950f11200e44a88128fc3200c3f047dd90061f723dfc8030f7d20ce42a8832904721544114871910e4c1a42dc88711091f5e44b87d6905f225c417480d912e216a400c8011019212640088729033200440c4807909221c23e8c8490fa11ece42487b28f5321243d4474b91361d2a3ffc89b100d1e4e44d87928e9322643a447ab91321ffa3d0c8990f5519e644986788ecf224433c4765911619e22e6c87b0b9906a63d081a880d31d9c034475f8eca01a23aec75f00d11d463ae8068802b1d4400a474f8e9e00523a6c74d00291d2e3a580148ff31fe440193a1916e1ca297bc6f525ed0cd637c8334867b1be419e43378df20cda19dc6f906751c1637987048e171bcc38547298dea1ca2276c6f709d913c637b84f089d31bdc27444eb8dee13aa277c6f709dd153629b854c8a9f14dc2a745518a6e1542702c0551c094e5e37e93968f931bf43e4467d8df619f299fc055267d4bd637e92f4a62f1bec98b53058dfa4c12981c6fd26054a8602992a0a4e70854939527780a649da96cc53f25b149d601f9274a4d30154934539d8c424ad295bc6ff256d498e37f9262a4b71c0492d524f842a493a92ac21924a948c637e923083eb014c0fa41f780a607da0fcc05303f107f602981fc87d301541f443ed80aa0fb21f3c05507cd0f9602a83e487d701541f551d180aa4742397c6fd0e5d1cb637e872c8e631bf4398472b8dfa1caa399c6fd0e65473e37e91ce83f7014c0fd41cb8082072a27ec6ff09f913ee37f84fa868f1c041a345018dfe140227cc6ff09f113fe37f84fe8e2f1bec38b41b58a8a06d21dec5430779030e02780c28b0b15042c2412380a2048a05bc03d016d043601f810c8abb14fc2ae45618a7e15822c1c5410b0516062a085808aff15042bf457d8a8215f20e4c0410391074602081d0839b01040e641cf8082073a1e8c04307a10f3e02183ce87ab010c1ea43d380860f4a1ebc04307ad0cfe380833e86831c041a043438e020d0a1a2c701068947fe37991fe8abf14fc2af45638a7e158a38dc6fb0e351c6637d87188e2b1bec38a47138df61c4a61dc6f31875156e301855aa6371bfc98d52d780a64b5a91bc73d246d478602191e0a72b09141208e6a8e931d2400a538786b22de29c0c36307594c8e05285eaa5c30fa42a183bb0d3149f634c80ff246948ee2f18239046e1a64245c489091600c291ac5e30bc2029c95c51e7863a064c19051db804a1242859c18102fa026c05b50238c3615b278fc6f50c42119c394882da3b620b2702c3b907cd353e2fd81bd049d30ee37b86f51871267e02a84c8915714dc29c8c3a911b104c23348758d6e1ae460e46ef8d8e132c34086e88ddb1bb433d86ee90c704f437446f189be133222dd0031e3e0b84811429d80a2014c192406b8cfa01e4020806b007e1bc414e88770b3e479c22d834905ea42ca22dc03f0082223422d485d8de648d222dc67d00f201ac14e88770b3e479c91b86f10086156c93e85ff2646116c4cc894712e6284450f82290d420dbc970445b80ea01e403b88770b3e01ec91d806b056618ac8f38587246e0e24147822308b6218c42e893706de353a42ec69d0a6e17fc379885c90c71a7429b85ff0de6256c42ec1bd1c09116e34e85370bfe18ac379893b133e26c44b081bd0d6e186c15e854d272a2174456888710c621d445587d926a615b42e682e708b60c143945323853a0acc8f8505ba3be) (ReplayFast.packedGroup 6 0x327cab2813d097a1004ab48123005a53b42bd83e8aad3014418c83170dce15dc9705565aaca3afaab3c3890755559677b804b1d9e01347788ca1193e14b477a8efd07fe52e4261924b07d600b401783bb0aee15e42bd8699062e048c041807d03ea490c23986070cb609dcaac5275827649d2ab1c1ab0391558610b821f0b05557e16a8237067d4f562c293d50af955762b1821d2431551e3619546a8bb1b14a2e8698aab7036406e8452a3af056c28291d6aab3194432485ea8343014402781a0aaaf058c96181632aaa0d1a961c697258555562f4823704724732a93c3c72a4d4fe6240851f27f1554e35d92a6aaa3107427c554f8c4e167c32c545b86be516aaa6d3ed0e41198e24295488cc3198c2e78660a04714e4811554b8d524c5aaa4c70524fe4d02aa3c3812a8b1cf4396483d907a4d02aa1c2bd0d821d92aa0c5230e6554fe452885b0c6d4b0e2808423258554f624384c6a6fb1ae49be553b8ea64e6aa9cc41308c154de2c38636aa6b4ba40b185e9068d54ce0b18340aa630d6ca33552fa65e22dc95347cb819e0aa4055935d0f9554b695385c3066954ae368857caa5332cc42155278a96549621495239046217a903c3d70812481aa90c21d03a1547e2cd86eaaa3b0f749ce85211166546e4158460aa334d0442288a70e15545e1638698aa2b18542f98636aa2708a419a5511835607d2a87c68b05ed47ce0a1850d23e5543642a8880aa17103423c5509a3be4a9aa83c2cd02120be2a82c60b089e115c90c80db0b5e16b404455038d121baa92cc6c924b15406350834d273553fe9558720a9fb15a48e554fb82b653e62439410a9ef4aac31b47e18d3e1c12189c70d03b621ac3f08312a9eb16cc03580888db71b8436d8698a9e703240d154f185c206faa77c12329db03e407b86988ef320643bc5435846207bc317828e88b3173c2ee845288a350d42da444d88b21754228443b889a10ec2f554eb85aa08dc1a254e9820e0ca4a73c7eb0f0153962b481dea9c71e1408845538aa610fc1e845738ae60f9aa70c64b0c8617aaa6fc8190f1d3ed602680491f6924363168732920f24cc486836f120d5376882845f1db5536e06e847aa9b3111423d54d781b611e2009c11100260772a6ac08700fe11e2a69c58907914ac62f892b0a9a30fd43b054cf858e527a94dc6d502424a6c26754cd8da618bc0f9857ea9971ac438d54c9886e111c2f54323841600e4024812b0ec50c6e191868b0635531e02f8061298b1fac195476790d21d9aa4dc0d32935530e2ac83d281f703ec34c54c18c1652fe355855ca97b0b6c08654bb89461382a5cc4c307c952de00680aca96b1ea43c054b38616069c0f054b1a6ba1dc2a57c07d08e551f6083947d022552b612a80c2a9570ecc1e7479581d2052c08987890f2952a60a587910ed11c8e8ef921d0e45529e34a86870641529695394a3a3fa0cd2a50c21b03994ac69588704a93f1b2418e54218a265082a4ec69f0e114b5602192d4a937026405b54998a262bfaa4bc5b7254d52569128890a92735ac2a554918ce20cd2a47c0e90221523606580c92021522e3af88070b2d522624584ca910f1adc96f92bd110d521e34b84caa90b08ac1385483834e06fa160c69d25c506e616081b905d1520623f849ca8ff041ca3ec77d0f0d51ee5ac81bd156151e63118728a84b0af4a125477841a1d8aa39c38106b251caa3ac69f276951ce1a083430d16177c39654718bf2512aa37c415085d51b6364942aa8d707cc19254698cde170427453f789a64fda90ac6232429519e167837b067d51960de86a50a99518e1bd8359074d51863388728a8bf0d34448545d8dba15f2a2dc6b10e29225636786311129516635486e8a8af1ac41b28714a8ab0b440fb5453858e0bda058c0cd016151460de82e6a85317f4a14544f8bee17fc55c544d890213aaa25c3c70aa10d761ae9422a8931c143f88724a88f1b4434c54458c16510e3599218a7e71aac9f954418b8a13a2a1fc73d287b1b0c397543b813200c2a1cc631071550de2ff8704a86b1b142c253e18d564f8258cc623163150ce362942aa83b0df4a0e54318d8e50aaa17c2bd0d425092a16c6c328571ab437454298bfe2a72a13d2bd0e19509629c86bf111d508e1648340a843214c39252db8c4a4b6aa0fc5870afd50761199404a6274c4c0d1541b86c60e9a977c47f25dd506635682f8866f0b1419b541787460a3a1c5c38b0e6550563be875ca82708a415f833aa823107428284fea81f22bc3a98704a81b17dc34e8704a817142438d540989024fe2a03c3d9098d4fce36293f2a80b0d5c92d54038d320edc1e7540186fa4f0a9ffc6a7111d4fe634f91efa3aa47bc27488af27f14b9697284aca7fb2134425875323be1c142db8720a7f7477c27493f98b821c829fbc5870dc94fd62c383d90af94fce2cd93dea7e3211427553ef86ce1c629efc57d0b06173c31792d927be07d29f6c7f127354fae1ac9084a7d318bc2be53e78d8a166c9a953e5835e07229f1c15b06b2475a9f0c6c50b361b9a9efc1ab0ab94f761d983e4a7b74ea49ecd37b114d4f5e2fc84d50d4611fc1e384990852208441853d5843207d29e9c8a70e094f4696384e8a79f1a7c9d447138c121abc38943cd8c160f3490c53cda6d222ba9ddc3c727754f2e3549353081e1ba29e4c6a926c9)))) (q (q (ReplayFast.packedGroup 6 0x7dab48c15106855a3e0a88340ad1b1bdc2409368a403054498a41c7838e4802b45c5632aba07229dfd3bf0af94f461198393068d1f7e9be84850a3a4f444574311862209b43e387dead13422c1248e8aaa1f19eca8756878b0e18e299fd4cd23a6100c99f924b09fd15362fb869d0a9913eeb43815f09f613f4247842300615a1e246842109f11f160ed87c52cf15a161128d4ea65318bca6681f30b0e4ca29c5d38b13e55a0e8e995fd29995a062e7867b0e5959fe0a9850090ab17bc2c488552cf159f61a88225053e47fc6a787bf8f7e22a29f6d3ed254d59eea80932b28bd59e62c4870caa270afc1a59512a9eb16c4a7a55058d565412a07c5f1281d59c62f89670a8bb1504a2e55198a225462a74c13129d148ee380923aa5c3015497052298be648a2a97c6bb2a5d55be289956ea9e704d4a79551d8c425472189c6bf062552ae20294aaa7771a8c9dd505f842a417ab20c2c52c81554e30a9552ab9704c4ae555cf825a573aadfc0d52b7d539610394e4a9e3082ca7854598e8651629f3c74327cd06a629e81a8acc304f4b305655843a59522a9c40d0aa5055e1b48156abbf1024aef56078432581aa41c201290515ce2018572a047187481154b987fe52e2b3bc21b039550a62f89428a89f17c4a27542d8e7a50b244cc6b71131222e093888a910b085c442487d8d9221f2a88c2152a21570606a95c0993f011c64f558b81a6562ab3ac4072b192436365890cace70ffc702467d8ba619f2939c1ab24e549a61fe9268a49f0104927552f86de54bc944564184520dbc19a540fa81e554a166c2cd2c8159c69f69552acdf4cbc4548708acdb1b0c982566b883a141427e5339a6720ceab34c367262d599e2db85bd294959962d387470d5620fab31c21b0391598625f8122acbf0f3cb0e83d2acbb0ffc1f5565b810e02040e58027016d59663688582a8870724a2181caa647035406195c12645595e11a828b264559562ac81ccaca71dac9305651a6ba587ab27c389051959362228472ac971094239564980460f4a3e7c7cf0f3d591e36384d0a457087c9155645884a57e2b21c0dd043e195415c5641859600c2b1fc02f039558f61d995baac77035c23956398bfa105421454cb8d9a1f22982c73b2609055e28494ca82ab055c0aa92b8ac6f104c21452afa55e18f2b1ac6810d121ba244bc4c90d8e225c263563387fe0f9a14ac00d02210a3614a85df051958c62cd94ccaae31824ab8562f916e1c9ab16c7470b3e1bb29e1c2cf278558ae243852309f158a6341831eac4f17c4a805625845622828f4c3dd0b1247a2986c5252619588e293872eac431cfc3e440fda6ba57ca07dc0fd01f5587e04680c701595876305855cac37069c0ee5619812604a42888794ac2f1004044524182524902b0ac4252be5584e40c8068ac2318d4238560b805a582ab07c6df0db253b2b06c2e1065d582e25e83e487870234031935d078602b2b04d4df07bd581e2bb81f8ac0b15dcb01c40307cd580620483d2abff0ffc1f255fd88060f92a71d4e3034557eeaf58106abf30ecc1fe83ceabef110423955f5880e1382af9c08f015957c6095821302220cb4af7c7eb0f1957b62d386030cb54c460d19311065957ae3be95e98f36068a9cbc73b272d579e10e923eabcb1b3c39754d1809a5342af1c1af05b1007e00b801f011149060249312813f1034920409d813a027c2f555e1881604f425d84e0abbf15641e854c38812530aaeec2690179576e10a9562abb31e740d155d780fe021c05b8029079d5756205847aaba70edc1ea55d184f60a142f555cf894e044aae6c0db086e027c05b55cb81ca0b8408355a580fa021423c860708e5094e10295a4849b09342de8252ab93100c2bb8e048aaf155c17f55c787d60fb404080290185488e0409222ab8b08040d381c2ab8711e4239860708ad5706051827b01854f761fe93dca457037491555bf84fe07dc01380c2ab7b00ec1fb8762ab77101421e83ceab73024c05e48558a9a215443255b781424ae2adac05100a6529a41ec481107956ce0a792b8995f32bc69a8d9505c632aa64cc0c91931486e33f921aab63195c23855af85be04c408355ad824e038c08855a5860a0ca2ad1c85b10853866ad18e18a44f56949138d4aab570334ad4c08f0155528629f8545294132bead48caf05ba329aad4c2df05c234e2ad3cd5705be32a2ad2c20d040e34baad1c3f91bcd56860668c6eab1702640614e158802562a704cd1d1c1214b470a559fab121e6aa71d4e30f31567690e87d4ab37152468955998252044aacbc04d00923362acac6870d2615042a183e70999564e29f8545043a07329d6c5f9078e4eb2ac8c3c71bcd563e287848509d5563629f854307a5562e2a08543096e0fa2ac4d35d0155561e2c495859a9633041708da8ab0734d42a48d98a9b3036ca6c558181b611caabfc5b10cb155f66848cff05c2328aabdc21703ed55e629f85412aef021404185b48e6f1cdc9825575881a1954ab9c0dd08f155c6357871aaadf145c5e14c9f8092327c75a556d8b9e175c149556b83660b62ab4c13d097a048aab2c35725d9327e64f86ad00963b3c7718c9f009a3bc493a8ea92ad23bdc8f086ab0dc23bb417f95651dfd55a693a8ea9092e3bb464f804d23c23bc2ab2cec905c215244a44c9f80963b3c0268ef11942) (ReplayFast.packedGroup 6 0x5d02bedc36315a15f661c4828eafaf146429757d58c0a1d1443b57cf84525f3abe9c6210a3e1ca2be8c6210a421ca2bdcc38903354fb6162836f2cce4e6cbdc93ecaf9f1854a9757cd8baa177432d57cb8da25f26317857e9d1709147455267875a499c1d357c781de5a822c0c6270b0119e629b83c70cf158963119624af8b053c060819caf87053408f819aaf8302cc0a7817e8797182c96083cb00615efe0a9817caf7b04ec09143cb8796113a9f6d66727d95eee24085beaf7322742e1921d25115e061159508a88f1504a23552b8c5e54aaa84c85d0669525e31397808b7f525c2dc85bf2a121c12b38c6152ce15ede3eb82e6af6b0b1492d57b3ad3e1612975c3430bbe4baabd8c5f10e0951ce0a89472a8171834a0557af80fa0ae2bd6c2431d415eae028804f032d5ea639c945aa88f121ca2357a7845254babd2c229069654babd1c8b10e511c661b38718a7eb104c31b93f508c15e861b3922eaf3f0d8c17c54419146227444792fb28815e769d487f127395e6e3158877051a08649e257818c065e02a07c615281d4bd629392f4af331414bae579784565dfaa2dc6cd2e6d4cd699a974b116216fc447525b84520d3cbb4932b06690d7e1af925b0bae516ab48c3612d215e5637c82292d714c3620e850326195ae620996b8aa6b08640fd52c382c614949619534a92f1bcc9b4888f115e228ca4b579388ee4df2bc8c5fb0b995d2e37b872111625d2c457578f8bde0a7ca32978da706353abc5c2bf05d15e2614c83aa98d706f4a328c6b05d1567615f8229037a0cecace82e8a94b0dc4311822b29495e1e1c2929caf0b223c42084e88e3318143a28718af07487442b562baa821774b1557818b32196abbfc62508264b4abbec62b0dfe181cb6d4339869e0ce4a3a56f1882e5bc2bbdc2b305194d9e9b38116aef3084c98957778a0a5542bbac1ed06395dce34b82d308421402a4bd4970e0905660ac84230a01483e2928153241d5b3e29c96ce8ae3186c2b8568f86b25a3a3ddc34f045217fc3dd574586e25d12bb8c15b2edf0d64976576d857e08ac19d576ba4ea05e2bb4c34f28e959be1a6966eaecf17bc43855bf842e56fabb2d44f0e095d8e33f853f249e0bdabb0c6cf070e5882bafc6d5090e048429284ca85a70b44169575baeb65502baec15324c50ed61da95d30a015d6e0a985dd2ea55d663668698a4c714949314339a6560ce2babc2ed0d315d5627c816f0a015d4e24385230a010bf6020803f05f955063669540aea3188c9f652bfa57e4792ba7c84523c95d3628f938cae97223cba4d2c72881171e37c91fb0b8d5d1e28e9408ae8b188c95357438c465426a84889cae8311dc9a0573f817209d2b9ec19f03360284061566facde224297fc62b25fd5cee8b49157092e3d4aab2c1512ac902be04680c7015d122626584c909120f9ab9cc539082e5b3ab9bc5290e5d5cd6367839b0f915ad6293839502c65ad22e3c5c726d14bae366852925d55cce293966b82a659aab6dc41d0a0a504498d848d091e5b6c2f557318e9e1e5a1ebc40507ad5b9607181272dc95cb6b968a78ae5f5a7c9ea572d87162952b95c2c702160be22bec62d0af95ca620383d6ae4f104c3129221a44258da1c5c6cd0c620e2ab92c85b10a10e2e294838aae47010c0208562ae4314449c653bb89024eeab8fc06d00615c7629c861d082e21c2b8dc19d24ea5c66a4d8178ae2f1c243ee88a8ae2b134c24c571382a20d72b88c5e10d3147de162869f23ed5c3e36386ad059248ec9e3570d859a1a62b85c69f0de619d623f96c48b8f171c33a8334a3ef11fc8fb57098d921ab437557078a920f22b82c03d007e05eab81c6ab2d15540e3409502a78f0b249e357018d0213fab7fc3c72c6d5bf60b18342adf7058c98a56f9957a162456156f78d8a15f2a37c3c728dd5bd6341868b0dd55bce2098870ade3189443851f78d8247dab77c05300aa16123d8c1dd0f621e2ab76c08703ed473e24091ceadd7076c43956e983560c82b73c1ab03ed5b96a3f8110adc7039408356e1806e00ec24f56df8c16157ab6ec5870dd55b1629c96c4a6bf00b4017935e8fb720cc3ed56db846a08c401853aba7561542a86c6a30be6543496e546f893e51bc08080a902f15b661e384150be6208421454538d5a514aa35c39728d55b5e05f80deadab548ca374679893220cc33c56d38a72187443856d1890e1a62b67c61d25a55b3601783cb2d150b4e1698030ad97074c2c156c987a61132b63c1f30639055e3068156a6734ce4b5856c58d7a223ab61c7c710b609b431c81d3283d5b0631686cb0afd5afe20383cea39f105c27743998c620e648e756bd8be617bc5fd56bb81b202dab5cc60110e15ade30b863caaab08cc1a146b3aaaa4b0c1a241c78d66071a855c1db21555ad61a385df0bd21ccc3448500ad5b1a8c1e396ad2d631204b5856b38d8e132ab58c41509dd5436a868638ad5f1d9442b56adaa521542b55c5cf0bba113a1dac3b507a95aa62cd86c50afd4f0e0c080d92165071e3059219038e15721c7c38f27855a9e1da83cead4b1aac2cd93f32d4715742b083fd0766182c1e756a1827e0432b4fc05507c600c2b4ec5dd0a015a6e1ee91a6ad331624624546b8da651aab4bc62f03de06d4a90857ead2b1204277569380a2013c0cf459d8b3a086c2ae52d9a5b2)) (q (ReplayFast.packedGroup 6 0x67ac4bc6ad008200fc17d589582a24f1ac49c2c72f0d4c2e995833aa44314dc910400984120aa43e687a50ec200240df46298c524c2ab4ed69d0e65624631393d4b0f714dcc3d57978df25e5ac47c1ad04756226c44844eb11b17dcc2e588b886a1962c44c17708a55bfe2fc96ff25b96206c4092dc86af0d5cc43c37f074d621632c865b01ba11cac41c5e9089d4a0ebaf9283080239bac40cd6b279d61fe12880cf049d5cce105854ca98b53143c653fba5f64fea23bd72108ee5ccac3cc37130f161f665992dcb0f717ec96d587984564852c3bcb03299a2e52c3ac38907495bfea9196fea9031354a40587382da113ac38c22910b14fb61a793ecb0df0dc439354918e4e1c942e19490b0db08acb785639a81a229441083c72c7161ae9db938ca4430f1c2fc9220b0d31aec394586788fe619aa3fc0e3024e51fac33c4d50931518637a8621082621c43fa88b328c20cd2b6ac3c72daa51c2c32c7a70fd1489637a82c5244a4a22c31c589256161862f783c7302360449e753358d764cd2ba3c6b92e8d617e30a8726b0bb1204aa4585b8fc2227c5d45859a5ba35ac9cd585781ca57ee09795fab0ab2274c29d2fb2e4151be240946eb0a30ae41d5584f871a588ac26c6bb27d954ce1ab9532b09717c43f05849913e1c22c23d6b124fe4f3ac22c6830cf65b1ac21c64d0bd56106026804b0ae154ce1bf9532b07f0ca4bd4c7e72bb11c063038700aeb7102cab957338c42147c39047df882e1f7ab15c229114158861b183a4abcb2f4c5ec93bb177d4f4e35593d2a9ef169c330540788264f5a9e9c6c326954ebe8f2952928e14c3620083e8979f1b1c3754bc58c2a53dc984499d90a64aeca108727108a19942db93d28fbf18843ef473f8a0e4fba39bc73f0e6e2f144ce8bcf17c34ebc97d884b257d267639b8bc5133a149c5f09305a73a22d4967c757257f14545d4499d8e7e1cdc5e28515084a267426a852f1096477c9ce8be10e6a59b423891be9777488ca204a8f8a2e1ae4984473f933a2eec39f8be10e724f2239fc73f17761cdc5e284d510962a3c5e78bdf8a1e14ba547c737178a5ccc5f085170a5d26765ef899d113a2a3a5eec21316ef04d4989499d933a1cfc5f0499d933a2f7a576c5f10a5e227c382499d8d861bcc39b8bc5071a48dc39e943f2c421cb457696230a1a2f743088bcf0be2121420b98332a92210c42286671056216c90f85cc905b0e349cb439b8736579239fd1df0e6e4e745e24737933a2f7c39f86c70e6e2f8428c882d09a64afc5e7930d1776104cbeb8851109620ac8ef84610e420f6435d928316ed4afe41684d3133a2f7c363873717c25c8497d884b2fad20b64ce8bdf0d8e1cdc5f085190e7e20b42438bcf2e42211445a87210d7651645bb482d933a2f7c363873717c2146439f882d257e2f3a416c99d17be1cdc5f085190e7e1494986975f098e2eec5bb83d908261aec230882d0e414afe20b97211086211441588b50e421aec5bb8121099a0f6423047378a521cda4ced2bf177626745f08a8f113a4bec8ef88ad2f322f3a547c69f286e2a3a95fd2bf17c2267629486cd260a267295fd2cf179e14942438519082617f439f86c70fc21a7c45293db1056134ca0384608e6f1cdc4ce52a3857a1a9c9b4517f8a264afa4d0c1b725452676294838d07162bb45ee873f13422674b158bbb08e217cc20997a917be5d6c5e7851122fe206c425887f2c7247d4299852f2ff618dc1fc80cf026e0844989517f904a1bdc288917f1c26119c13392d2ac5758ac2fa8a8eac5714a4366872f0e722f7c3f0889d25f65c845e785052c5560f6240849ca60719a4382473f8e7e2f7430a861917c20e2c576473f8c2260f4576862317c214a439f9302b07b0e2c3108be084ef085c0d8827703e960ee361873280271e243d78012b073023405e5837a22a3cfc24b90fcb06b1d3c3cb8148a677181c9e8869526761c02bdbd1ff06a206f4bdb88a2b067121428d9340a5ff4bfc44e58318a9a35aca06582f90a214bac16c41510e15d8e95195db0afd5ce634a9762a5ff1bdcb9c47018e024bfaa25c6a328955c1e1fc9706ad9b182cb6652f58e7e4bd2be8c6b92fa1511e37f9446a8e31a8ca3845718d6e15c2b47c37f2d1d4b7635192dcad7b17c4b5e54658bf65192a2cc6c928b1603e302980eb057181c32d582996060f7458d573dae7a03540cf58278bf25bfac12c123004a030abc2c36d2a114bd61c692f4a883102c23945b9890251049cd85b90b765e122bec6cb0af9608e0f497caa3ef0d3c8fb582186962b22c0fc21b075960761c6872cb0370e3499b581982a65042c0bc5090e311ac635883650e2d60563049722b0270e34bad5811914a2084b1b580f8e8a515a910c4132441603642d9806b01721342975809a6562182c03c6170c6d60163098636b0070db45695801871a5882b9bc6cd071a5cda430c2c510c15ffe0a98198a8fb038ca3e57fd84560cd2bfdc5f32d6d5fe6283975cafef144c61a43d187660f42bfac52b03315fce2f9863cafe35f0cb4f57ef819a4c4abf6c5f3153d5fae31096b8afd3185431b47cf8f9e068abf3c8af2fcb1d4c3f057e3853e2c52b79c5fd2de5139e43884e7111d5f862ee8456afbf544c5ac5335858a1be4289848126695f7628c92f6afa7034498953b9a7721ca2ba0d7d30a3e) (q (ReplayFast.packedGroup 6 0x1f84451882f093a1204616815f28225c445fe850d27b54b462f085d125a151b6a3686870d2a49d41c2831ea8db19fc34a836305ee06dc08595072b6a1a1c2ec853f28da5be441f86e931a256dcc1ec21d2bce103c22856f9807e4ae4080870304d66354c1e98db2df260c2c6dc5410dc6636c7138deb0b120f1c601531b8a8a150c98d58db807e1a1c34986950cfe05a40b9850b246a0644b88583d8d3a09ac2f085d10a8202cc22b8505281a22944518cb3105e1534b7c858909a660f4619546dacea51b2c6ccb610b122d9ac6bc5410a7e30f434a97871d8230640e998aaa8db56d434386950cfe49c4a3695792b6e4b5410e821928a60e7c18e58d58d0e1a5418f94a7073e5ce2c69c6870d2a0c7ca5383832c055be633f858724e131f66a68d8d048631f2b01c21925ad56de29f85412b07020403f85b4aaf715042a19602a637057c98d53778a7e1504b7c4c6b8a7e1514b3b4c47837a2b1a521c1bd1a9915be6a385491bd509ae18085e304d6519c5f2856f18d614fc6208a43148e150462393771b2a343c6b88dcd042604d4068858b24d94dde1d6874318960d3c5634c6b8ade1a1c33f937718d60e8437353778bc609aca338be50a7e310434a85450cfe0abc0e58ac705ee2dac1a592c498d7150434386950a8a55ec18e456f8bc609aca338c6b17c9152e374840f268509ae1c285410a7e09ac34385d90bc61a5418f831d31a2086437183a30b6a4b5c206829303223822135c37504d61004203853f1882150462386870d2a0e14bc3831d1846493c1ee8d411c0215246f243758d0e19fc375426f81ea56da135ca49148a1a1c2ec85e30d2a09ac13792d707060c7c09e8089276202fc149426f8d0e1a5433f831d073e1b9a135c349070a07fc29f8c411486291c2a08c4706021a1c34a831d03a6079c10a821716420eac30f8743189617dc34e939f114a32cc3e388690a96162c137826b2b1a560a137c53f188233fc2a4958d1a2509ae09a926d065a032406887e304d609bc3d5822b06e9152e6d48d291b12152c2b7813501a24ddac68c6870a7e150433f8219319f1ba4c66c40f0b6931ae2c3853f1882151456393d50bf6514c5b586a5195e0afc1a5810118d5632e64e8ddf04c23622c64c40b08f15e3e112978eb18f175c2ef865ab1870334bffc12f03455eb626584cd0a1a0f64aa851e38816478ab23c5f12595554698e92bd0ae149fe8028e6304864062275c4eb24fe52729b2c6b708ed26d601e8041214a5eb488c439182a20e44167812127a2266e03a80170186065a4c7c5b10b66022246dc04f00a25ffa43dcef508be4692365c4872aa1117602a80510d950996132805500a211744cb86630d97121cb23466380de01cc270445d8a220994269845d0a5d148e35b93f888bb105c02a8051109a212c96391df268221ec456847d132626d436684d084cb09944d6869f08b90996132850d00de01cc26984e10a5e213442592c723be5c844cb8523136a4c749f387368c531d04373445d8a1a134c9ec943711b50996036807304ca11e422e89ad0e82117436589ac88bb18a4036807304ca11e44cd805313e6117439b4629933617dc34e850d0c52264c3318527132d18a6286852330ba265a132c99b26ca26b4132805313e61cdc22e873b0d3a143426993db131e18a42c398c310ca408c4c98523311a265ac61c753281911762fb850d136a5f9c98e426593364d944d685f70de614dc286805500a6013c4d38617318626d4c6387370d8a160c2c285870dc618bcc038ef5234a4364487888108ba09948f558c78bee4c742c498c5b01a22cac61c9a7133601c4039862d0e6e16d42c4873d23814d963a186cb93361aa4286806f00e6134c2708525132e4eec9b2898e8c5b18b436596eeb183167cb7b58bf845217fc97f9436abcf0104af3560b8802582cab458bd8e8e20faa99c2c92a6562ee28b8513181d62de028805509a162d624386c72e215506c5b95410a1a14641bf98b4b1730d24a4e58b7aa8214645f25541871a5502b5ac153256d55060a9850d2d3a550428a8bc6ad3b058cb5a868b0d2e5a72c5acbe514922914aab575386160782b0bc0552c2d475e1ac91d68cf31a8c33c5541aea61774aa05375882e21ec9ba98aa84e722bc8fd88b10fae22cc9c88cb30bf608a415f834b0d4a06f4a329289049e0b9cc3f82e90aa20fe4108939884d709cc2e1826ab167187c13658b1869e08a41b897738c4619aaa23c1d306354a0e9419447256e108cbb9587db0fa22cac57c3ff07d162b615f86a12a1162ae35e929288d702e4235570d8d5a1bfc2f084232e195c4637f97110a0162a635b87288e7f054c39f58a7aa265c068fe97d08e7f141c39f83670baa5c0438b58a582524c4a9ffc48127fd5d9e29b9766a9471ce498352d18166115a953c5370bee4b449cf485d913a1c2a218c85d0675027e06d809e885710c42dd842a8fdf4f3c6b594708cd71fbc953866b29454a9e95386650fdd628e1b79552b14317c49cd552d8d7654b2bc8c66b06754dfe29b86f904525e42136c36d10c2076c9bf826cb13f598c1d253d5843a072a16ad4eb06820d0c341868b05ae175c2ef82392d164f541d98030846f0b5411b8346b13b06f469d52938c3a4a4a160c5f705815b4637f96d08ff319dc33783710ff220a2c4dc57110ce11aac4cc19b0142) (ReplayFast.packedGroup 6 0xc2c66a8185031e33c46878c912af70324adc94018ede486e3cc81a286f70144029837a8eb31d64136921b26af178c34a92a728025e3c1a252a7a6ae2f9cc108b6c9ba3377c1d08dd08eb309b434a867f05ee1d64435c67f0d2a0bdc635886b0d2a625c442987515e542fe6668ce50ad23362435c67f0d2a0bdc635826b0a8248f46ac8a63069e21aa6acc5d90bc65f62435d87516461d0c1d647598a7e151403881ca89cb150490d8c4904da2c7427283891b6113962a0869528021cdc1a78ac2867b06f469a427589ca4a9a136c5410a8a09ac12a81fd04ea35a413681db06b2150451a826b04aa6384442426d84ea09b42a0854504d609540fe98e91ad109d613685410a8a09ac12a81fd0a7e1d0c13a81db1ab20e841cf833d17b62f9cc78869d036e2154c77433d9aae35442f18695068a0cf462e82452b0d0cf66ab8d530d2a14fc2a2867f067a059417c81cf14e60904697433d82ca569a13ac26d0a8228e451a873704ea0cf21bdccd50616355a19ec5410a7e30f42f18545280a2d9c56181cf31390c4e2f1869507420e8c19f4275873e2212136c26d04ea1d0c85f427586f608ac16285410a8a09ac12a81fd0c3e076c189870d1ace354c432886b23f61d64680833d04ea03a4a7987990f0a56641ee957b1ab942fe1bd82c50a8214fc61e8c490bee59ec5b398d9217e5ff2c6cc5410a7e30f434a867f06920bdc454c1b7306109b61bd82c50a8214fc13683492ffa1fd4997886911521c3461e98f30ba2515cc7a426d875a19fc2e8871506f608ac19885410a8a09ac12a81fd0d2a14fc14c8c6b05ee63d430f81db04da636469758f58a7e150461e8ac331be2d9ac79d39f189163c669786950a7e19fc6ab82f731b10dee343867f0b0e1b9c16282550a821d0c3a3837b31e2076c92d8ac2b1e315042a2826b03fa354c6ac821307420e7c6a88d011aae034409a834d2f535ea419758ef8e8e2f92c76c747176163ae1b698e98e6e076c5794a439ad2290c6f0437b86f6312ac73c53f0a822c745908589162d639668b8d010ad234a2c71c15527a163864c58a3903b624d21bdc53f0a820dea17fc2ff1a51634e35198d2988f31046238b6a910b178c34a8884b007600c59f566997662cc41a68b7c948709746c6426b84d6290c33f9668b1bf5194bc19512b1b723f4480898eb1b34d5c51b8b6ca6af4d5c1a8834f167d634e2fb9858af1f24c449a8154ae3f3164682824319fd56462a2854300ea5c7aac3c90111fa0552abec21903ed3746bc78d889487561c6e898d32b2255f413598d9069214fc1ac98db06d60e7cc6f8a4317b5637e35085ff057e63761149508b1b7519c135557dab2209ac6e898d931a655f429f8c4328ca215c90e835917ce544c1b59466b1b31a1c34a839d31960c72ac8d8d31ba2561cabe959098eb36046a3824318e9635e105820f1a65632e2a0854531ad56461c2836304d6632cac88ad2b1971a54343831d04d6095496b82b5043236246a598cb0486562c63d58d39ba2634c1b18a72b1a737441ac8ac904d61a1c34a85410a8a634c1b5831d0e8e0eacc6bc2b5056607dac69cdd1069209ac29f8abd152a17dcada8a63045662b2adac3832b230acca33c74707553746ac386950cfe0bdcc68849d1ba256d45394dd18d2a1a1c13598d105660ad496b831d07420dac2f194672b0e564433f95870d2a0bdc5b68b3f069e3742c68c3850749564629f98d117ce28dcac858d18a7e47fc1a8889d1a7248740de951317b55e7e2fb967aaf1f19fc34a82f71b52352c6e682dd048229cab4cc53f0a8a4f52acdc6870cfe1bac32986e8ab0f09ac29f85450cfe4f54c5e42ad841e0344156557d84d619fc2c398bc83cf079c11054a78a82150c25e83e8a5ab0d44962488582aa0d1224ec6870d2a15042a2831f110a529a17fd59b19fd09ae29f85410cfe09ac24e82ff0b0e20fc3a1837bad32310a17fc53f0a8a55f416d92d51b520bfc0e78d4b05ba0d9c6e642ffa5aa55f416d849d0d0e1a5429f837b063a0bfc51b8d4a86f7127496a837b17ce561c1cf8e30ab0f127496a957d3042373296ad57d05b6127413586870d2a634cac992d5063a0e0cac395b5a4ea32baac8c34b1a71561e29f834906ce2b24621978f16454b5616d959331a656dcabc85410a7e56d424e85e10ba2634410c87430b6a4b54621840d24ea32bcac89889181155f6abe958728db1a5429f85450cfe51b2ac3c49d0ba219fc5b693078e864c1aabed57d06ce55f424e836316d955f624e921b16da19fc34a82f7093a09ac343853f0a8a2b24b9c81cb063a086c1c18d89053e2c8a90dc5d1243528de62181bd1591127613583012b6a1274b7c979f2b0e28dc6d48cc12afa56146a5820b29d2038407292b9029e33e2abec53f0a8a073a51bc26b093a5be429f854526ee073c51b53778a7e1504c6c4a3784d619fcbcf883f093a0c043508caf06920e8cc50957d26ee229443498d70a8216242c78591037a28cc51b8d351a6604d4068926cab0f14fc2a0804112b6287cac38a34b1ab0b84a74579f893a5be4ac9858704d617c4bcf86a1195e0d24c50980d11495e7e2f8854116ce184ca9f87e0adf31a5433f979e893b1a5429f85450cfe1274c69927528db0d8c9ea82f6893b51b429f869f007e0404ada826b0be21a1c34986950a8a150c33f927109a6))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c0e98305051e36541d1854b19221532189c26310ca0cc4953826d06d6055413a826b0bb2178c2a085450a860cfc0fc837b1ab2021c03c8293018200c41f3862904c62194198826d05f24a9c135833f1ab217640aa85e306d60a4c2c585410a8a07e4043854307ce09d403c80c1006207fc29f81cf09ca34d41898d331a8233fc1838327009a0fd40688ccb262603b401b8ca68b170dac1d244e584da0dac0aa82750a8615142a0826b04c6219419892a7067e07e403c85d90bc6356414980c10062053434a867f0d0e1a4c29f8a3705f2073c12a84e50b1603fc0c89711023e1a8438488a510d221ac0de8ac315561afc949486b8a7e150461e8abd317e30b22c5c5450a8209ac0fc8d59010e098c29f81cf02ea05c4ac68c750ade2af2272c5410a8a07e40ff8d5906f656146c4817111510cfe0aa826d06d609ac2ec85e3051e355c1d1854b1922359a0aac54504c614fc0e782f904da09ac2a081fd02aa34bc19f833106da1394c0141558a8a098c29f81cf05f209b41828d350b16150413598e105f209b41b585e30d2a63ac0ed8347146a055219fc33f0a82151413581fd04c614fc0e782f904da34bc1ac980310d606f454a433f8a82151413581fd04c6219417c826d06d6178c34a833f254e63a46ab486b97b60db458b462984c60be4136854116ce18a46d48e01060e0f74672811f16a518a6131937719221d1c5b5458b89ca2b4a2a5c5d90bc60deca0b854a84eb17642f1804f00a60a5a131c5410a8a09ac31481fd10ca0be4136836b0bc614fca02898519e20c1c1828ccd18d635441318b1d125e2c5c4998b2304ea18a42a0854504d607f42f1826d06d6501417c8cf1060a0c1c666898500a231ac131886b1aad09d610786950cfe0bcc6548e2f1a0204c42c585892779098e6a88c4d10ca0be4136836b0d0e1a4c34a853f0cfe0db412c826304c22f9c5ed8c890306064467697111ac60e945ea834904e933c64c28c6b0c5215042f1826d06d6501417c854504d607f46a998eb0bb21744a36854d31ce290e3a3865a930b1a5433f89848c5309b41b5826b0bb2178c34a85410cfe18a4147923d130b0d8c17b48a9862633e46788c7a8f97090c3e5462984da0dac1598d710c51219633f85d1260d152e2ec85e306f60a3c159854a867b2a5429f8bdb0a8a073c19e8b3e8c5317642f186950cfe5ce417b8c6b051d15366d483051acd0c4e69a8d4b060a0dec69742f984d61a5433f8865150a31ac17c83a306260bdc4548b7d06962cc217cc26b0a7e2e9c17c8a850bf618a443282990ba219fc38a945706920d6c6cb8b3116fa5194114938485f309ac521886505f215341b18b308a9b09ac4c28ae310ca2ecc5218a85044a0be41a482990a7e2e9c343867f037a353c3dc880d27461532521c26b176621941d1831316fa2a14635834f1151261613588650d2a19fc1598a8518d626141d1831305ee59a445449858a962192454c26b0a7e2e9c34a867f05ee3782314c26b0a822eb429f8ba70d0e19fc2c385890c522ec2432c86504d663b413588a90a822eb44c289890a7e2e9c343867f0b1236a46c4820f1a521bac068928f2cea0f146f848a990ca09ac4548743176522a66d8826b0a7e2e9c2fb85d904da0dac2f1837b051e2b8c4328349273e229442d874704d615045d6861f0b0e18dc5d8486584d609b41b585410a8a21940fe8a4315c52196136836b04d61a1c2ec85e30cfe0a3c1bd86e684db09ac2a0826d175a14fc5d388651ae62ecc3a38bb10b12375c6ef839f115237426ebc26b0a8209b45d688650e8e2ec4309853f174e16246b98bb31bae36c6b4c8db09baf17dc1a48dd69b6309ac29f8ba70d2a19fc6d84de1a58a2cc26b9c74310cb09ac29f826d174e1a1c33f8d730dce161c1d6886506ca0d6c5428b3131be2df2432c26d1ae60eb41a486870cfe1ba4373826b0a822eb429f8ba70bb217445d985f70d3a378432f935117164b54a9d8864a6a309ac343867f0dce14fc5d38bb30d3a17dc2c39858a5ab161c4c5846f29ea408c26f8b969bc309ac1368d73075a0d24343867f0dce2ec41358541175a184c29f8ba70bee161c6ebd53f273d36c617b8a8525aa2cc26cbc26b0a7e2e9c1b28a85037a2cc26b9c26d05f20e746f042f984d6261c4c586870d2a14fc2a2867f0dce1ba42a5821f0b620adc04481cb027e0bdc6578b3084db0be4136839d074637826b8c3a30a971a1c29f85410cfe152c3734d598a82151410b81f89a23344402985d90bc60e4c9a88d118d2a638a136c26d04d615042a28543071235646cb8d731ae207e491e98d7010e34ec1f380391bae344402683f5026a5f4a050c03f0a8a150c05080ef006135c62ec85e3051e0dec6ef4cf18486335604787ca99231a1c33f93a28eb30b14c6e426d8eb209b4531853f162e0be42ec85d106b20d8c5798ad309ca637c69d858731ce0e7c32d47598a7e0be42a28363039d139658b81bd14c50dee2a08545043207e217cc26d09ca1d646d88d9506f61a5433f8d7119aa33c4c4b82f901da063c95c8d0f1922022c09a923981923736a0080bc99e333c41c48ad29ae333c46ca826b0d2a14fc2a085450cfe0124185812b1aae07e40fe8289247248f40ff8219192235c417b8dcd019625645b093770b161f42678c26b0a8215146788d57071207f2678cd95064e) (ReplayFast.packedGroup 6 0x1042728a10802b094c066826b019231441bd8c5d2b42324c63d877f18da15a42f186950a82315c00a8c65068a1cdc199818f18cd13962a48c5a802b005401f898504a6033413580c918a20dec62e95a1192631ec3bf8c6d0ad207346358c5b0a920e7434385d90bc61a5429f854118ce0d1c39b819101821ccc3148b10802b03341298c5704d60324628837b18ba56846498c7b0efe31b42b4804f039a1a1c2ec85e30d2a14fc2a08c6b18b6152400a8a11031e4ae463383470e6e064408e873319e22e8a00ac253019a09ac0648c5106f6317462d81a7039a56846498c7b18a603943bf8c6d0ad20ec402b80630076022c00a874f10321e5c0c883df0296146c63b425384d6017c06281cd077e14fc2a2803d2cee153464c84e51a8a013c04c837b1b7a4ae46af80e118be224c4c2818f0a9632e46ec878105c61fac1298d9c98bf07341df85e10ba261cc05b48938a9a3264027803d01324ae4349869501fe05cc707454b9b7a00f44c2854b197115362a6826b19260dd22a6c0c90a9a1dfc64a81cd04d6324c64e85450a7e59dc64385490a82224c640877b191215a424e8c8d06162e8a449c40b039a03242a6877f192a0ec41358c93193a151429f9677190e152401e80c500a204f40448217191215a43d3880b2e0e1094ac047a780c6018440385928ef712746ac454d8a9a013c01e8099029a4ae22a6c04f007a026495c826b06f6324c2a2853f2cee015c06286950a82317c06182550502224c2a6877f0f4e1dec6978ceb1a8234ec2b487371a9a0ccc1d18d388f4f03840e685e10d261a542a08cc701fe332c6668cd9217e05cc0d383b129ca1cdc27f8ccf0f591dfe2a085432c651dee0e6854d0a92026406280c304d6013c01e92b906f61a1c34986950a7e150433f89850322047cb88943910d605543bd8cbd19521e9c65a477b81321a1c06280c32872055434a867f0d265c440e6854904aa013c01e92b901c20dec29f85410ef60b8c3bf8dc91aae36e43d3c51f0ad2309a3bfc1cd0a9202641bd8063018a05dc05b84250efe202c3d98d611bfa069ca72477f839a0f241d88dfc8ef7017c03081070ef61dfc3c887a72b8a070c6768d63001e147c0a5454d84d6026406280c30502095462f804f007a4ae4070837b1926151429f967700be01846728d671a96377c4c28cc11aea041c3bd87a10a9a586a6bac5450a7e59dcac24ccf839a00ec29f8541034e15243a58147184d324e2068c9298bf1514135853f2cee0264027803d257203843498695021e03fc0b9826b06f6017c03080c51a8e35840d380c304aa0a046ed830d0f631ec4088426b81a20314349869504d6317c6bc804f013200f495c8ccf021e36040b6817301fd333e66781911b0a14b46bf8d81081659326b9c211042635b26aec3f50ec5356e140958a81fb03f43ae4d518a7e1504acd85b4930b01444c24c5f81a2033462f4d3d809a012c6ae4d33826a3682679c65308f107360e6853f0a8658046794d1385b649d267cc4d30dd533ce343867f2cea1baa678c36f02a9335e093947c99630534ad94ca78f661dda649c53f0a8219549a14c91869e4e6a645c3072be118a61b88154867b52c405543278802529a14ed6510f3509d602880550999073619e81cd196200fc2f085e304ea0144076818703224ae405381731bd509d666b82750c5233ca13ac33d039a32c401f86870d2a03bc050814f031a4ae46498dd500a60a7413a8d5b064e0c3448446299a2618a46f54c75809e50ea634c12901d2538a626c785243518a609481cd196205d40b98db518d2033431492652b5528de32b94da930b03b495c492f8322133219ecdeb039a32c419e817318d10cf66f681cd196224bc09f8d13019a37cc3718df11b32084c09a81a30f321e743c287e7067a52f4197492f9bda37a42968d128143013c050486b8a82150cc57462984920914314433d839a32c407080ed19ae0cf4acc46299aea31ac69e41cd839a379a1bdc21704fe4b5a0e6cd13039a33cc0728d9906f60b6c08086950cfe0bec09881070efa1e6c63586291ae90dee0e68cf301ca3664098886b020e1e043f5837b065d22a604780cf015521ae6cc853f0a8a0b840e78d3c839b344c6cc81310202073406880cd019235d46348c9318d600f40b5804f031609bc6578ded19ae0cf4a3e41cd9b3204c40e681a286f714fc2a081ff0426083c6f88d750caa10342da41cd9b321e744328d3d039a0b6c43541cd9b3231ac6ba820f026200dc29f85410a8a150cac981cd1be2021ca68837a90d736644328d3d18d635d4107879d0fce04c419748658f3a1f9c32dc131041658322a5c2e3020d13962f085d102ee113ca4d437b87ce379219fc0c730710cf625185410a8612942548de9261a37920eec20506160772193c5410a8a095413481fd1ab50c4e35286a115750be609a82a981a209b63e782a884d703240688c8a84c717642e898cb04c6580c32d426385661a1c33f87470dce47c41bd41558a7e15042a2826b04da0be413181cf02aa095418983770f561e64272854b067e07e46ac80791a222cfc5ed8a95067a0c9c0de8d3319fe18a606881a28a97055412a826310ca0d249ab44e58626055413182f904da0dac2ec85e30d2a074c1868305052e0cf46688183068d0c4e0aa826310ca0be4136836b04d617642f18331254e)) (q (ReplayFast.packedGroup 6 0x321ebd28954990300fc02082f486cb0e5c30a834919020d94bd388f699030d241cb861519025e9c641c8f705fa2392640c349072e1a8c6408c83190e23dc281933511c1321ebe7839699071854bd388dc99030d241cb83c706ce31ea19bc6a30a6e0b141cb836f0d761bd48ef921d0eca1ca4b20833708fe1204286814311be62d44704c7b91ee2554b20978323b931d635d93ec98e701040218c6d8c16158a633c6150c71319697e89aa9287141c4a1475986de0d3c3ac4c61a3fe35ac8ee4c5f908a4dfa4f3c03f0082279a1c7cf2312aa0d241c789ab069623da62ec0431436156c51e4c5b8b3e5f5262bc3e53181315647889f311d9314e9ce88de98a318542f8954c96231aec91245038c1a00f4021841d0a06115a521c3c7037a423a51ad1ff27360d3c49d4a29837a60c24f7c5190c4255324f3c36505e9277629b936a93af17c43854397a46e0e5a477c69f0be26172449c5f111250e5e4778d3111fa1d0c17e8a1f12b606f41cb920305fa287c03a8041008601ec28489d108f60f1c846439785fa287c02080430c0a0e5c2848f3113a12616283920291df34c44ad8a4d11fa23bc50f8985141206f42ff83510d4e01d401e804300f64e6c4528cb328962744282841d2b8611324c2c8fd12f717fc1a886a730aa4e6a477c95b11fa17fc1a886a70082010c2ad86ab0ac229142c3859b146a184c9cd88a510b617fc31b48e7826a3d12463c5152d35224e28a985a8fd71af43e6c4d50f970f74942479788f211323c0c99905fa26aa3a0c97305fa260232ec5ff31b90cf604680c7067a60e2265c6a327590e662fc81bd2d590e5e3a093ee84db09b4044839902420e5c00e862907ce132a314c1f30635132e36a8121072e1434268869725390f4636a81210996122434b946a873309b404483d10a2a14341cc8629136d192ea32834b2f1918a6286864b2cd6275a1e8c26d011218a4021850d073214544f783d10ab6279a1e8c2fd13d617f4310804100864f3c1e888a48c97146c28f89ee8c5318a4286839904da0224325865d0a3e275a314c50d073209b404486290c961bd432e89dd13c6104c1e385f911be1e04b67885723ba3c8c4a04781844608a4b7d89908cbb14341cc826d0112145c325c51513dd18a600e968287a31aac42d95370ac10c961e391dc85fb1abcc0a42f38d5a0b1c17e429780a6014434b868906490a26029804f0bd2177414b426d809e01442868397033d028e02580471f6a3e2c75980a304da0bcc72883d10c0e182c92782891f023f243148f930486239c2a48fbb087e3eba1e8cfbb00963e2c051865d0c06493c7c082f31ca23ed41ff86510c960f447c98fc91f5e090c2a488e68cbb011c7598fb51f760e2e06b925685e709b4023958b1d650a2610c84030aee16d2136c26d0cba3942136c28904da0e2c18080471d66012c7c5827f1f26001c02d82431f02576c16d82f31f3e53a4783465d8cba09b67d28f7700963e2c0238eb304fe3e4c13680a3008e3acc0258f8b048209147c08e51249e182ca4d426d808e3acc0258f8b04fe3e4c12a805700b2016c136438b80963e2c1c5923d1f02011c759827f1f260a2412182411ca23e9432ec1771f850a261c580471d66012c7c582890146173c477865d307623fa32ec04b009a55421c5c04b1f16011c759827f1f26028c7da85771f920e2c3038603249e526c7c08e510486239c2a48faf08c70ff41e8438b9f6a012c7c580471d6609fc7c982550146175c2e7800500b6338c6708fbb01ae0ffc23a94c90c16394492787cb1f01029615587cd10261652051c0471d66028c06b8fba8147011c759804b1f163ed4671838b018600a401380a3014a494cb7683e68717011c759804b1f163ed46718ce1050e09fc144828b2cae3eb42f584112b920ee43c0838b0cba0ffcb3983e50af607a40f794cd121a118c46397f088c7011c022804d08c6188441588b30e421aec45d808909be52221c5cfb50772104402288c30f2e0e2c8e8968303de24344bd8031148e0dbc4d2815d05ae4f421c5c047009601341f0838b1452291c30e989a8f2f230c1dc95c91c0a0f940f794cd121a5a7c4bd8a4706de066c0ae89a48f033ed431a92431f751dee13f8629842e035415c454da9e252d4ae5454ba4d2608c9ee426f8bf2549a129d19508be463202fc0151992094c00a805f02e6348a02fc253002a017c0b68d2280bf094c00a805f039a0efc34986950a7e151407f826f1946320c07180cb1a3a3414b3b8c930ef633fc17f8d010a9605dc68782e3020e52d4ae2454b802a348a272d5cf1a2d09be01e85450a8631d2129c01504a6033c682826b192609bc1ba40a18d0e1a4c05084cc84df09bc13543458bb217444c78a4284df102c12980cf002a031468284790cae34aa135c0151a39094e00a8c5881430ffcaca401580c6073406680c904d6094cad08c5119260dec63d8c5d0efe31b41d88569002a31540508c5701d209bc1a283df29be56621a2c77f18da128c2538c73081604fc270426f84a6033400a8c552b420324628826b06f631746498c7b0efe31b42b486950a8219fc6298c6b18c20bec24e8c5b05c20c2c59540a1839a1dfc63683b10142062c6298c77095258244454015819a094c13595a1192631ec0648c5106f631743bf8c6d0ad20d14027826f00290d160e6853f0a82) (q (ReplayFast.packedGroup 6 0x21f44b083712cf634c449b487d8d3e21b60488373281d1fbe1ac8503807e00f40a8817883730dc40dc42f3812217c400c866b0a061fbc488898d25ce0dc40dc89672cf60d24179893e8fdf02443358503151e00643f789131216628c4828121070a00644cd814302a6611c48c47ef812217c430a866b279e229442d863d25ce0a7c3f78f2311a51fbe04885f10c2a19ac28193cf114a216c31e829f0d3e235c04885f1084d19ae45785958ea6612a281c09100322a3c28189130722241428c92f08a07024430a92e725fa17c44b393cf114a216c31e829f11a50f461a885fd0a6e06f428191dd23fe22949c883d110e1140e40688a323fd109e9a68f2e87a3109c12842c38d72145caa641bb8c4e63020dcc22b2ee5039e1a7866a81231c0c00c804100861a7c28180910ab61d1c03586071a62039c4de83d1122224fc3dd8351037a4fac4c640e79a621d1c021855b007e039c46888e50fde0f1c7ab82e12265039e021855b0e061d1c0358d310372175c34f801901ce24743dd92011331039e9e788a3105e1a7c01f80430fde0f1cc40896903763d5c899858729d21bb40739714837325cc4698969126d024645d889d243a228c3eb88a5272232cc00c89230c46140c4bc88c30d3e1bd4019801b00f23c8c4a888c1134623c42ff822506a2237c29b81bd28ca47746a7887104a261fc10883c50782024443e81f70aca1654436884900d2041417481b905861d2246fc50312f23c8c4a888df1176227490e80191246140c4bc88c1134623c44b48a150032006c020804300f221f40fb86ab0b361582460c37128bd140e00c850312464b9c457875311774f3ca0688de8f2f08ac34f870300d617b4a848759807e01041a482f52699140e28180790032006c18081f50d3e1c0c021855b13e6247448f85f70e8e01ac2eb8607122223241e38c7525c63184485836b280a240a281d2e7115e1d4c9e785030e061d1c03586071a6224fa281d2e7115e1d4c9e791ff07a21c0c3a3806a87a3181c46e43978086156c4f98a10871f0af44ee4365a61209b63f897b0803309b400c8703072e0e3c1e8851313f6140c1b2850a8a070e3c13689fb0e8e0acc4da88e087a30e3c00c826d0d3e1c0c03a803f008601ec1e8850b08e63d748dd91930e8e125c9ed89c487a30e3c00c826d0d3e109428185f706ca61744fd436580321c0c3a38364871f0e5c28c8397003217c4c2588a510b65fa42c386150c7a08444538757113a477c019931d25e214bc29983fb09b6034498988bb299a2302136c075007a010c03d826d0c6a0e3c2828796871f01ec13680190d3e0e5cbd8889d23be4c842f88a8f12860e3c4c689b70eb2149428c8aed12ce134c1e8438f84da006434f97b1114a20842f8838f1322125cb1b499180321a7c1cb826d2f6225b645387572fad250e13680190d3e0e5cbd888a5104217c41c788dd2c6e146424b8aec84db09b43a380190e0601ac2eb85d5056618ac00d801d00f201ec1c48153051e4adc7168c5703f109b69908d3100321a7c1cb871d00ee01d400e807900f6254447889a32ed231d41a582bf0bfe08a4a84889d12f20dac8ef826d263a1c3c4a1968292d30f1c630450391be1d1c28148df942a1e064e286ab18e5140e00c87030086156c035860713790e3e03a807b02a65c142828473071e0e5c01f85191ebd0e3e0a9803f007a05e41a4932100321a7c1cb801d00f6143429283e5293a228c44e882f23be4c74a4088df1322278c2ff875923a625a21b2c60700d5006698780190f0226ac4f3893b11ae06f43a1804100864f24798898c803300641b289811e46255446283970066010402188f7071e1d1c51e85f50a0625b4459827310b6286c2b085872fd125b63a38a3d070601e403b807500f609b41cb931d151e28b44f5894383e61d06090831a8a0723dc7918955070601e403b807500f609b4462839700661aacc228a1b145a09cc98e438f91ee08a47918955057e1a9c1c78383072e1bd428186830d56611450d8a2d2f0e27ac1d5847f2d8a0a643dc8d4e8a0723dc1c1934900f601dc36486e909c220fc2c3807900ea09b41cb8a3d0bea140c2cd8a2d263a22cc42d97e88a071b24374883f1e46255403c807700ea01ec1368041143616d40de91d3096e429a1b2c01900ee01e403d82fd0d521d0c1b286350a06234ca2c8383107e16d48e98629097a1382281c0190e86279c9e483672406141c91683970e8224dc4b3896d037a144c9d7436586ce1aa42819317128623c200cc3650032316c47b954b11e1316e28186a30a6e32041cb86bb007e0104114894312aa0d2c0de922518f6125479249439902010402186a90e861c5498b860d12a227141a581bd078e41f2281cc5d05fa1aa498b8a1480330d941cb836f06920064b20932f116e140c62e82fd142a316c96f8a108a070d241cb96410fea32cc3f982c50d761bd429b86a3111e11fc1b38a3d13d61d1c363806b0c0e272c1e392dd18f6161c19bc6ad0dcd00661b2839706de1aec1808019003623dc64188f10d52279cbea8c5b05b2161c476861b066e215c96e88dd0a062384240974086cb0d944a188f719061aa43a187150c1a23741e3863500ea010c03d847b2331250e64083970c2a321c64083970d521d0c38a87170c1a628c17e839706de22cc45791fb2a26251c49f96d91285) (ReplayFast.packedGroup 6 0x1ec2128475003a0b9414f83d104861eea172c601044a01d4035801900f20ae4312841300f6109423a801d05fa00fc0208d7b1e7241a46bb82e505c647acb5c8881114a18f49cd8a3c84af01ac17e88f104ae23da3ddc03f007a01047238e6705c239f21e8c06b05fa28f42fe801d0d421bcc312807500f6109423a8033002e006406180411a863b149d488a5113a5bccbcb826713460e5484342578be6007437986a10e0a17cc312841300ea01ec035842508ea00cc00b80190186007400d8079114a2274415885b0c7a18dc2c383d108ca325c1ec977f0afa095c0fb8ecc87a317cc01f804104b65dfc65b8d4305c2366a019c01d00d60bf40198a4d148a1a8417e8033149a17c400c89310c325ec4452885b07a218f23cbc5e908a51d6614f96848e0f46742a490a48c3f1a84bd843d1853e23f21cbc36d2cf50e463619544803b00cc4ad873d00d600cc4ad8075003a01ec1c88941071a4cdc23c83e5129a0f748d2439180665cdc4ad4077aa2606f490e927a80d70bf4019807700ea010c03c807b0c3e156c3a3806b0c0e0e44bb08a4d11fa0f449a743918e8e0bf430f8397069200641ac839111ee232446990c711ae0af43cb439180f2006400d81f513e61d1c17e806b0c0e010c2ad80410e0e4e5c1b583911252260450d8a2d139606f40ed83c720b90e463a382fd00d6181c2f680430ab61d641c898ac8eb326644b4898c8e0f1d1c17e8033003224c4526898713620af490887968c3f00cc30f439780660e5c30fc82d12b50e5e17e874700d6181c2e780430ab600cc30f83970e0e293447b9547069626aa383c0330eb20d4446b954711f9187e17e80332ec2293447e8a1f07a325a44e8439785fa1d1c03586070086156c00c801b00f207d44f9839713022414469897312ce25d437982250c3e0f421cbc0790032006c0fa89f30086156c02082fd072e24a447b8a1b145a076c69f4397857a01e400c801b03ea27cc17e874700d6173c021855b008218d401986f3072e23f44648c5511ca551c0ed870720b21524860439780f2006400d81f505fa1d1c03585cf0086156c019807700ea00f4020807b0f764d3c1cb891d2a8e076c4cc8e6d20b2090c3e047bb80821eea39cc4b709c10bf617e86c30e720d9c35487150b9e607243ed0f11cf6092483647398e720bf23e0c22b3165140e352945087230064115822911910bf63a1803305fa261450442fd80660bf49e489d085fb00cc17e8a1f05e7609c175d2812e41094e1298eea8123105c946972080670e44048803305d6140c3e088bb10fa23c43a182f311720d6c46b837111224cbc45b88c38a32617a45cc6a900861c54461915685e722e4048874305d600cc1c887c105e622ea45cc09110fa1d0c35482eb00660e4428180410086424c45c8715118718341e388dc90fb0bac01983910f8222ec0488503037a1d0c43e48bb92a20a7c46847c1806602441c88075003201e415c803d008222ec468874320da39ec12487c0917701d4019801900f20ae4048803f00821d0c8368f3f05c243ba45cc3670121140e03a801900f20ae417e8041142a23944a3829f0e8641b428187c186ce43c2281c03f007a09241718e428723279c04842f385ba140a048c091006628f417582f3053e23da179c091006628f41758623072221fc1798a1b0d56010402197230ac217b4b434391812200cc51e82eb0c46477c3e092e7151e26044f58c6502420e141b89447252d0bce2f7863c806722e404880330722255417986350082010c62e8747037a01ac8498607078e272a3ddc747271100ce01982f30e8e1eea45cc03305e600f43a287bb1172090c1b38e8491730bcc019874510fb1eec020836721091eee01e80412729140e01f804120f20b8c7a5403380660d24aa580330692024401f80410a060bd44aa4503812200cc1a482f30696140c4d540338c6a02443f78c5d01221fbc3dd8955118a0bac1798225007e00f40198041037a353c3dc880d23ba51941fc87471e5a39ac83c90050262084cbf747ef86ce552a3ddd80f07230bac17982250c4602447918abf130254bc4d542f385e60244aa588f685e7024417988f686d3622cc4242f386d218141a482eb0c4623443a2835b11ae0dc411582bf112252943fa86b70f8e4e2c47642eb85d6024400c89e712510bae00c89030032232400c809112520bf448e8041008606f43a19093078e4f2448840918032024430a85f10d3e1fbc179839111922afc48191ff06a222944518cb310b61f5c175887d12390bae00c88b9060200fc0198041037a51942c785910c7a0a9c3dd82eb251e3c423ddc019117200cc020810524da0d648374391812217c430a8391053e1a7c95797b0884f216c31e439181221a7c1368c5305e60e443f742f38fde1a7c04885f105e61eec791842711ad21b61a681b88f77006446482f38fde0c04179869f012217c430a801900661eec45c890b069e08a4bb488a5114632cc9c8885b0fae3c8c48182bf10da0a94153887d123a06f4a32858f05ce2804174487d85e6006c021860b2e0521b600c8041008618e46a785872dbe24723ddc7ef05e61a7c04885f10c2a010402187bb053e3c8c49d8a352cfa22944cc885b0c165a1c2af47ef8d3e1fbc43e88bb0f7621b44b048bb90fa1fbc34f8019121631d4482487d803223243f780910be2)))) (q (q (ReplayFast.packedGroup 6 0x1a848ff87db1145153e1b1835906ce0d2401a8039006e26a44a988f504520afc2a782510f721f5c35382e88a9f0d242de85ed0b6e17ec2fa8a1914761d1c2a793d32cca21dc525936f12fe249c35387db0a320dccbd142eb8d425c5c175454f806a00e401d85870b4e28642fd854f270609423e9c2290fa61c2a175c6a105d520d611482508fbb1b0c374447581b611d23edc039006e314a3e9c7bf04a11abe06c82b88c1b497cb50449f90921f4a217c37312cd0bae01c8037069a5e2a0abc15713ee127c4c28a2a82af055c4a5842f141e1a9424f8a2b05d626fc284860d0d5e1cdc15f8039006e1204b7088350fba0ba41a488e0885f127c51582eb137e1424357873702ae252c15f8039006e55c41a484810d4e5b843ed82e885d7055c4a5803500761054175842f103e20bc24086a72dc11cd601c803b0d4a1542175c60111d5055e24f8a2b006a00ec0ab89bf05d610aa357c49f14560d8401a803b11d61cd44a584810d4e5b844188cb31042477450786af281626fc20a8601085d22fea9191dc8e6b23ac24f8a2b02ae26fc300849f14560d8449b80350076055c4df8415085e206c97d881f105e22fc62b96b10cce050c9e3954b0e6a27441118a25146647b44f04937893e28ac0ab89bf006a00e49178937141d315e24096e098ab0ba49c98250893f127c4a588eb18aa0d3c39b82c985925a3a62ac49f129623ac2ff8035007251d4452939104a2088c11498950e6d127e34f88eb007200ec01b835123fe228c41787d705d219dc24f4c53905e1f5cb70867705d130be1c68390957f0dccb384a4d84c224a2522c30b2dc912ae0fd81fd010e00bc1f343458d7a0f7430e851b082e12142558460802f005c1a24a3d802e32c251bc01723c528d600b8d10910b005c4424a2d802e4c6a16ac01705a9263e00b898e944f005cb864a1f802e585a50dc01723ad285600b92829423005c99d4a09802e5cba500c0172f650f2e00b83ca93f7005caab46b3802e1aca169c01705a527ae00b92c293cf005cbbe49e3802e5b6a4e8c0172e1d272e00b969e838f005c0e349c5802e4f0a27dc01709f50b3600b82cc9383005c9f1415f802e057a4dec017245526de00b95048917005c24549b5802e4ec24d8c017247526ae00b90b29347005c93e499b802e48d24ccc017268d264600b92c0931b005c95c4987802e47324c0c017247d00c600b80308113005c044496783b6259a4bcc203041e42d24bace85048642124b9c6fd2eb10e560a8839525d5259ec5592bd2fa1258629b86a5057a4da24adc01708164cc22dcc6f30b71255637b93fe917717fc45d4951869a62b24a6c6a33119251e37b986c92871a84bdb49418d3e61aa03cc04d00f124fe2068d508c9708a4325493b8bfe32423fcc6230ff124de2fc96d492170d2c4854107824e041a498c0e52b5d24a606495b892470e54b4e491f8d5a5caa48ec6ad2a0d0bde35682f68147012405149198d3e5eea489c2312d2d1f1630987c492231bd4bf5490b8d4a5672482c6a12cdd240e37b96f091fb0eccaff48f78a2647ba083c0e3020d23c62bb92e08aaf1ab42ab43d591e2454491793a511ee422cb44824121f25aec01483d522ea23f459c83c7166523f616e912c91ef07440e7807f0436009c87c80b71d1523c68a8922f2abe30bc0e7968902da0d041a1868311db175c38a48e58ea647ec15f95010b7a0cd241dc82b10752386354871a91bf156c52448d780aa014446b48dd804201c40e4803291af121c36384cc91a7014c02888d187060c6a464d1e52a524b72462d84b0fe22a3a45dc229069e5e449cd454da47a1b14aed924f0d5a4d2a0d3c1a70a990bee35682fa91731ab493a4867890a5d0200cc607037627cc2a0867d265a553c00c82772496556203cc3f500f103f601a80fc8f7704c443292608f0304c417083288eab00d406387508b43033474c456b8daa0484266455f8ad61286433846089370c6ca2a831e87a3102c51b4381819a57ca17ec037006a38fa172c61710b620ac9fa42578826185c23041f7840a0c2c19695ef022d04b62fa8225053e093a03dc12d0256450203cc03928ed01d6096811280d71284334849a8087005c044821f0dcd010600b922b0dcd00fe0b38196807b18bcb1896a92bb65a92019c6030b4e52fa00ec3072b59006e34f93b72d290066303862708da168432c40179a62095c019801907a20bf4035801b003a005c01e89108037010402185612d02157a00bc06b003601e400c83d100660bf499b81f7007e005a035c3d100660bf499b806b0036010c03c807b0b6a0e442e79702807f462c13490e4803b0f4401982fd266e0b9412b801d007b0bf4019806b007900764e085891379005e00c801700ea030c00e803f00823b1c75382e11dc10bf61c6803285cb00cc03582fd070e0b944bc42fd80d600cc12b89c5007b01d401e804300f60e4423c845885cb0064035892300660f4417285870f76289c0ed86bf05fa28f43c08a150bee1bcc00e836b0702268c115875528bd1eee00c801b00f24cdcb60838703e90b96035878105ca28523c0c25700d61e021e8c73d00650b9603582fd147a0074c1881bd11e1095e12b801900d6248c30b801d05fa24a446485fd0de6104c03a807b084a11d402091ff114a208442d842d0c7a08f41218d4310e1095e12b807500d6) (ReplayFast.packedGroup 6 0x259c54c4abb8d160b2c9ea9352953b09242a482589537038c6454a998102021c15c49b1a2b60ccc7f649a197ae2f445488b3b177a06f464c49478a5a46d2476c18302f1230e3a1836b074d1cfe52b837314e91286250873e8c1300ec01c80351cc90f56c0f81d086fb576c0e882af051d0d6e3a18609115e47ec1ad951306fa5e8454d437d8c1222bc8fd835b2a260df453b83670e861aa438b86a50a6e47eca8982bf0a0e2a64b4684e90d822a84b9b8a9686fb0d9c1c289be86b7251c30488b319661d0c354835b107e230c2c3946513610d6e47682db0e860d6c54e873686b718244d088b30f8e32cc16d874319822aec1ad922f17065bac1ea837d15ed2aee30488b3196626846608bb90e865e824d8d7a1177126863f789a091db4f9c47649a199622ef2476c8ed19622ee2476c6c50c12477c3a186a90bf64f02461c7430d520d6c476460991861fbc23889b10e861aa4304871d0c421464c2f872912961aec3878b87107e4f9c2c398df17f11826a8987f7108a1fbc3049721130a2fca304d513243a1d0c35485f513421b1c9e086092f422ff2304c6a90e86544c90e85f50d8e4f0430b923715762bdc30494a29343185c2fa95130fea216c434921d0e861aa44d086c9107e4f042c3863b053e2af491b838715ea4cdc8118af8957b161c5f88bfd2046166c60149a18bea544c3f988390fea4e4490e834b0e861aa46098b8b17e21b0455e8c030d8a31949e08afd17fa04b42cd89a098cb0b6c354862f0d8a4f045fe859b2ec5304e30b95130fe620e43a1923715762bd456b86c1157a606c57c4abd8a2a1f3255dc5f52a261fd442d929e93631d0c4d88cb11782271e1c6918093631fbcbe886210a32617c39489c7177a2fb435a86bb13622e1a54ec35b14b30dfc1ea48c39186251e6588a8691871fbc54e87430d520afc46183490e2e1c5491785ed04b2141c29b8a992e421444421985f128e2a8491b8a5891871fbc54e8abb11862a8255dd23714b25ff43fb88452e42261454c4ab98a3251824aec94f3082257255bc51118251f4612f87d0955b406c7fe82e11e2d2a960cc97b901852a36043808309c129f63108a6d8e525f444a586bb172129761e3885f106601aa52ac54907f2522a48ccb37057a2dca474cb7d057a2cfa39fca8506da298a250c37106de295212cc4a1151a0dfc12c44a184b20dac2508abd11d20e141c48a7d14ba1aec16294a506921d0c35493a71536314c39f8aac91d309642508abd11d21aec1c28a7c91d32aec34f825906d6128455e88e914fa0b1448c8aad0712297497388af0ea64f3c54d981908fa16fa474c38504b11f26350834d30990d7e83d911f05c23d32136d58b032d096612c8abb06be1f2455c944f04da23a453694cf249e514a474c4a1157a2ae430a8abb289e0c4cbb288a510b64bf4546886d14ba61d414c863c84db096455d84a1157a0d7c474836314da0c4c1368aa5253a1a0c9658c6515591f2612c8abb09422af41af87c906c60d6453695b5151a2974467c37112091f263a3895306bd09661b38259196a2a6a12cc35f09422af4aa58ab90c2a17cc4c28aad0a2645fc8f2866d0d6e210c42288cf156e216c4bf8223265218f412c8a5c86bf0d7c3e4874315751f2634f835f09422af453e86bb11d21d1c55c93f904da2ab4a078aa506de27ac546435f94fa128455e835f151a1f2455d869f19966132667c2cb03951f262508abd14fa1aec3f78ab90c2a4f244c287c886bf0d7c55684a1157a23a44f5930515490d7e2508abd14fa1aec1af93f915750d7e24084a1157a29f435d87ef06be2ae45368615057a1a9c289974a99970d34a0d8a6c8f932ab48bf8a9a89431cf4250923714b912862508a7d198e14a42938aa5155a1f24c0d8ab68f93076c9ba44a18d9e0e1c25081d3063a1a0c41f87c9043e0eaa250c6cf070e1cb43089337156e331c28697372c462a9455683dd3156105c2504cc7871a50fa513c421144d227e299889f0e1533062c49464996f607c0e5415d85ae05741a04cb58e864e9264ecc9d03e932c61ad8ca98e861aa438a85d719470dfcb484c9d84321b9a64cc415078e5494a3848ed91da54c23e4c6c30f924cdcc6786e6992f29ac1a78b3684db09b45474c91857e2772646c12903452c6630d86151631322612195aa881310241db83d2990f13fc079810c99070394c6a4c81a8a60bdc16581f498f7038cad74c738a720f7491448e5869a2392632c52502a6285246ac61711a93176074814a98b714fc355869893630b3c35489b12a61315e4bf851327e1314e4bf85132e9d28ce3a398c69457144c4bf87250e4e2114a3448c991924fdc9dd47b184265cca007c037025e03443a8400d8406004c3b980bd001a003c3d84a25827e57d250cc307022d283e07484a5022527de1b894788b8b086c17b44e98d7625fc42285130dea120427485c10b8a1ca495188ae93c31aac37348d183e6048446849d187fe58ea4dfc743074d11ae1ec846a92ff144c45a92f692cf0e241d34953870a0e9a4a5c61b315124e623195d32e52131a49bc2152dcd249ec4c82d291d7027405b48e1881a11ea46ac52f2e4a18da467c6f730591f6e06e9575079a11e23e9c02b039116f61858c688a9f1b6430642eb82ae0d241ac83630a9e16f446782eb11a916f601a80390bfe16f43e989388b7b)) (q (ReplayFast.packedGroup 6 0x31e663c8e1695b70dbc1b88ada9a8317442f0845285e31ab417886989a7f34fc6a08211040642ea6a0cd3f2152081c8764d3f840a084c10790ae9a7742f410190ee9a730b7c17190709a63532405b4d2f827a287a68bc27f12eb085c0fa42d586820d0c16a868b0bbe5bba16ad30105a9192ebc4864a801b097c006487d90fa4e544ba4d1183761cda333c5ff044a1bcc20b86250cce21c442188a5268219a4a1b46678ce6199caa44cf382360502678c883300d33b6202847a9223146431085fd069e08a4905870b0cda24444524ceb809e526c04c83bd93220ef40184ce58e764f4a671c6ad0a821b4ca8b4ce18d424c62073c22901cd336690e91df058a0dbca964ccb8d5a5d5a65bc5ff316132d6114834f2a5d32a6a1392e69947013c51b4c65835a0722617c213006e04c4a684133826604dc09c8f14984f036c20295f6982710346794bf984fe4c8a5f9c559249d2e46071959896ab544410c8c80968b18bcb544b4381065eba598c537057e1be435e96af19812c1e10c81b495f31354547851724092af627a819694b314e435e84d508fe1cfe1ee9369106e4a122e6c0270b991286250873e934306cc0fc4985a1320b8489d49539fc63c341708fd6907f0afc1628b308b8320fc5458a5b0b8229ea464c8c90a26145c55148c9956a143c55548c38d761adc35c8b9090f314ac0cd485f964e0b14599483386da0dc45c5473f8e7e2a52411cbcb0a1e2f523f7c0d501111f167a58f211e1e3cdc2de8f088e871564a90472b9c923a041708e68864b0d9c192471581aa0eaa31dc05100a60c6a2e6c02505b11706115952e88a30af435d974a88570f649f943d780a6086404443918242126a192c98506490d6e8ab83d722c90c963f783250e8648bc1ad8c290b9a1f1446186a90e2a17b42e78ca9179a544c3fa87c710b610ac61692370d860e441c38b071732186414f88732dd618ec0e9941f184d10ae3e28743245e0c941ad8ca90fde254c43c435b8b9a0c943e2835b08a2230c35487430e2a175c3f786a5037a1704651842a8b8306f4a8987f5196651c2215c6a90e2a17b491793a713420f1ca38885f101a208c4198883085210acc3385c117861b1c903932522ad17362e68743245e09643f783251562230c35487150bda173c3958c2f15691caec2f89191166134c42d97e90b0e162437286c5155d173619287430d521c542e7850d0e56146455a4325864a1aa43a187150bae47642e6483f8c2a188c52f45cd8d521d0c38a85cf245e20fc46485cd185e2f6a2e6c5cd11861f14a8987f7137f2114b9048c98b9a1f140de835b0d521d0c38a85ed193120fe4618c5306b51736461835b18a61d0c917825906b61aa438a85cf0b9a2af454a45cd8d521d0c38a85cf0fde17346178ac68b9b0d6c3e28743245e09643528af90c2e14dc20a86f7064a1aa438a85ed107e298c11597670b9a20c4411946e907f0e244df47c586b6114435487430e2a173c3e28a6b107e30bc539483f8fde114453788c30c2a20fc35a86c727721474534483f8e8648bc12c86a90a3e23223e2ccb1137e1fbc2288a5916b22d0c30a8743245e2d541ad86a90f8a20fc1c18587159a0a7ca8647c59686114452c8743245e2d543f788c30d521c542f685cf07122ca435d8b590c2a2cdc1148acd053e1f145ab86c525525b0c4594b4388a2296459b82290df21fbc5ac8743245e2d541ad8b5d246e2b3430c9220957b1b0c395850d119129661ad88c318a6114435487430e2a173c9178a59185e2d8252cc2f306b50f561e3842886b7114446187430d524e9c1ea835b16850f561ea845111861d0c35493a706b62af45a28a5916652d163548743274e1144461835b245e2d144a98b270d464cd21eac45111861aa43a187150b9e4e9c1ad8c2f16950c961ea814311860c94248c48118ad0c9619284510d521d0c9d387ef15f22dac2488b4a95f31aa43a187150b9e30ba248c3d5064a114435487430e2a173c9178143185e2d84b5896d910850f56192849109a6114446186a90e861c542f6922f274e1fbc5358b4316aa2d641ea891919622d7459b8229246e2b3459b86f90a6e0f1cb934919a40a617a1eac3250fde11445ac8a6b0e861aa40a187150bae173c286872b16ba18546518953166e58ac5944399835e073a192c32508a21d0c91783d507310c9628c832490f309645e68b9918520d2cbe74717857e24621ccc743073245c43a186a90e2e0e640b490a705ba0b8c7a443998e8606341d3432582861aa43a187150b9e30bc65888c30d521d0c9d3835b245e21e41cc834b0452544c3fa8cb3057e4ce41928c2c87332f6c1cc8bd495ef2ac461498df17a122fec1383c7117d2af622888c30d521d0c9d3835b14cd21e63a1922f04b21aa438a85ed274e2a8455a83c72d62105443c4abb8a26145c5a64a0196ba143c5a949678d461a9c5b044918d521d0c91787ef0dd21bb436283ad12ce4d0a228c6a90e861c542eb85d50b9e48bc38b87ef123a124417b94532a1e0bd4165942b27964d4c0b4810b02e613841d69267043e4d0c2288a011302035405344918e8648bc3f78abb2832042c1d6849126a61bb4363896709c112463a1922f0d522aec65b802f075a086c927891d130a1c542e885cf0fde1bec55e86db081e12442598450957b1d0c91783ad04361fbca1985b512cf) (q (ReplayFast.packedGroup 6 0x2a6c8104df1a02643a473b90f51f2237c4066903a9cff3b7c6e68e7ea0d7083c7455069a5524aac63350658b9e175c147505dabb64f9418e5059826a04a47ce503d8c7e3be488b8e9f228e413409a8dcc9c6f03240668e36a0770c1c7455007843638a6aed93e51d813696adc833f1ca935ae6b58641201e40747b99031060e401a66fccdf1c5237746458da4a00f40ec80e8f19208e0fd47ffc03727313ff6a7f863c9fe717bc2fa82589fa306dc0964fc99ec241427d1cfa323413eee4f086e106c618324f0c33713c25a8401683d29f5b3eb48264fb590f646fa7d7c20b040a418a6afc43d030118fe6af863e9f5b40f422f8ebc9ec33d847e34fa9825e04a47844fa587f20fd48c74f4b825e04d47a54fa388be3bca7cfcc650bd538f606480cd1c791c1e12c87072395003680c8ebf1f163de4006900c9f2705ac1d34f8f97122e94a038b949f0f27847c34f8ba04e3de4185900c9f0f11341e98337005a5a827c2ced32cbd3e060d18f7d8ed60e027bbc6c30e7a48c49118a8d0c6a0e34c2845b98d3e16e24d1c67f0d2a1a4c4d14d5f81a2357a6bfc129026a3e8a367c5cf2fc119063208d7e870f0e1c3674f6f8a1646ea794ce690b092256779910901963ca2367c8950d9d3d860948ea11b9a3bea7abc20f26253d3e192850a8fa73b4c10e87d29e9b03540214f458b0a560a7a1d58b02f516962d280889e730bb49f24f2f84863ffa794cfb9227243547798ef582563bd2792c3f523413c8e04d80b68f2f175c3cb4f1589ea142a788cf0302e63502053c41f014d3c1e91e89a105f535ee0ce819b018604f46bd4f038ba2178422744578ba2178422b4ccfa832333c17a4e338d2a1a4c7194f0181da5ef277ac30b001935ae0248d6a9dd7101cb534e8d807600d474643b7880e0edcb2f4e6d827a03d26f9ce6d1be6419410690ec9dcf087c3f74ee184361fba73ace7523723ee489c8ecb060e49b26e4c13524d536666cc8dc89dbb10041f54ed98a6e14e461e4ed5835a073a0f3c31b2bb618ec0f380888afb15f425b890c9b3f367c7c74ed39bda578c62d4ed1806e3b3609793129d970fe41fa918c9d8f3c647ff8fd119064072762c12f026a3d0a12dc23d04b60cf2759c317036607f2171ceb305c63d3c170907e9d8744f484d82e11ec13aee0908e2e9d733a9c78c4eb385c60b7c16e8f289d633ce487382e120d13abe2f885f52fd93ab6bf182589d5717c4a9f8e969d4f40741708ffe9d2f1a84c504e8b826a4c42171d0731e860b8c8904e6b809a012c0238eca9bf30d64aed8ded063614fc6fc4e45806e00ec01a8e449b6b36d47354d6b809a35aa705cf19206240747ff8f731fa2083c7054dc99b923c040958f149cfb0c04ab58e669ceb01340248fb29bc3083c6f04e6d9be637c26dac0d11b6939ae6da80cf1cb9390601b8039006a3902734c1b3062a0b6217fc2ff2e3e09626eccdd90416084c8514e679cce449c7d4830b2191399e7338f9b060a3e1a733c307061a42d2728c307061a42da723cfb9060e31a2444d37b111138fe2eb98829c7304a409a8f9a8d9f1b3c24d4e35841e080c8034e3381fe2632717c54326bd387e20594d69bb701246ed4ddf8092377a320c0d10c8135fe6bf86409c373134acc4d99825e366270bc12926ce068a705c307190537e6af186989be70844104820f1bd641da6e6c08d24c237343cd829f2b1137c66f58de89bdb0e640e785450d3137ae0ff95631a7d37a6105821320d5379e12082589bcb00ec9894de1841241da6efc04d00963e126edc04b008e3aaa6ecd075041a45226ebc61323d137563d181c29ba3014c10b8088928f251c8df4d4b8426352a473c13311cd286676e8ee714323ac26e4c131025e049c7b74dbf9b22363434c43239d5a3b647688ec31da60fe419147ef809e1fba00fc01f016d36e68e083f5234936d680880cd1ce918fe31f8eb9018e396a6d8cdb11cba031c75d4db1819a032471c4d9fa1ce0c1c8794d9ba21a354487f4d99826a04a47814d9781923bd2320d48d1da918fe06680c91c6916de32085b70c7d36562e985e508a936269cf869d2925361631796ee9aff032c75d4d7d8882577a307c60f11d50ff602a83fd011135ee01281229af3393c7be8c891ed535de7f98e971912426a6bac12f2bd535ae0238eae9abf032c0678e329abb009405b4d5781c604526a8c04d1ab903d607a81229a970fec9354d438c6a11e267bc1352f51326e1308dcc98e31e6cc6147898d56486237dc877056655b2342c6ff0df61a1468f8c9b1c2e14b47088e0b197605cc0b48401027e142c2708c7119ee109425184bd0702336c3b680e90f12566264dcd9f1a3e326c70b8e111a9605dc0b78d429a97040437f86fd0d2236fca0c82df1401350e63880cd0dfe384437d8cf71a86352caf94d43825e499264dcd1f0d0a385c25186ff0df614b47088e0b097a336c5c88cd70f0e0b7c9ae8dbf02ee05bc6388cf70a160334b0a4a019576280263cc049006e1d443c284e10946222a342ce111c2e350c342868f0dfe1bf455b84d1027a62dc63c8e1f1a3e37e46ab8d5f1ad6326c6b18d9f0426354264dc0c501a2033406480891afa31c464d82af2b1535ae09a8d9e9ac701349894d5f806e00d465d817318e1355e1fa8d518dc6386a6a5c4250a1531e66a184dd18f1350e3478685098e) (ReplayFast.packedGroup 6 0x36d48e0910f0422358c8d24127801a05bc006807902ea137c26e84a30c823de431a904929b2049c72d8fcf1e26222c3c3935d142a1b64af941279faa398c06782fd1cc63c8482b888b024e08443c3878b18f235449ae83f9208257ccb2290388c8301e431a86410f2e285606298c88f2f00340ba863509ba1904a6c879682271e643cd878526ba52dc08946418c820344887479789461e5c72982ed1cb11e5e3cb84a305da04a40d187990f0a222c78747978c6a3db47d48f810db310942384641a092128c7fa8fbf05db04a416cc0e91c3501e639e807883eb1e643cd878526ba07d41c08f6b11163c2a0face551c9e03c6074959880f300341ac839f06c605bc0bb8175146e1b7c36397ab00f2141424396d1256e149450a81590bd217742108eeb03365f0c018828d097a578c0fa4079801a0e7c0b783230e220d8c51b81771b6a05d436f84a30a1601e465d8d1f2ffe1e643c2888b19b60644342407986b21b1c26e807903365f0c25a8121097a03c434c95e30f2e116414682d903eb06cc1478e8d1b6a0bb42508c8b1d8a068c3cd879f26ba366c6bb829f1d96241c3b1407986460d646da86c70946064425884b7202e07d403c8db51cfa367c070864080f336646da8079201e3b1a0facd991bf2038436c81a30f321e743c2811303e933ae35b920a99d30dc448c4cdf9efa498251bc00d02de28da662c29f1529115e0e683bf29ae115c2384c9b890e4832645ce5d1e5e4042617c1af29ae029c23842d385a60c7a50ac5251429239e09788e697231bdcb8e48e98bee362241fc83f11d11c5e16d8716941f04dc5074a9b8be2601a3aac0470ea91e06105878084030804a594a19824e355a504c20f1bd1248e2938922801300e4004455f8c3a157a07ec0cd01f9278e3688a0893c31bfc4f14079993601e24dbcf2b048639224b9c9b700425a2a37ec635035d1b2e36584708bb7063c1d5400d801a25cc8dd41e58c6a535a0a6cf63227e4274079c8652ffd003600680f3293625cc00680f301a6013c26f84dd01121b8c36f86fd029a0e7c0cd8121096a12f408f839f0d8e562c1b183590bb6278471f8ceb03ca0a3a4f0c68501e1176e2ed828b1da608824b9c00d0c6a387a37ec00d029a18d425d84dd073e535c37186fd1fe11b667b9901c83eb3c147d98f9b185e3ef2078ce2f1f090036078814d24c60d9c0fa800d1edd07d600686d91c1e0e7c0fa870786c649d20fac6e30dbe0d8cb50854f01c2337a079c14d12e503c600686d9089a3654203958d0d8e3eec203958d0dbe0d8c2a7400d8c6a11c431a81af0db2128c20586c714320d8cb5080f301e200ac54d83ab071249d4716863529aa07d40e4800d09661b6a006c6e70d56278431f800d0e0e35fc93f44b38c7e33a46d68d91025612ca54dc14d146f18d40d78972943359d422b4973873e0c8a3bac6ab0b5e1b9a37ecfb922fa46e489c80e919151b660a6817a8c83366470581a30f321e6c3c2935d2b3235e2176c2ed20610c8e0cb84bb03390536191814d03120eaa259cc7f1a5a373465041f7a2963f1c0fb90e086470534191818507550c8e191814d02d6190425990508bcf537488d457d83460aa43cc820f0ede3a0c19f8ee2864718d4c64814d07560e240b381851b3206347168323018a1374a6b84a30afa00342bb84aa8afb03147e49020801b00347b083b7a1623e5c0fb90ee864705340b383b70d8e1b9c35586ad0d0218d4238842531920314a6a84dd29ae128c1d5818503a213448f0832309661dd2191cd992026068c3cc879b0f3e1e149ae83232c3e39345c88e4289673d8488c43b7829a06341d541af81ae63220a6c1af03121b6426f86e30dbe060c0b3818b009e05340b58151147a0d8c2be85e709661bf46da8d99076e3904146904315361e7473a8f888dfb36d46cc95db1a7e160c6ef90431be20bac7e28f252625179e6da83630d0a1a648218df11cfa41ac89c457d8c6a06bc02794d5146d06be0b38153035d0bb67aa8e87224e1eec84341af873e06ba146cdeb1be506be0d784b9097e067a0d7c6df09be1b8c26e828d02d6037c50c8051030e12d451e80890bce1bf4a1c857d12e606bc75982ed0441179e090818702a20d8c0d785db0bce0a4c7128d8320de37720d7c1511d7606ba50cc6e326f2128c1b18d990c8235ac0d18df10f323a543c28dcd143106be038814d029e28f40188699036606bc1104a9baffe068c09a8f46851b128c146850d2bc214a40c68a9a80f3385c03c8f9504263a2a64dd06b00f3068c70b879f1f323e8403c8f7a953718d437184713192031420594d709a636642128c9b15363f1473f81a3042241ac3ce87e7065e480c297884d10964b1c3a991df0c3e4bc49c68c388eeb3c7472f8ebd0eea3dd2146c6350816535c23894d5319203140a8839f0519326e73b8f911dae3cecb0f8cc511150a3636c86e30dbe067c9bc8121051a3eb48108c9b1dd21cf4837c4a1053e413e28c8511161d3ba6774845f22f11dd63ba888a851b0a349f493c524ee49cc367802f2cbd411e1fa9312a0771e64bff47758f0e1e2c9ae8775015f02bc14f833e9937451c74f91851df204d40468c9aa043445c76b845f22013dce8238f73191640c27e2d1491f8a461c107903a98bb024c62e4f89a30e53448bc4edf860e0c147c44a9b82ce3c747ba933d209e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158e2c385b30b4e263cc6d934f12be637c132444d864a30e46248ac917ce294430e8089082e5c843ba884526fe310a148d79905210ce65b58c4b17ca2b1c11482bf261651d2148c29106c6002c1a484d3089a0ce225cd8490967144c297445597c60dbc5d7444d8d8e1b9c1d5869b0d560dac1db944f088725b49cd43b7864a2da461a84e91c5a2eba19cc325186e2dac625897b158d0a461ac8363064a137c363800b06921b8422183b7043a1d0ca908f390392576c6328ca30c16166cb68802b12e61c3cb5085e508221774ae6817b18b60a441d5814308fa0dac19c8e2d0d6e1134a108b5917a22c2c38b96672cf511365f197f7158a494461a441f97c60dc458f43b788860d641b1832500160d241d5836b089a0edc2cd870f2f32107a19ccc4b17ca0ce4563441f888230ec29c841f186e312c5f28ac7082e5c842ff82290c3a4a3220fc36b25be3a848529119115e090c963972115610ede1df8587076e106c20f840911d21b2ca0891f317ad11363708c6d06d61b842c386c709ba002c1a4841f090e1b2c25b86ff28225b44a6b847901f639a43678f4488871b842c3842506b20d8c19284df0d8e13740058349088610d421e816f02ea05dc2828e4507560dac20f87750b365b342b18ca31e72576c632863f07ce39ac1c48633089a17ac6838ca5190a346468a8d0b1a0638d409883f10fa1113638786330bd611343478f4b110e36fc67e8c7f1bea0fc43e280fc889b2c845b58c4b17ca2b1c2ff967a883f0edc20d944f0e1622748ef8a2b15ee2d6220dcbe3187e2da4c6f8ac4876f2dac6208be531be2b1a18dc7ef2646558431943059d3241247b1913f0f764272005c367001507d60fa845485db587ca58833e8507013c7a641f7883e030a0fac41b2d9103fe6cc81f6807f121cbaa400b801603fc1d1803f03ea526c31a877b050612ec0c585250a163f1c828914b1ff643842d085bc850703fc01f81f500160e741d18283064e066a141c00b073a5f0c1b196a10746526c31a877b0e2a013c25a813d097a060c0bd850b2eaa056477580c31c8a26d41f7840f21b20bb410391c083eb03fc005839d07460c9c191403f80160e8c01f973701fe18d43bd831b0802101c30b800b05060e8c2518305097607d40bb91ba83eb1094226817503e90c16005839d07460a641a4929b227e46048df81a721b20c1428c8bb28637002c07f83a306360c9e0b791ba8637002c07f83a3073a00fc1b1831b097612e4005804f064e562c26f89b4864f002c1d18425064e04fc0ba8ee71f0d0c9e25181f59b3241240fa85a103450c6e02797c3033604f425e89b51dce1fbcac5821b03fe36e4b508e4105db46948248ec5009a1684989428382d605bc226403f850612ec212800b073a0e8c07f84a3007e065c6cc816b02de36c41db81a320a10a0e14182ec85fb1b3439742ed80160e740cf428381fe002c1d184bd1f6909e613c82830bd5069e2f892af13ad03fe31a975b00150036028811f031e266a005c00d02de002c07f81a70cfe174400696750dc6347400a8e19039a00ec34385e10d261a5417684bb096e565c71c8363051a4c4a176c7112e220886c44850a81ff00340b7822100161a5431a800d0d2605d407f82ec8443002c0d3839f0dc618d409e8363044206bc2ec85e30526535496b42218a7e15140e7822119460c8a176c40b0bc611e46179590834f003400581a702de017c2518cfb1a560bb467341a78016069c70e800d0c6a073401d967509460c9c0ba8471084a36347188d2b1986380c0688d731f4a04bc17e41a7801a05bc31a800d001655e420795b707ae14fc2ec983d02ea05dc6d58d691a9a33ec6618c7d034d053690b833e824f07ac18d40af86ce142a005c00d02ee00340b78127015e002c371863508e24122093c12700161b8c2ed80af024e00340ba805100161b8c26f840f0c6a11c406f8089043a18fc0a640af824e12f425d800b0dc612cc37e84b3024e12f400681750976002c37180ae8afb0ec41f883de815f18fc2128fb5087a3d2c2f380af054a0a842be40af9c8a327c0d193130f364d7440483f11dda02bc74744b38016049c0c784b290133fbcaf98e928fa7332caf147c5841e34ea259c6e30755049e006816f024d02be3cc879b0ede4d740574127824e002a1dbc7990f361e149ae83b72c3e044c75a43b79c96222c7294127801a05d40bb86e30c6a128c716836306b2049c2388808824f1b8437184df0d8e161c26984a3084a2024221843d024e12cc0cc850d09621f4c2b18ff311a9049e6cc840f01ae328c1eb821d024e0edc06887c503461e643cd878526ba222c7b695f31ca520266da8fbf20920bb47fa4797901e0f7a320c63529a9049e79090271ef240147c582e12dc901e6288883c801701e409384bb097a002c32086fda0aa410422f8ebe8c831bf482442fd809a1d7403487ff10321902005c63505fa11c431a84dd001a0bf4a6c8079024e12f425d800b035e179a005c175087a391425e84df00163a947b491ad233e04bc02683f12fa607fc15082a519460cf477f46d987024d74638400b887a05d4212816f001519061d894d307bd002e7228f4b042212f47d280d109be358c7d28fef1d26463c1c080fd0eda012c0058c9f1012434c6519707042a425a17ec079024e12f4006817502ee36e47b1812f006e) (ReplayFast.packedGroup 6 0x137436384df00ee19fc2e885e12b1a02bc11e874704c6128c00684bb00be35846918cdd1c2e0c2c6d1400d8e8e137403b958d0bb21a4c2e884df0d8e62dc18d8a3d002e197c22c95810efe0eac00684d0847b1d1c285822108de1134aba86e681ff13d422e40af815e01dc2f0803f8a4a00fa057c0771ae208f403b854100160d240aa870f0d6e186c05788f3148226e44fe40af80ee1a4c363853f0d1a19fc1b18ded039a00ec26e958d0bc217440058a3d015e12ec25b805f2b2e03fcc448221090633746a38d231b021b8c1cf8129041229547e240ff8d1a06bc22b94d702ea268a057c0770d261b1c29f868d0cfe0d8c6f6800b01fe02bc6a38e230a2651ec61440ff80ee28f426e958d0bc2178c2e885453112535c0d780fe86474cbcb17431b873a5a4c4cc4313a35653f487040ff814e066402884b5097a047c1de407786b201dc07f83a32e6d03fe189807709be137425183a3073a0adc4cc8dd100a25eac0b3816f01fd0c4e1928077074601dc18d852508ba137c36384dd00160d241ce89b52ae65cf425e812106461a7c275949d113a477c8c084a106264c7438795610fde3ed2189d54118ea0c4a275cbe516422b1c5d8822b0bfe0b14bc243239896107c28c9188863701dc26f84dd00160d2418d8c37186a2f44a4e869f309a22745ce91df243a27f44da989316160dc42b1431b80ee137c26e800b06920e7418d850d064629044da85da8647137c36384dd09d6050c19182830d56513c4a0431f924e0c7a18dc07709ba137c1ce9693136a1b1c00583492ae61444b9e8685097a16840a18323063617b44a085db9896107c2f345a18a221204a268845114e5274625841f18ad13ae24084ea8a631bd435b93cd26391166303846f016a116432f44cb89024c9cb9044b9a5921c2444e92fb07a7477c4564339807a1c3a189c519176101de03b823d8e7a5cda117cbb715162f344b48b36845b47f44fb41e78bee096203bc32506c60d6403b86e30e8e0e7c11e831309a608bc11e84df09ba002c5f18b69158a08b422a841f0242079c23896d7017e05ac191431386c60c9400584d316d6312c5638c070d4225a48ff94291882229444e882125f658dcb9093db077e30dc28687890baa00fa11ec34900160c4c11e8338876f134cbeb433997c62da4562822d08aa107cbcc94cd186a4d94387422daa264cbc45b97dc80ef0d641b183250d8e1374269822d06721984a7b85870dc20edc1d5836b07a60c941b1835929ee19842c3859f0dc2137436383b707560dac03b8349293a22748ef921d25be14c439b407791561b1c1a484b900ee132c54f4077845201dc3008ab880ef2fec5a485fb00ed12e65df96ff17b10f4e1a483d30c7e12e455098d304b1132eb7f82588973259c2ff82290cba254433b8b4b09962d821e9cc092dfe310a1dbd4f70cfa19841ac83630c0e197c2ee988908120f4c7168e2e86730ce41db8483801608f41ac8363064a0d245f18b69158a301424185190d1d120e19284b8876f0ce41ac8363064a002c5b58c4b17ca2b1c6038969285208a462091ff113a0c9462586f308265b3c9f0870e86730ce41a483b7293a120c44e456394565f7c5584483a3be120a298c5192921120e28c937325ed0ede00583392f320d641b183b686730d641b1832500160d24189cc4b158e0ce4a3a8143113a4beca7c8291ae4230da116c563045a08f6269822f869225b4a4e422d852251042b186f5052211c433e835906c60c9436384dd09a601fc06280d701b616840e897290c1208f454f88f9152629c412c83c70c42104c28c96ff304e0c4c910881f10362084116822f101a20bc412885128e201ac24c84610a620834097810309060fd4943423d8bb65ca430486f506b20d8c192823d045219a45a48b5f0c424882334d729064a0d243348bfb0a324dcc347c6210c0208a4a899461265e19b49d04669837a3cc419289cd04e614649b985fb0d8e01dc4a586e118025f340dd84b7007d08f637a8bbf167a2f6431081bd078e4884833823d1cc9176eb94835906c60c941a480af0a32134caf285db16922d6c9dd8b5e8bb708a415f85db17f630ac629933906d6050c19145db8d4e08a42518537037a290c80090a117ea12ec2408f7f1622385a2b1c29108e219f41b183250d8e13741a4847300fe16842ed8563154209649cf92b3304d158e1b1834928ea229441085631696609c5b0456386c60d642b1863f97822cfc54a896917b5176e5b68ac9181201fc2d088bf1885168601986ab0ab63ce4a014563845217fc9b98950876f0c941db84b99c5a1152148c4df0d8e1374148846f2f321132259c5a72c92263a226c607265a0d641b183250692134c61d844d0ac612e4c1588770c2212cc2d085db14b6233c53545db996e413c6758b088b432a2c39b851919d512e62c385a7131e12cc4fa89451452238a259c513096612e442586690cca4fea2b1d32d064a14642b188770b420c9437386ab26e6179c6158b5b1862280c4ff85db1565179e4df897e8bb709cc4a545a1864a2a4c1328bd315e2022420b97210eea210cc3d8bd88ac7169c4c78a1d11f62814132974d0c42105c62f444d8c0e4cb41ac836306924dcc226856310ee1684373869b0d56176c2ff8229127625444528b6717222d722edc25914c65e7c53945a197aa2a5428885ff1281)) (q (ReplayFast.packedGroup 6 0xd72393c6c1058a223a116c371045a224238dc9f70ac747f42b141b38366327218fd693063d032e0658ef48cb317542ee86588e2f1ab4a0c87118d161b9a37ec6810d121b9a169c63b05a51b7601b94151261031e71e80c71d7d1b5e0e683bf1a811b461078211224501f6042807c8d9f195c67646859eba44e416f91608b57251c82445a98b5616a4044465f8412083c4bc95db20e508d600280070295029e11a80a68c7f01340238eee8c670b1ca0c460f888a1a1421d458581ba195447044f7ad76009cb3144f58dfe13ccae085ea813b192404e443181b223aa183c0cd019238ea03dc07b110a0c1c0e683bf0cfe174438d8dc5147a05f40bf843125a2263408484f70a56388a218d49b0a560b2a183ca2d00f50b2e0ce8199070a3c02156c1530a550a7635082bf086101ee192807a80fb01f423c424585be57ea058c21329a101ee03d80b10b0a11bc122865f02f90916058807b02fa6344780423d81920b7cc2b40b180f605fc2c2846f01b602c404c8aa4816301ec2c28198813b194427a407b813a08f421285850bc611bc03d80b1209a470c09b824502ca0ab40c19261053a3be2122c1810882183a058d35b119205441a7956f104501ee23785e3084a18cc0b282ad0da20b2c1228ab700f603748268fc3228e033418380b11d16092410982052142471c86f840d0c7e576a122c5e3084a1b3c1228ab7209a470c09b80b08da30ab42d083a100f61b3c12288c901624132319c46f03021104319463f821626f4044821b0c1108f60a8858508de1c4415685e30b42027411e818903062744165863f048a56c4367d117222214b4809463f919241348e18fc3235203342538aab15120dbc70b423d8b0a11bc388818101de178c2d0809d047a0614780813b074a195c4de94db2e1218fa365d59f034508f615685a1033e0e8403d823d048a2adc88b42ad9d3e3a6c2968e5e847b08f4464904d228e445c81e82ac8cbf3c0409d9275137a5c22058d653016118ce55b860fa386466c24b8f668b0b027429544f7a6b613dc500834d1045158e1b8882889ef55bc9ad834d1401106e930876b2b550b2e397918484f3107423840b58fb611c204ec32504f246ec367815302fe05f48b0846f13821bfc04e987507120ac415780b50dba1b5c92f841b083a4834059848d00620b2c30585ad2ba226d409d81968597483434b847d083a161c14c850d1036102432f82cb089e168c2f684f70c2e18e4440887f0ea6477c27f87e10e4d13fe461872089ef1c3c38b860f2639106ea4d96bb032e108c09d8c8701121b442d6965a816b540c2b1920d2936065a04ec15304f21b3c0bf817d08de14348b089c109ee0dac1c2809d241a02d4a818587083616b42cd85af0112042c95386fd116622bc434885b09fe165436585f5300d13fe38784ff2fca17fc3e8441b8b0e4834344847d083a102422796ab0bda106c368810b16aa579c2c286330e2e1c9cc0688a50fc11c9e6218c250e4e375c624471798962b1c1a78be48c671bf4459885b300e183e4578753116621a438787e109ff408c610441ba54e1f3c20d97e5115e4bda27bd58b032e0e9406c8563043e0ae204ec15304f246ec367817f02fa11bc286916113820dac30784ff0b0e1b5c2cd809d09ee289c95386fd116620ac42d8717103d027631985870dfe1dd4368855501391dd631986ff190e4a9c03e86fd11d622cc2f6882b10b6601c40f44ff8c1e054c0bf86ff2a0613fc2ea85dd0f1223ac04096a68c1f09e42378193070a46ec1d0836b02a605fcac586cf0a1a45844e0860f2a06161c3ba8b5511291dd695387752d7a50a420d47758eea1f3ec62985e8eeb1dd497b460f84f211bc0c9838523760e840a9817f2b161b3c0be89c10dfe13fc2ee860f010201fc92588250dba1b5c2da925f144e1f3a412c4ff0bba46ec37f96f528ba07ec44a481f8e1e207c4128ce1069a2ef2412cb4711362d3a40fcc051136308240dcc87122655da404ca9106a22cea3e8ca6f11ca2a423e7cf2928b9126e364849a8f8b1ab4a8b4775916222bc41787530fc2301461093b3187d09e6367877502a64834247817f016612340188447016a05f420e86ff0f8a0eb41d3827915322d0c165810c8f8b05fc05a920d0d121a0460986ea85970b2c08582f7043602223bac6cf08e11cbe8c1852d20651c9e26a8c248e2f3abcbf447158272352a388c0db1e451bf658c87268d9f1b3c3a391ba8d9f1d1c36741e78bfe079a368c2f72a1e1a5c51384fe813b17ac04e988e8d9f1bb4329c6530caa0eb2366c6210e411b2e5308a8319522b0233bc34d069e299a334c6152f2613c232fd453249e479a327c6f91921191e0a984fe8c7f0204042810d135501ee82c807b1ee91826b7a82f68bc7459c815852d22d511be82191b70a5a46ba236c46f08da02222edc085295d06b60d685d98436510a106c20d14a9168682891c50a5a47222b1d2750d5a49c478044f581b623aa275c4d5236112ce4bf884509e112862d884b2877b191c1de448396464d8c5f340df88de037a22cc6d13121115e57e8833178111361bf819a877b193c2f542ad8f9e0ab218dc5ff045210c2131c0d1019a39e211ec23d2026033c72f423d81a2033473b40af826a3d2203bc40b2c7500fe207840b0cc1005e0e683f907e23802006c32500ee178401f80af105a) (q (ReplayFast.packedGroup 6 0x359a0aac015013e49d407f810902e605540e5c0dd0cae63220aac0ff093a356453594a1013e04243719227146a017c17f86d71539005617f87bb01fe027c08482ff002a0f442228a3d02f1005607f82ff039a0efc00a8f03138900560e683bf0bc21744135845301fe31ac17f8caf0d2a0bec084873d016614140e5898d01c2047c0aa8abb0a56349465e80152bf509ae192809f02121b8c0e683bf1c3203fc63582ff195e1a1c34986950a8a150c33f850b02be5c4470a837b039a00ec68e8d9d1a8a00541058dc8841331ac17b41cb816605b4719410981fe1a1c33f86e71926387200fc0d9003d03fe17f869501fe09ac104941905ee07341df853f0a8a4b4408481cb00e22632104c53f0a8a073c27282ff04d6027c371820884d70bfc04f81cd077e1a542e8854504d61394371828d05ee510c3a394d4851b027c27286e305fe03fc13584450a7e15140e7828d153a150493a856f06ea1dfcacb456f8efe005a2a0c4e50e8e0bfc07f867f281603fc135844505fe027c27285450a7e073c65781790a0a134c1d2873d06d605542a0852f123221345ac91d516d1150634386930a1a2804c5b8a3c84d703fc17f81cd077e1a541358f11283109ae29f8545039e19fc17f80ff0a8232bca05826a8a8307341df8f1084d7027c27286e3051a0bfc1d2873d06d605542a081cd077e3864135803b1a3a37246ce45418a7e15044ab89490582253a104c1cd077e14fc6e28d811c4e351c2b78de681ff13941048e0f09ca03fc104c74708e103fe192809f09ca1b8c0e683bf05fe17842e8854501fe05a40b9850b0412510c95b8a8c84131a5433f86930d0e5c4470a81cd077e3864135803b05ee082454e9275146a565c98940ff813e139417f81cd077e1b8c34a9419051a386413586cb09ba03fc68e865b0d1903fe28582ff10d603fc0bc468d84d6073401d85410a86526c1f3868c8d97198c435949b1a3a196c365486b8a8a150c285815f02f11eee51e817c89cb0bfc1d64375802a28d45a342ff85fe15042a1809f001a4c340e6803b1a4637f400a804d07e20dd43718da317ba389a1bace2b05ff05d4343867f09ca0bfc649893e85ff05dc55c85410a86027c272800d261a0dd43718017081607341df853f0a8a5be414681cf05fe196c270813d2b2e2d1a1bac09f001a1a1c33f86e706ea600443543758d0e19fc373809f09ca0034b4c817702de102c2f0869306ea268cbaa8ab71a9234946d38cbd0f7631da4d1c0770a0a14aa435c53f0a822a34c6644e590d61a1c33f84e5127f0e8c373486b839a0efc0bb826b09ca15042a1809f001a4c3429f85452df20a340e782ff10d601346fb486b8cb61b5e0e683bf1c323792365c5410a864c340e6803b0d1b2c64989465b825e04d465544e5813e1b8c70e43758d0e1a342708663027a268a050c00d09c1027e1ba80a116221b5c04f40a19612383a04fcb111c1e2bdc1ba867f0d0e1ba40e6803b0d2a196c59b86cb127e324c04f808303fe086410e8ab905ee49d408680a114d6038443589fb0ec61e2c5a38cc909ca34825a3cde503990dee58c837b1a791b2e59b8af706ea14fc2a2826b1b7a2d1c63793d51a3a33d46a2808f04921b2a5a3c1730cb52cde0ba865b96220dd4b4c81cd197233d46a284971b42572ca73865a953b073429f8a9c9573005468280cf18b11b5e1928e091e2a05b436b49fb93f60732104cab931ae082469a4af795ee34cc6904b19809a011c64a4a9d99fe343c62c8a9d1a512c461ba8b09ab36535449f48b7a6aa22dc9b8409f888a027a57bc139026e342255cd8d71ad929ae025804919992956039806d08f5290e1218008946f3404664805f039a00ecacb875f0f6663941004a35946a34240958cc8946b04a409a8cd0945b55b4bcd48e191c2308a50ec6453085285609581351ef12846356868b058e53ba501c3ff13ff1114ac049fb87e20fdc6fd49f78daa0c824e6d24907cd26fe63292a503a126e608d8196818f38f40638e629357331457942718c4609c24cdcfc721c2452c88c80cb1df525ee2bb957c92f3394476f8f9c92e71a5c2664941a2be25048b1492f925e131a4b6c0d72485239e0908385033d11264b691b307f2464221cc449087249ba0e0c243038104ce473813312e507f60fe81fb004e01fc061488596f222145d849518daa25420fbc1f708a525ce80f8131026a3c6a4b6c3f707f6465a4aac4df09ba02222d2c59b0f11168e2d185a492a30484a43929c928f34e479382dd1e81251610e81c8928314b48144927aa4208743058f9e90974c7438743d38a66213442592c707a51f2e35e87ca92274a642dd8cf091f708a437c96ce91e7481498e464b8c96637a191c37106465ff2474c29f034d23865538b01184232dc5e343cd8d5616b41e641a186fe068241ecbd5107a2e82334c4850cd10fa601783e891ab1af43608bac919f1b041c748c9ac861bb2325c36b0c9514c629c8530916f4d6424140f5833e03d40ce488586e2221244ac47f0df20afc3539494910b0dbc56f483d90c22c3a419c47f0c9d20961b990688e031a2c3744289946a0e4c38082891421208e20b928d3065207e45888af2e9225520d0c163034227ea40dc6a304dd0b962f982e48abf0f742af47db8c560acc3e8c7472bd91d9e23f87668eeb1b14355951e877b10d41de472f86fe) (ReplayFast.packedGroup 6 0x443a0ecc1d91fc20ebc0ec8fe1075606147cb911902d23cfc07190f12032032412290ee875f05bc88c42d98f2657a20ecd01903b23e5c0948143017206641d580c905b20e340d1852b0f32138c3c88c5c85b307647cb90190252032425182d883b340640ec813521dd07660ec911902e639ec0ba927505b60eac0c9911b01da04ec1b590191b22363c6c590ef29e61f0c3cd845f06024d7488281232b56130426282f110f90c46177853e83b340640648f3f1aea406479f80c92ffe16a43128f3f203204bc0a196e303b23e5c07280930172362c3cc879b0f224d740a4814b09020c441b5819d0a1a443caf09837184e4d0473d884307025e54ad5431181263cfc07287990f22052c20b85a9029208ac3cd935d0c4a07647cb90191b1e362c87c81932236117c88791052232280c73d83812b561804945951283b33cfc0729019025e00dc0a185a90126032402380b91b16043c0cb836b075e1e643cd879f0f0a1e443be80f107d2052431286c1112a0b140ec822b12620c421d7cf3f20320324bff41d9894607540ec87630e9e0fbc1ed83af07ca44124fac52d222924a618583e88b534064494876f0f3253cc877444ba1de04d40d143e98252523a09cc40312f615dc1f440fd875603f488a81391fc2063480c81138a5a446a07ec1391fc203f473d816b075903f607e90ef151a12f47cb812b01fa2a3425e8f970946406488780cd00fe021c930964b022504e680c85a9084a43bc09a813919be39ea09cc13921de112c7cb89f51e7e2a34251800d143a335a225c13901fa12f454641398b5210948779115027228d473d844b223128d666f90188897112c0b998368b5301fc0438a3481fb4064887808700e201fc04181ff21de441407e805f1cf6033401a804d08f628dc88e85a9147a0fcc1f891152e5243f251ec0cd006a2dda51bd0ef026a01340ff9046946b11cc887405f80be446207ed119203228d473d8035084a441402690ef03fe04d4066910f087a43f41f880fd1fc205a47668f3e946b11148874a2782ca3f82252c4a51fc2062c88d4a1d85be43c2508c40d07ad2806a5480ac93f7598425a853e93eb05c41d649bf8a5a44da4d1cea31cc614b474e494b93ea27e4c3e894a84a7094c7af849723611cb60068bce8c6318c439648958126038c3cc879b0ede1e143c8877d2b72222c0a481070d8222524cfc0e9061a04423e1c08d019a498491c879b0f3a18949ae87e72c3e02ac1948413044a180410287c2931b18bc93449579d9e0c2c75a494f869a0d3c52948e9842e23a24a4c949192e0d441a68a8a92932f4c559834b16b51efe2ff93b50f7e093a49fc051133d249e7bb942c92471b1c32d468f86e21a3a482c0c908cd23ae2438a27256d21b626a937a8e67050c2484667864a2fbc4938b410cce2ed43998bf111d624145f685f12c4e21b4452889d15ea216c8ef851915364c742c3893e920b199c5da873317e223ac5f78927168256d4b328af503ce21b2399cbef120a249c5a08667176a5404452885b0e665d845f686170c7a48dc57a829f152d1cce5a08b7f0e6648dc57a49058bfe2a5a399c36d1209199e5f7892716821a840a8837f06b25a3c97e834326021a2c5bf8a970bbe2bd42ff835112922fc4491873317d21434333494986e61aecba8493fa99a2faa493c92717e20d8c1c6873d074d249e5f783630d3e2a5c2ff9437114a22749c891df124e2bd4a0e9875176a0a64475834f0452093c0db9452924f32dc9738bb52aca2dfa475c8eb16fd2176b338cd910b923ae475832517dd23ae34f8c75152d1d9e29c86bd0ece408a474d51119012356653833e887f185c9694433887e10cc2a048c986c618ca435c189074d219e25c8bd08f974a443e547f182d206623e9c15103391f16a67893728a51eee341831c86eb0dd45e04781aed6066a3bfc34b0d1d0a760a1829c889b0544226835906fe1cbcb8d47019e02506236ec359310d1b6e30c88e88daf23241d6455f8d7a157a00ac01529c11b3e00a8a1c8d9700544df4699802a28421dec01507791a5600a892688630054218460f802a183a27ac01509e90bc600a82f0813b005404e4693802a1f12346c0150fa51a1e00a8d308cff00546654669802a2fe232ec01511d5183600a860c8a9f00542a7465b802a5b4232bc015264517ae00a95d081f7005407d45e1802a583a2e8c0152ab115be00a94ec8877005421d456d802a1b6a2a2c0152991150e00a925e8a8300542f5453f802a1a62272c5ff0bfa2a8224ec7f130bd0ec61d883de88a71994bd84387805200bc210898686fb61943c041d783ae15b21bdc6830e010dd6c698bda86d31474334429d869a0a72191c62306450bfe209846485f7037436742f98d722352146c5d506d109ae76a837c841b00e410642098d4a2cc20e6c20f05f1072e068906a82ab1cf41c340e78bfe039a098c20b1905042635e886681ff01b40398478813f04c436e405f82ee0eb200bc34f0cb9005607f869505fe082407f809f02121b8c00a805304d601540288a352942017c00b826b146a342451b8cfe80bf015400b81cd00760114028805f2625005607f82ff0d2a082404f810901fe072c07f810902aa005404f94a10dc607341df8e19007649d402f8d2319ba3764920415581fe0bfc34a820902a909ae1358213040e354a135cda9040a)))) (q (q (ReplayFast.packedGroup 6 0x7244af8a23037a42920aac02300da01cc23985052f3203ae4f8806f8cc64cca011c253089e01bc01181550a1a013c09583032092365c09481a30f321dbc3c2827523020e141c480eb061644fa075c12903461e643c28c691c2e04444c5896512121ae4075871a84eb0c3414a95dc82ab01540278fb48047094c01189c706060a5c316805100e209d44d3892506da05544be4275852e0dac16086c3287a1434316892128b6588c48b827512350b0616084a104560db430c85f106d6516c3619623099613c428385390999141e316805100e205544bb44f18c5a0144038815512e113363798822899718b4028807102aa25aa250c36b0c5a1cdca1e850d0a4e516c4cb827513250b06160832513590b0614b862d00a201c4192892d06da05544c1429786d61b0c318426986e20a5a011c25300de013c0958023230209a41608895064a24b2227c0511f7d0b06011825300de013c0958055230209a47da850d0582225448b87c50606246cbd5890f082e1214466814309e2211c422932f114e22ea160d4cb00de013c095918104d222543e283030a3624d496688cc852f0c0c4d6402384a60154027887b105a008c1c4825300de01540dd838531c101be02990d88047094c02a804f1f6a1c7412980232792132c38e806f0a4a0dac97b82c1115d01be295850500dd008e02a81bb0e3a0dac129805125ee22bc963802309961814aa586a90e32515c46e85070a561b1c00684cd0dca11f42c382972e9a26ea14bd3611295008e129871d0e063dbc1b580550376008c03983cf0ab60a5a160c7530d3e4754a1b88e2852f143429282c1052e27944e1940714250b064f889d5280e288a14bd31d058222d496789de80df01bc03680730c0e1074c0c844f0d021a2427084a10dd509d61ee861d082e60cca8d884284a71cf412982750e8e160c3ad82970a4a224c4f842978eb6094c13a87470e06143414b475b84ea1d1c12985830a1a1d6c335985f06d61f160a997aa8eb70c0c286866b0c2a17c4027805130be1c841b586bb032e050c3ad897111a6146a2c1c73d1492143402a80530f9a1c3c43e86c50b0624942cd86e3142e1a742fb92cb13fa235c3e289e912fa1ae41b994488f9b2924286931d116222bc41c92c70f9a1494ba689fc8f9b292435b850d0f9a27a2456c99712e2589448d489580a6013cbbd47f1a8924fe42ff88e28f8b054c3e2451b941a265c1b8891a89d70154028868b12e509d619284eb0e7a29041298a5100a6146c2958a050d8e11dc03c86bb09a6260c13a86971d81146e528852515f227b2275c2530e8a1cec265ca5100aa06ec51886b70a1a0c844f684770a4a2812190d31d116220e43f54297852e2922181c37f02a25eaa14bca5111de2832129c253071a5a4a129c253052e146c251806f00e613aa14bc32504a60a5c18189f10a2224fc269869f129a132c5768a23077e237a181c32504a60a5c18180552c8e27a40dd93f90d6e2792181c253064a0a5c28f805500a6014449f92c90dc61b1cb2c98b708fa1a5c8f783210d761adc4bb429794a20c0cb90847713da1b1c42286bb316e25fc14b89828607294428f8417009e01449ce8485115e4b1c27881430331094e192825311b62812129c06f00aa013c039869f0db2094c50685190606276c275c4e109d50c0e02a805300a224fc36386e3316e59648de847d0d2e27e44fb8531112a25c486883032269094e01180730a0a0f3c22e82530a3214544f8425380e601bc2708055009e01443f88252852f0dac14b489580a615a486b487d8d8a36123e2c3852f551f0e9ec870a8bfb17f4c08474f8a224d0239cc60b0f111b667d191b6830305fcbe381808ceb0d8ca294097812e052a336d8090e1116a635682cd0a7d12a65f18b6906962b12252c6a70ce90cf630b888c84cf17f431086f30a324ea4452889d104220ac8ef91f5111a4bdc390833d04ce19b4bbf444b94ca0d3c5974409841e084c31c43af908622cc456424586c61f120eec58709a62f3a053c0b3014d076620087388317156420482f082573b8c02980511d6a255c0ec81dd0256062c754412b83ba0764029805112ae3b3c1028eb5025609140b28ebf1d6e531407841dd804201c416d81dd03923b22122cebf03b2014c02889571d6a38f470b41dd85c20b747548ee502ea3bea0ecc0551de2014475a84a71dee01cc03794ba831751fc50c4113801a488a07ec8b902f1017e80c81d91db603f488a805f02263f8202fc1d91db6443c80c805f1cf603340ee935d01fa44541228f97025203a41c0842513a2441462695ce8227062c08941dd848a3e5c80c878703ba0ebc44580f1144e3cfa1d7c787075e43e41228f9708960c3485881dd01fa44540ec8edb1b22129c882958b050e0a2c887854513a1112e07e9115203209147cb812903b23b6c1f484a5022d0ebe07e9115048a3e5c0ec8edb203206240ca8fe1141e446a0eed0191cf603343cd844a81fb443c80c82451f2e076476d80fd194604fc79f90ef01c6077487c801d0f0e1e143be87992b5e630c8788e7b02ee44620eecf3f03b23b6c80c8189032a3f8488d911903ba274421284450db239ea0eec1d91db6035c1228f9701fa4414254888b19ae1e3416d82e10f6641b4aed81c92162009c0d294ad03b9091680c81d91db6064488d89f503b23b6c07e813d1946) (ReplayFast.packedGroup 6 0x9be5d982bd0902151c4b385370dee4dbc2c4876510ae5194564425d828a2cfc9878ad314e608945b585ef0a6e240c4219720828b05145b5832514e608a42f783310a8e259c29b92a716da4e6c44e81478dee105c21f41458902151c4b385370dee0afc0a38ac7188e291c2fd834b04520c94625939b145231844a18017028a229445183c504261d949c887d7061261fc7ff82e8828f0cc42a38967015a109419292a70bde12040a395191591051ec298229037a17bc15f88570f6e1f54919873528ca61fc1748a4f0b1e1644082814683c717bc9cd88a30fae22949c882bf037a08a45148943002e61fc174858f0b2212620d4c325149d05161a69232815b09bc27586a50a6e1bdc1cc848105e6274c4e78aa1178217ec0de82bf069608a420a82e71a9e61fc1288211028e0cec05681050eda0ba448587af0fb21f540a28cb3243a1d942a8951307821d340d4830f04ba078a173d391114a47fc277414784520d2c15f81bd0bf6120435287610eda051c20c82510f721edc3eb864f243a0b9ca89849986123ffa0f1c56703c5106619d80ac828f08a41a582bf037a17ec352890b18aa051c056441589020fec1fc849886770d2c047841906750e662758399196210540de85f919311056b1c8ac8873313ac2a38aa1037a32c4604835106b232c4271850b21020e64b47426f84de1052277c325181110562758325181228a4550426f89d61a9420a826e89d70bcc5a5433b890208a415f833b0fee211427743618d520d84a0544cf853e2092266c6b70a322f12265c89b241214ba236d4250e6d0b961928af10d3e0b9444e84fa85cb0b942758ae70d8e132c2368ae889974bec267974d15e50b9626684cf15e62b2c35382e515de13ac57386210a32132c572979915d212044a6845115d6599456a44cb85ca2bbc2fe83bf078e156c57542e589d62b9c36384cf15e613c4574850915965fe4bcc815315e22b9495b861f0996177428c88a50d6e0b92284c4f115d213ac57385078d8e11b2278c4cd099e591c57944eb899e2bcc1928af109d62bbc34f84f109f750dc52b44f18a2e1ae4451889d1072477c0b0931d07b23442267c4f115d25c8442288a709f6133c57744fb89e22ba46728aeb05e62b9439d966d2e42210441c85112e6a14a400c8ae70fd61cda278c5272cda2bbcc098ae709d70c944498af0899f612c266c32515e1132e34f851906c913262b18386896711fc29c86bd0e7d128633d962889331a8c9d5849881f7150c07d817889175c84ad196b688f74a544bf42e585ca1cda022c045203911e62a1810c88db054c186445d869e08a43df4459824251aa131c263202a033c730444f856e09d21e5c13d05290e1e311986e86cf0d2c116432185325fca189c2c50669008601085a8861b0084475430380420e1a166c0210b450b06010895480f7008403d4297804211b214ac02112b5010e01080428083008402042758042263a134c0211435099601083ca84a7008435941d7804227aa0e3c02113cd057e01089e0825700840e34109804213ea07fc021059903ae01089c0811300840af4073804226f2038c021091501be01089b480db00844cc405580422642029c021130d00c6010803080a30084044404f8c1e15142374045937e44ea011c6151ff900860108071008a03fc027805100e2011401180eb064227e2028c071009e0114192802301d6008438e8051146214acb49836b02110146027974700e1013e0228325004603ac01080710e3a013c02889e513da276c98e885302865fd2022c02100da008c03984730a0a11e43a3806f064a008c075802100e201b402a8053008a013c0288073117a27944f6861b0d6e11e423987470a0a1464095869f263a4ff40aa853321c23f1c8d588b309b61364064856910d2385c0eb93128043008422e826504a6015402880210992134c0388023140a144c07588f314610996010845d004201c402780510606239c0cc969302860dac1c488ad0a262672129c02300da01cc13a4021804601b403984790042054c038802104a609a40a1850d031a22540a8829504ca0dbc1b8863b121109960298265121e13ac1b984cf12c90a5603892f7115e4b1c8fd82952576265a14ac89500e2493414a882911990a5602982bb0ce2133ca1088ac84d3050c286807102a606340a88a05112a26b420b892d04d21fe4259402180e2008c036804f00a201cc0cb852506d60e241c2847904a600842f38a048043008c036807308f2015401084590a4a143403882950d761a7c3f8429592e2148c4bb42538e8a094a13ac6a906ce4c5ca05847a84a7008c9e486a906ce4c5c52a4155a40a1c8207fc5170a26276a075c06d00aa01cc075407180e21d1c07f40eb837611e2038c02300da01cc038882d08f101c613a80eb02aa28340388a5104a609d414a802300da01cc2d38478852b01540299659062628e213ac2970582257c0388a51004601b4039847b149210f42f887e1114a09d442d9445052a161cc028a38858301c4528802300da01cc3508275052a28e414b847b149210f4bd885f10c26229442d86370b0e1ce214bc07104ea055401182970a1610f439c42978b4e09d214ac05500a603fc2cc858081ff03fc011427582aa28340388a5104a7288cc2a940c80e3008c036807300e214242394071804201c435887131202)) (q (ReplayFast.packedGroup 6 0x1a41eb8d9301963552034c53d0a72036c63180691aaa097c46a81de80d3036c631800f19a609bc2bb96051dba00bc251960712f60c0412a814d022d018640588050ffe1ecc3b7879b1a1a01841f7806700c60fdc1fc83f11b8236ec6e58db700d235bcbff8cad0116035c06d8c8f18c60cfc12a825f1aaa5814017897a8117003c669853d0a7204fc1eb8d932ea63552034c06107f2372caba8dba80c334344028785001e334c0348dc100c232b409f810705ce022c6aa8cef1252364a083cd0d0ffe1e6c0078c8d19a5018668687ff0f365ffc68688010f06202c3d4800f19a6018406880cd1ade318c6dd81071b260b6c6e181c3088a13dc69b406980d2125c65640d3894e15f2045c0cd02ca318a034c03b100a2004686806919de05a46e140698f0a003c669804904de14f429d80f101d2283c25184a702221d246e38db70602022c049808f191e318c06980c3032a36bc4cf8d5504fe49546b78dcb01a2084403440bd9aaa364c1008d36801f02f46d9803b0a7a14ec6868157195a003c6e38191030e323c67780470192024c07287492075003e0078d0d03c2313c2968dc11b9e04f42f08122801f055c6568d0d017a36cc0f0853b0a7214dc251811f0316371c2968dbb1b82373cab48db7009a0fc41d88811101e1ffc1e4842507a21b8c6b78dcb0422003a0c5c157195a02f46d984bb04b9055e68680bd1b66078429c8f010946055c6e384bb0322064c0c384c31b82323c6d78cef1b6e0fdc06480930762200c3b995b9149a577412a8d6f1aaa23a493a415783c23c0425180ed1a1a02f46d9803b04de313c29c852d1b7637046e78dc32ad2598425a8db724ea1b8c0b9804d07e20ec46c982f118c6203c1448a09019a1d4205ecdbb1a1a02f46e0813d03c2313c0ab832b0245055e0c582fb1ade034405e8dc103c214e425f8dcf1b8610f437197290dbe372c36893df02ae0bca0c5c0bd1b8212f447e40bd880a0c5c05e8037006a32b4631813b01b6014205ec0bd1b960fec17d8d6f042234341c98360817b343417d8d6f03c2313c1be80bd1aaa06c46db818b0726080e1078d928317313c29c80370072055c1018cad1a6e15d4017818b2ca90e4e02680d103c209bc29d85390ec61d443cf880f07be128c78097ff1959080e01c80351a6e35f463141b1876615cc2a981b0817b080c05e437d86fa34320d8d6070aee06c4b398540862f0bec6b78d0d00fe020c0ff83171b9628446aa80bd06fb0fcc1b0cdb7076652e41b0431781a209bc6c983171026576205ec0d104de02f4647819106c314b46e340bd809614f429c825f03be1e843d787510ee6000405e432b8bc2373a17dcdbb1b86373c21e82fa851304f41e5807303fe086c6e582891a6d0c3e9ee8db6851300e429c853705120bcc3d3881684bb125c6e041e184ba37041958cad03c2125c6d941e19b260c3c6aa8205060214f429c81e10f5a1e8c1958cad038634dc319825d1b821ed442483170e86372a0e1c53d0a6e0b840e1432b84ba37046c983010a7a14e41878d55040a07843da8849062e372c627832b1b6649d419dd4530d92062a195c3010a7a14e41878d5503c21e84025825d1b8209bc01d83f70ea2370c0b98d0d019a318a18bc5390a6e084c1fd8592861f364c12e8dc1060209bc29c8537061e372c10983fb0b2621243f6832c861f04841878d9306320c5c1808c4f0a7a14dc195853f0d26155c93a8d37195a0b841be81c286570c6418b8c4f0d020cec1958db7080623c219dcdbb018a0464508432b84ba37041f9804d061e364c137853d0a6e0cac6d98bf328a634dc93a8039195a1d741708dd4865709746e0804d060209bcade87e9092e0cac6898cac861f364c18b820b041e34dc6b7905f027601cc6dd425d824204f412e42f3897a36dc026826f05120fd4b0942e781a236ec6b7821705290a2629d8539094612f46db83f507bd097612e84e084df343409a8d9284bb102c6dd425b8c4214642334227914a22cc2299308844b051442141478a4a54f20a2c4130c2e17cc410882b10b621c4216888d04b65ada056cce3299a474c22c83bb2bf9006e00d80ad302e6154a0684170036120405685370dee2db43a788431082211c65987d7265e2b242fd946525b6161c591814517660e3c0a381510511051e5b682bd15924a9c5f385030612544a0a2d4cd18922e4411492fd17cd025644e92fb0e9d006e0a28095003608941ac8145012a006c0a3822593562f920a3c29906fe0e9200dc25d028e06f42fd8095028a151c4b3822706a247fc45288a327221f5c6a7824d0446172c11280a900360b940a1931515c60af4174810106b205e2113c325028e025459183250a6e17ec6258619044a024637b8090828f051454a809514c62b1c12e8481015a1bdc1b081511592612c45288a306b25dbc1bf886929d62a141a1815d2cf2233c2ef82391586278c5554095864a09740a2826f17ca02545f385ef254e0bca04acbe717ca17bc4d989af0a8e259c29b8a95254e06f48ff8a2918c2228c44e85870b120f043eb8737299a20fc1748103028e0254113983484df09bc12e931f02860c3c1738ac6861f050c2fb835105e7105c00d42e7a39e2114453984a84df08cc12e8c4b240209bc6248ac92e4218bc30b8417108632cc41594650b0e5bdc1ec846108ca143405c83930fa5) (q (ReplayFast.packedGroup 6 0x1bb413a963501c2064c37840e1856a0adc16087470dda19f4159962d0b620dec1f38e05005200bc367968f0475034e1c28747074e0d8c15a82b3056e034c13a859f0232126a06dcc43003630e2069c3250e8e518c1d39665056a0adcc5e86ed0dfa1a6c250803b027a003450f81bb056a04f414a81d3056e287c26983a706920acc069850d030e14aca0880db01c2079c9cd88a5104221a40788107304e199a083c621058503c6c1386673156300a070c0e11812501c61240e1869221d40708b49177e08b457d40e18a6e0d2420985f901e20384bed88bf14c103c69eb8bc881c308ac1b8946081b7096406d8bd917f62d7c58a868f1885036e0f3939b113a110c76c8bdb17fa5e5c58b40d3ab7e06740b786d88197034c38180cb06a20d3453a40d395062dec1a58b2e819f0b045e740cb88962c9205ec85b2d6d026e03982950dd902665698b2306a2298a03bc2cd0dda12f4b2c403792f200da03ac94706bd00ee33d87ba806f432c4bc8fab061644a200ec6c7001a1ba2009d165002645a400e801322d200dc7a9973b092e309c8b6843d06b648bc78a8178803b45c4296902e8027459401b840b002600744ff8178803b004c01b817c802740bc00e912500ea3e9c01b8f5301c657ec646938f00261e643c295ad06020c2ca8890c4806f40bc01d916d02e63a148b49165006e033401a80751f4e04a402491250dda3d5caba90f0807745b4817801d027e01d47d38129009201dc2708a2507de103c8ab917300765de48924077a05e01d47d381691fce03a403b813f03b24574269850d0252128c07887870f1605cc9ae8793102a3a1404783812b561e540a484250c02138c114850b245e5ca48ab857d172260ba03bd02f00ea3e9c8b8852d22ca45b48b4840b02d204fc2708fe70946586407881731dca1e1c74280d726ba0e042129440803b033400e8e8480eb01dc817807522e214b48b291690117102c09e84e080ef022c817807522e20484296916522da45a420589ff00ee23b4772408b827640bc03a91710a5a45948b488b90816053402083ac80ef01d48b8845f2c16457203ac193074d01a60688f56806f0fdc1fd83f300d2455c8b9915d087a118cb198585292e11c200ec0c91dca526c0648ee5013203448789165018a374c21b8447006d004e0809125026a374c16d938f0026454400e87850f32323493080c501a20324742916521e23b9404d828504f61a1a009c255026a576c862830b040a004c3ce8c8d01920624772406987e60fdc8ae83b322ad019e10e85592c7e530a030c0490a7a14ec62e80932e6100de2f580c2801f003c6698069195a038c03b8dc100ce01d43c3853b0a7a003c6698069195a038c01b80490e9601846d98dbb080a309c631808d1b86323c21e963a80ef01a46dd808b191e02f40308db31abe01da045c53b0a7a003c6698069195a038c01b8049017a318c046874b0f0e1dc43a4808b1b6e09bc44595ad067e0f6c18082550eaa07546aa95111a6e082c6c9408b80c236cc0458dba817b01846d98c271b7501a60308db31b761014065813f00d2318c22080db2bae0142034c0611b66032c09f8dbb080a003c669826f0a6e033c0348d6f01ba01cc14a8dd1043602f46c98dcb1aaa34dc3d687b307ea0c2c3d1878d1b6e571447e82db09460434070811480d3033c0308db31b7601a46e583f51b6e022eb1e8dc280d3034c065813f00c236cc6dd84050a7a14dc083877700d20144045821d0f5a34dc3d181c0820f033c031800f19a634340838799191901a606580d31b7601a46db80d7191e01846d9813f080a313c19f845f04aa098412f8dc71b5e3554512814d0dc612c42b686e1062a06ca083cdbb00c236cc20280d301961ecc04580d7191e023401b800f19a60124627853d0a761dbc3a4833f01c2095412f96a11aaa0cec5aa40cf81a6032c01b80611b6636ec0078cd3009209bc29d8539020e203c3d080bd1ade033c3af8807022e372c0348db707be128c512411781a614e429b8592817b032c09f80611b6636ec202800f19a614e406e82951ba2086c05e410781a600dc0078cd3009209bc3a880cd1a19034e065813f1b7607fc14a82031add032e6dd80611b66003c6698dc100ce370cb1e8db707e6034c40c8d0d0f1e03c40834037806e00d40658cac80cf01846d9800f00ce334a069c53b0a72129c1ef40678946129c18740619b76019c6e08dc3092e32b40078cd30a7205a467780e901a601846db40d3ab9e537c069406180c2019c6e08497195a14ec29b83f7079210946e18d0d001e334c0b48cef01d200ec024826f0a7a27441ff8a03191e11cc6318e37012603743a587491ade1dc43ae876911520a6c19f40679a1a364c6e1853b0a6e01840ab8c63022e10941e483f11b6e0fe46e58dbb086a03340338cad001e334c0718c4f318657ec3cd82db05c20f0c69b8695191e190c4b64117819a36ec0338cad0076045c1f88db713a2323c1e18c7082af36ec20589fe822f003c669804904de3d5c0ab8d6e80cf364c686853b0a6e01840338dcb07f20f24212803b022e35bc6dd815787a2373a0a6c6c709c1019e09f803b00ce36ec0398d6f1b26343408bc20f001e334c0689240820f05a467740cb98c605cc6e1406780ce0fc46dd8db700d301a464780d71826373a034c13f00e635bc207800f19a6) (ReplayFast.packedGroup 6 0x300220cc325139110561928a9e88170c945304403864a2aca1f8c32515510f7e1928a9287af0c9456043d3864a2b121e7c32518550f2e1928bfa87930c945af43c5864a305a07dc32517b102de05b80fa87871bfc2468e2e87832af40cf43b18a2a2f2a1ccc3250a3230921c9c2d12dd10df61be8267864a2a141c98a79073229ec541869f04cd0e66192839915022a142898a8323aa502441388af0d6e28ac53f871f03760f6420b846087330c94542964715050e4e9828a8486fb20b41be8a8084cf0c9454182672f3229da1bec32515061a7c449972d14f20d84c098a7a86c35ec4452885b105617c42889549243e19cc481435fada622ca1add011221614b48834357809a012425743459dce182219dc4a511050cae3648087010616bc375872d09c10c5e3e598aa862b11fc35181d88623145452c430f951e22d4289886c86130dcc27443078d6e330482d930885f70dbcb2091fd10dd07be15f85c6829f5f2ca9581ef1395029e0a780c1014d0a6e28f829a85f317c438288a70eae229442d85152d6e601c576853304220fec26b97d285e70b1c36983832d8d0b9e363830c85ab1b5432d412b923a04aa0d6c21b2b9a1abc04e85d10ca211040d642ad8caa542a076c0ed05590b2e3568310855b27ec780429b972222cc98e41c383861c02146cb730a262df2137c26f174e1cf41378ba7071a5cdc99b8b8f17460a342938b9909aa0d12146c26f198e2e9a137c325174a0a3414d8b750d3e0ab41378b82855b14649d4979d113a2e3c8ef92f706d6075a14dc29b17061a7c144429b84de0a365cc81e725950a26488826684df59acbcc850d171e188435c84d502a909b626d84d9262505360a685172931097e09f807a84bb1adc47b423b8c6a01f2116c5490b2d083635697090dd61b14783420385a25dd2100cc37003631020ffc6c5247907de0369466830f01bc1d2414d961e143c5824117823a00c208ac66718122e2457d842f1801024e04981372471041e1b782c50d762172078c2bf094903863a3806d1c59034e0f397430e1501b6416806d0c0e041c07880e10e8e0acc33e8117073a05bc28280d30dda191429586570339034e159806d020e045c1ce80f102de141407082b701a614ac6bd406d8e8e0ad403685db013501b60a6810701e21d1c15a811500da113c37684070ab607440c381770609061e083811682cf1a0c38841158e8e0ad4078814d020e045c0bb81150c060744182411581e21d1c06982b5064a041c08b8177073a0d641a4850b02a604940a680e1056619f4aa781fb05d6059c0a0819b032e045428684f30172571cae084f50ab61b3c30881d1030e077c0f3869f2736229444e882b23be13fc4468456830f377c8c58ecb255a061c98980cd1d0d061e80d90091e2e2ab45228f7082cf1d1caa78107022e0e74069832501e20d641a4850b02a60384159867d021e04f437685870b4e191432b819d0a1a44fc8c0818702ce077e45b848282cf079c34f939b114a228c44e8cb31072477c0b3418786120be44618b9682cf1b3422b92dd25de30620a6c10701e205d408b410786c61d1c15a814d020e1bb4085844e820f1d1c06982b501e2061c7a782b301c223a44f9814d02020d5c3568325027e2894227855b0dce041c35a950f0a1a06dc26983a706d6077c310816683bf077c0fb8259174e30648fb8bda83ef1bcc34e81e117162f046018667058a12ca0f0ca5d28e1077e6048c25280e310a0ecc6f90e4d0756a1182d4815b0b1c05641c38d221a620e0c6c709be021408d84888367147c1e941b18902207a0c5c6df0a9d059e1d3836b0e5222bc3a9818b02ce3e3a0c5c1e70fc1061e0708747056e0ad40788117029a0acc303850502d2042c0b9852b059601b4227809b03ee101c3764117822e03c4070852b0a0a1d1c15b82b3030e510436b41878e8e004c078874701a6038408b852b09e60e9c0c9850d06fe0dac33e82b3064a0a6495380cb0d76061c376913f1f7e161c2d386cf0616088c90a82e5129e2b4453098df1629061e3a383a706fe0c94065816789a61aec1b592050e49055e4ab8ee2822f03c40708325022e055c285810782a6041a0abc0f10e8e03842828ab7237d045e06980e10e8e0adc15a80f10566045c1d3837f06d619f431a83250ca60a5420586510c9227fc1e59441024a0a3432b85410d9610f40cc82770286376c2828ab702ce40b48b7915521060c1c10641178dae16aa083c7470cfa0adc08386ed0dfa1404a208658820f0acc15b86450c9a195c32e82cb02f103c63a3832501e2041c1d3836b02ae060408b817d02860dfcbdf801302cf4a9c2488948822f0adc09f96a1022e35720abc747020e0e9c15b82b501e20384356814d027e2894036844f0136287c08b855b0dce543cb2d817f10d6063436c414d999e169c38b410781e2038406982b7020e053409e81171aba048a0a6c7470566041c1ce8f9304d9045e30382b50e8e01b404d84072d5655fa083c0f101c2034c083817b1cda0e7415982ad2e79045604283cf2e5200bcb318032820f03c43a382b5027e026c8dd40f18e8e1bb432a91ba81c30ad415b82c10e8e1bb413a80e1074e03c40b38cf281e31d1c07082b7056a0b0415986ed0c9a09d4322867d0cae26e2070c2b7056a0b043a386ed04ea038408d86ee81c30adc15a82c10e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c7438793e117ae06f483c9005049a1ec40668e8a85071a8414c828305620424387931d115e1d4c38442838ca60dc452f91ff00fa227414a8b12835f0d64015850d035e01dc1d1829906920d8c1418b7906fa2cb48ff807d113a09bc14ad1df27c2212a141c6bb05062a4459d85ff23fe1a84452954d2722170c30d8d4f0e1e4f845eb428385f61f2453741af89d60d241ac83d305f6129a084c6c9299a18a4c228863059903d61d1810927c206bc1b1828300ee00ac28683a305320d2407a8575096611c4114864b1a9e161c3de86ed033f1d5c269852e81eb01dc0cf829901ea2204b5b407d8d3a01f2141c36300ee06bc0cf83a302124f8414c834906b22a5427d8b3f17b606f407a853f0f7e22042e1863c835f01dc1d1810927c20a641b184bb18821a741ac8ac7188e11745f2410980ee0e8c14c81090e1e12ec1b18b6b0d420d645638be523fe117415f88a3188e1aac00e970b1845042603b8109033f17c42fa84b282130a64b5b807711062204406883901ea13d408484f50aea12cc660836308e1042603b802b0a1a0e8c355801d0fd613fa07ac7533171022e00686ec80fb06f422e407780da0e8cb9b839d266e48dc5a18a9900ee087c2da82b90d56044c3ee407789c21bb2015c3a3073a009417e966d0e620e6cb9e80f516860354c124025873a00942d6802b073a00940cd819f074605bc0d791ba80570e74012819b074601f2012c07707460094015807d82de168201dd02720961c5482b402b81160c9a012c07707460e740ce8025027a16ac03e82b30c9219446f18656804b0e740ce80d500ee0e8c01d81231e0200ac0128d17050601dc1d1808707de026c2d5840f080e0a541d18053021217540bb85d9060900ee1ce819d00da00ec168877b293d0a0e31980c280770e740ce806d07460a0c2ea85e50bba19a401d4283873a067406a83a30b7a374401dc03b050516f61ce819d00ee0e8c04383ef153209fc0608053052b2adc8a6905521c60a5409a804b040a05dc75180352fdd0a562d0829523750a0e76086c90b7a0a0a316c11b033501de036839d0cb605bc0ce80d50336046c1d1877b0d8e003403b862d0b55196e1d185a100da5d6c8dd45ad85665cf207ad7372cda0e6c5a180f48afb0fc4544834d14d10d2e2a183f10696119218dc34f063510b637a86b9279a2a3a19fc5190f9d0986114865a84af104c452889d104220ac42d91df2c6e10b419e82572ff64bdc98e8261067e1de42be45558356166c2d68555030e4b622dec37b081e059a21ed5bb087a0c0c7a741819e9e060224ec49d3095106e963875326061d3a1d9c179088a05f2116c2490835083e1fc822c825f470c82680d11ece04bc7fc820f07e60fdc1fd91b72352466c8e393dd01ae0eccb0290df0b7a3f0c0d1811b10ca579c850420fa09a03447b3812f1ff2083c02590df0346615c43282db2bb64282107c20f209a03447688f668cd700a48ed46638cea493c32ec2c71d810c5629b83148b4b16949ee93f28cb70dbcb8092888cb320ec0b041ddafae0774c034655aa7e4ea2329c8e5115e0d34a48932b23f1134628985170a4511ae09086d511ce11ac268405f873a0e7c02f464f8c320a7c2fa92af23fd19361b192130ce9191611583710c461c8a31dc14510a118ce03783aa8c5b0eac37686e9081a4bca30ec587297d14fe350869d167114a629f93e50ac110fe21f8bbd0c3a03845b7443f887e14a45e0862d0c632314333462d887e1a7c2948bc12f62229c3ab889d25f618745b7974d176e0edcbaf461f8a260d9230ec52917821aec21f8a870bfe14a45e086210a325f9c390460f8e8e4cb22fec66b2aa514a62948bb725ea17f45de4529887e14a433384850e9e211445385fd177a3394a068bb88a5314a42fe966d177917f639e85fd176e48dc172860f2e6e249a307c43f1666181635083608bfb1b0cc27414faf865f140a745fb859e2e84162925b09350b5e7809419038604f4b7a42cf86c64bf4a2981b709362f541c283a50d3e0a6422e8ab4847308dcaaa83430682177c11c82d7059e278a2fcc2cf068110be379942e864b0df425983f1085e0f5a08ac3250229036e19280da81330c9404c40cb864a032a254c325095117de19289488be70c9447041df864a077a110c3250441107e192841e88ab0c9422a45eb864a3aba2f0c3251d59176e19292a68b970c94b3445c7864a61da2d4c3253051168e19296bc8b330c944554597864a21d22c9c32518751616192936c8b070c949b74581864a28ba2bbc325147515d61928c428ae70c945254569864a24aa2b3c3251755158e1928b7a8ab30c945cf4557864a2e522a9c325161915461928b1a8a9f0c945684549864a2c0a2a1c325179114f61928b3c8a770c944d44527864a2f4a291c3251821147e1928c308a370c945b4450f864a2b82285c325176514261928b228a030c9460e44ff864a309227dc32517cd13d61928c4889e30c9461044eb864a2eba26bc325187d130e1928b1e89770c9462544b3864a2b22258c32511f112be19288f4894f0c945f1449b864a30e224cc325186912461928c4489130c9451f4483864a2cba238c32516d911961928b5088c70c945ad4459864a29c222bc32516c9114e1928c04889f0c9457d444b864a2fd2223c3251711110e1928b48887f0c945df4437864a) (ReplayFast.packedGroup 6 0x1c65f84d3005602b4012802905160a1c12a805900b60aa4aed89b7009e526a003c02b015a028c0c780290306015c02c804d000e3fb48bd9857049a0b6c0d189b123521e6c9ae95db212a05dc6448e90800f134c05680a3000a00a40c1808127ba495400381230106083402b80592bb6068c13d879b092e1df489895cb2121001e05680a3004a0304269808100ae00a49ee80c3000e00b407c83ed2bfe15ec01095fb008a125c17095db212102060518183005202b40c78025000a02fc269802b010a020405240c3892e37ba052c27f0749021609791468103028c08d8081000e015c02c805b010a01441ff83e1247a2614afd408584aa08540bb82a92bf6125c39582432121020693481e907f900ae05680a3031e009413f8005050e01348818d872c16444c01584c1098a0e940408f3d092e445c87d84392bf1020616592748057582c8898f0127ba3cf424b90fa8053028c002804d207e02b4012827f202a09540c7818300ae017402d8029010a020c316924524aa159482980a5000a028c0148083009a40fc0568085031e060c3169245004a0a1c69383e50772494c09d827f0516095431a904507161514305924f035d00a6026903f015a009413f9015017e09548228a1107fe414c02882150a96400c81b80290c6a25b2014c05700b60aac24f820e800b009405680a3009a04840f98005207e59748224005814602b4012827f03e60484002965d0602015c02d80291d1643aa014c0c32275001600280a3031e02b401281ed023a0c04060828b050e060c0268dff1fda45eca4d843b0a8a0994927824d026205c44d840058146060c0c78025060202b401481f304aa00ac7f180051d0100ae180805700b63a2a002c00500ae0164025804d24c21e643cd87910f564d7411a8379070202acaa8860125961602014c05700b60202012c0a3004a060c0c7958b005202b40fe890d2a22001402b805903461e6c9ae802b1cae3fa47eb80ab036a090c11b8d171fbd00ae02b805903461e6c9ae87990f22001c0028149066206d47449089045a32248a7802b21ed0096014958b0146060c0568059009a048401295c7126e56fc7f68e91212a440c930876b1911009605183010052063c02b805b004a0206745912a804b02b40f580a306320c04014818f030601340128fed049a26c41b1905d24ea04c2012c029004a035c04080a302420464270830100ae016c7458044804b028c056802503d604640148d2f00a20ffc022835b01870c040e54025824204e40c7890d03d6562c0c180d51a5e009407e92708053028c056804d207e047c06a80c30052009c68b81212bfe411208fc0a3015a013481f818f206a562c7309015023e12aca88890d2006090c46588ff06e60df208fc0a3202a02b4026903f031e40d4ac58e6102420e949ee81392b8e0d242bc81eb121a07c41ac811f0ad2245449988cb0d7218841238282823f405408f88ff04860a7c8018a47249e180ca21411fa02a0dc446c8243053e400c4d287d1249d02b6025900b009602b4ac58e71009a4344051805700b2060c7ee81a30f364d741c0842513a2435a056c04d009643446b280a300ae060c7ee900b023e073c16d98571e663c04056965d21ad073e026804b21a2047c9ee80a3031e433480581831fba093419990c3005642b40e782852c161b4c76e42858096433c05190db0e0e125c79941cf8096095405181831fba063c866900b049a0ccc861805700b2068c85c811f0f361df402690d100b60aa40e795fd005e0a144a29060850b090cae58e7102e23cca0e7d0d72f92597208fc0a30096046c80581831fba073c037811f066209320e7c04b009a43441ff90d6823f028c026804b21a213042628121023e063c866900b03063f7412a8d6500b642b4142828f04620a54738824d19aa0ccc12190c320c21a3433f8c5b039d0a5602580a3031e433480581831fba093419990df02ee430a142c04b0146402c0c18fdd017e18ac1428e712936437c22290d6850b013402590d100b249843cd935d0702109492b90d684f7001c02b89531e1a57ec7e941319fda44d47ac8131212909ce36085b8849b015c02c82d924b906d648381b512c60dc44c441b5920e0dcc1b689b2835f015c02c805d1cc2405422d8a432005042602683f3262614ca07ac37f0e8e01b41d440b38aea12cc0de847080ef15d42598471117e13ba00ec06d0039010e36a8390803b00ac28683a3073a0a6407a81090c2a0d641b181af0086003400e86ed06f61aac2c3929d1fe6319c43f91df0e421aec137837d0ac6192c2414043873a0e8c015807701ea04241b181af06b20d2428682990a56010c2f580b30b0e008c33886bb0d72165c2a183230b8d02ce30a8c67110621fc40691df0e421ae42cb846507e24f84a3283c48087054c37f98190a0a107434086970d12123c24696350dfa2a34911860d081e0ae4021817b10c602cc0cb80310ef609ec14286cb036906be1a489d70be2185414c92ae821303d4015850d035e09341d19463094e15dc24486f5073a0d241b183d30a360afc19184c305620424248931d116209cc26b86ab003a1294278424d874603d40d7946300ee00ac286839d06920d8c803824d167629bc2ff8cb7159e0ac40848b630d6e186c141c69f2a990936a31830105320a0c54891ff114a2274659939123be)) (q (ReplayFast.packedGroup 6 0x188c27886b9005a13ac92c810f09e24ad423f84d50a2e4b9201cd23709764c1427840358a0a4cfa016c035097600b439e9472806b00b4987802d02a213c401a84990a3a121437a86c10602130c31183730e5222c41bf872f06b25a3c28d82bb13ba135c0ea84a5092100d6016802586fe0d6401283a4805b00ac25d84f10d82145c253836f0e4a22c441c802d0fd61242016c8b11072145c25386c106020c540b0842b09ad00ae39e838d001100a67af8f5b0a5a3c62012c01302ba01b4b7e81632b8208cc97681971686048a010c6b90aad00560a9975d2f7e097c6434013870a0e841ce8013030a008400a821b071201b435782b902f203f40bf8f01097e12d493a830d0dce0bc47a780670ba61794aad40218026064c1d08185002a0e7401080250b5649d40bc83b309ed009600983a1073a5064a188f008043004c0c983a1030a0e241bf8015073a1a44345869701ee578c1788179004a16aa009c029074200ac0168f8d040a012c7bc80211ca6033401a8389142a005410d839d0026068cbf7879b0f3a0fbc9ae877d00723ad4b0f84251f7e590c7e680b107f23edca558fb080733de40c487ef032a3db47e589311e1204fc2968fc0805b0e24016801480570e2400a802b005b0e14a88402b805200ac102821307120e8401d402b80560e241d08029142a005410d839d002600b415c80c501ba0104646879d0fce00e4194404186020c2ca8890d8805b00ac024838900420e840148a15002a086c1ce8013056e00b4180830b2a2239cc01a80cd191a5fbc3cd83ef0efa014463d8f37027e43741fd803ba1b2590c872402d805600841d08029142a00b4063983f073a0e84009803985b60dfc01c402d802a00a41ce83a100260624016832905b6598ca758039870a032a016c7e30fce1e143ce83e924c23962015c3890742412400a821b01ba01b415c402187120082012d6430359008600a806d00550056014839d0742004c0168d2d200a0b74105805700c601940208e6300b23c841c28015009e3de4071808129d1005601683a1073a00a402b806300ca010473180d900ba004c80282dd007234b4825803b07ee0fcc824903920825734b218025002a2634010404f80520e741d0802d00b2015c03180650082398c1f78d2d027a0614037804f209101661c2802d07420e74014805700c601940208e631a5a01cc02c80819f1609f4041904880b30e841ce801300b20dfc0654059805a0e8402c4073805a0e841ce802900ae018c03280411cc6036402e83ef0026401416e80391e0204ec028821f20ae00ec1fa84bd20810106802820b00260b7402087e5065d016e31a86ae80af00b41d0839d00ae0bd402cc10b00b601cc8244057870a00a41ce83a1002600b480282dd071a0a6402c845914e6299402b806d14de18542f898a3084e22ca02cc05900520e741d08013005a401416e838d08e2120c35d824b05320dfc1c4853d0a9e5d1431188b300da216c31e84a880b300b41d09005073a004c11f838d06d60a641a7805906fe0e242ed80cb05ca4b9c45987c7017609c202cc39d0742004c1a7802d200a0924731802905ba082c1bf893d20a205b40b98fd5013e3c82016c39d07420164014802d0416004c16e8cf680b302041408189018a0e140c7819500b225d40138aa480b302040c78189019a00a4016839d0742004c16e80851ca639cc72c830b00b102166ad808181920e14014839d0742004c01682dd018e365c650838901063b3c0408eb502ae2914a638ea90f1a05941f48eb68107573410b82770ba21aba040c3a1030a0e24650839d009e05cc77d405b873a0e84a87833680b324a4a63878c809f0ecc0be809d15325362020c7a326ba0b741249247015500b61c28389005a2a641d09573213900b6014839d0742004c15b82b5008206140c78193005901061bf83a100b2418c014839d00260e347c1830b01960b6c17a804103120634027405984fa0e8403682170572037484e40578026401416e83530ffa1e9402b9483034a499c806405785ba082c0df402d9d9200b4853813b08be014484e83ff212d013e09a80131f063b2485380c9191a1e743f3804f1f5e418c1858e170652148416d85ca809f03bc64096a102d21682020c1351f5e3e0c7ec906306165314494402d9fb23b2411e8f2c80530e84813838507120e74009806d00523a0c066802d0346049409b8f4b1afe45147808185097e03f4020913e805b409c74180cd0f364d740168249168641e410d809b227d00b6ad480ab1fca02340c48ee28057086c3574029874244fc06c806d319203641d082ad0dd900962ef85d7088210c2010c43324ad00261d5801d074d001e2af89132045001605680a300ae01340c1818f004a0014014800700120b6c0108f010056582c26084c51c420b2c052402b804a028c002804d00ae060c01480ad031e001c00482db00421ab46ff91a701da0bbc05240218042582c7f698571eb100867fb98571ec9002600380ad01460014014805700b2068caed80090042582c84f8f6510ca450a010c04d1eb242544329134801349d405140078146001c93a8363004a028c056818f0149001e05680a3031e009400280c1009a001c65f8f5900421ab4004923d035615ec2b78031077619fc052400985b600ac012825500ae016402e8f2b001209041b18f508043) (q (ReplayFast.packedGroup 6 0x298c17297b50a1104c61b5838d06fe04c409c84b30bea0524283848b0bf5052627f84d50bea145444496b682632a5427d85f5026104ee259829f0a1104e62f88131ad6e165444040f589265f5a007c0f5001d01b6036800e80af015c007412f83ee003a070c0e1001d04963ed800e82470ef4007411f8c6a09e206fc0df001d04769a2800e82330a5c007410f945a003a01fc03f001d041e31a95d481fb18d4c6440f98c6a11d207bc6fb001d03be31a8b4281db18d454c40e98c6a170205ac6350169038ea7b800e809f013c00740dd8a9a003a00cc019001d0366be6800e806700cc00740d784ea003a06ac1bb001d0336c15800e8197071c00740c9a92e003a063d62d001d03162ad800e818727cc00740c18cfa003a058c877001d02b631a92428157169c00740a58b3e003a051c747001d027e321800e813b189c007409b8c0e003a04cc603001d02362d9800e810b16c400740838c6a0ae2040c661001d01f67a789c480cf019c1ac80f480cf0dfcb89837f25fa5a3c1ac82bb00e605441bf8343044600ac007807d0472019c2848ad301322c3c58e85f10d424bfcc50406786fe05441a182230472003c033840b0aa615442fa829a80cf1a7c00785f106fe019c30f8acd14b60d444f740678d761adc033407d829a01f4040850915c602641398b0481030204287854f0d7606c49784081a7f2231435d8ad880fb2c3c2a988c515fd01ce0eb802480cf4bf40a8823915b90196288841b25f1018e355832a80c303a403040598bf2075202bc06d0c1d013e0368a32800b001431f404b8cca078a01cc37509f500d61178526805b145426540178daa306a007c02b005a1a7c00780170a2e1ae49fe8ba8802f013c00b804b006a14940d08038809f00d4283804b806a005c016800f0096624c164804f069e2ac4016800f0d3e4cd4133404f805a1a7c5e88b7909021aec47b404b802e003c016804b009e1aec9fc8b5906a22ac2027c03525fa005c1a4804e8097005c01cc039005900d600b802d001e1a7c01a98bb181e120447b91d504ba1aec457870f1726012c5a7834d25fa2f1a025d2fd05e62f1c1c38b00806b00b4007869f006a2e4c35d804b2a662f1c1b782c50b7e11f4c0c82890ccd012e00b802d169e0d340128bc6806b005c0168035169e0d34bb88bc6806b005c0169533178e0d3c5534017805a003c34f949d113a477c01a8017169e012ca998bc7309a19145c98b0105e61c3c28c931c809700d40338017801e012c02c8017165a003c016949d113a477c02c8017173a28ac02b82c91109005e016949d113a477c35d810725ce4fe400b405780b2003ca0e806300ae2e72031c02d0d76041c9fc8bd0809700b4007869f00966134031404b8a4a06842838b3a806b00b4007869f009600d4bcc942900c61aec4f740638a4a0684031805d16f1018e016949d114a20ac29284872d6a5e64208802d0d3e1464310828908d62e1a01ac04b001e00b4a4e889d23be1a7c0128aa702a62f1c2f9984d17261464488931d0cce00d4387404b8096003c0168065001e00b4a4e889d243a477c02c806311824b9c9c3406380b2003c02b802d173a041c00b4059801e00b4a4e889d23be0164322851909724c7458588d10e1d016697e88670059012e16d800f005a527444e921d009601641c2806300ce4bf41d2807d00e62304433407daf0e1a5c1c28741042e074c09086c9001e1c3c02197ad05620b02039c02d11a212e45854067801e00b4032c4b9181d018e16d800f009601641c2802d293a22748ef805d004a2f1c1d2864505322c04553807d0a32305498e833880bb0e149074059805a003ca4e889d1726013c5bc864515be0e2402b8b9d2d6a1494bcc8153074a108cb5d878080af00b425c800e809f003c016869f06fe05440eb8239173a1c3c240825c809700b4a4e889d23be1aec08392e727f2005caa086cc802f2f449878b0a801f00b434f86f3009e2dac00b8be506fe0d640a892fd158e2ec48ff835111462274007804b184608e40eb870f186e1204217401780ae227497d804f16d60afc016834d0d3e2b1c00b831b06d6050c02c8b210cda2ec402e8c230242066c292829080bb018c02b4059805a1a7c02b804f16d60afc563831b02860164387805d1846018e96788a680bb2b1c0278b6b005a00f41008c4129f225a46034059805a013c5b582bf0bfe015c44e92fb11465c2c611972111f630dc20896b480af00b40278b6b069a5272027c02d0d3e2b1c2ff804f1846624c5d882c917ca0d3c114893b113a487442c814305ce30dc2409518809f013c1648be4809f00b4563869f069e24ec451802d0d3e20bca40810108fe0d8c464800f03b22ec2025c47f2a8501261d68013074d0106355859b297e5a8c2e796f680771ae4419403990120d341a78a6e805b00b41c684bb06d60122016c02d008212ec01d80390932012c22a841f024218a49b28490809700b402084bb009300e42f3849880831cf4a2d403b80721264016815125fa13ac98f83590592130c1ca851b061212ea01cc02d3026054c016852500725e64229830309761b1c173851b034200ec1c28121063d00ee25384550efe0f4a01cc02d3026146425d402d8076146c01584bb09e2145c35c8039098600b4253836707a500b601692fd09d500ee01684eb070a00e4261802b0976) (ReplayFast.packedGroup 6 0x6bc1d240e3809e007c0a88359261e0b241bf94eb00ce2d2c5508343313e186414f86a12cfa175c958861d17f9013e027800f087d013e00f806d009e0b1415f8b8b16960e14b10404f803e013c02d8b4a809f028c027408f85d20944c3f80e5011e2802030d72117ed013e00486a1069a007c1b5838915fa1394bc0403bacf62bf200fc01f001e00ea00fc03b00e6007c286844d0075007e24e801e807700ec030836b01c60b1c94e804f0ccd038e00f80e3003e1a7c030836b00760384c5088a5114e216c3ab86310242128400f80e10be20772071c677087d018600f803b0a321274070404f803e2314070403b807610fc00f804f0f92188465a8a66809f00ec0ab843f003e2c9c1a6804f09722e02027c519003e1a841a6865306460dac56b804f00c227bc2ff837c80c301b435c86b70cce2e1405196b5014a0362027c621003e1a842f88c5105861adc7558667170a161c292814e8077007c356805b0be21f8446288a5114e199c42d875703b9007e00f803b01c1007e223804f00c2007c0d6844b09d2110a030c05b0886007c030844a801f0d640074061888e13a4027c07306de10fa00fc71d003e01b4051805b0886013c09280c50d56032401980e3080a0454239892300fe4f9202dc0a300da4e02027c05b082a111c0308667009e0d241ac8261087d013e333806d074a0dacc53804f087d018603680a301b25ad202dc3cb0c42146405184470b0e1054a32864b10ae10fc8ef805b30d1007e22381ad088601843638127086e584428c92f11166216c07a801f0dd6161c2cd85a3300d03d628c92f1116a1d5c45886c70d761bd435583cb071e1464292893901ea4652093c1270d56168c1e585890999049e03086c7088e007c37585871952113c990843f06de221c1ec814680c306b4221866700c206c421b40618d8a0184355859b003e1baa030ca8f116206b422184470dea0f2c23f88ce807706b422180610896049c0aa86670d722a3c26a81b1116210dc41c928525de0f6401d415580c206d2093c51700ba199a030c0612ede01cc3994061835a110c187866709021a9c2718f4f0a2610fc15f83850a6210dc468844f2c220dc48be401f89a606b422186f5031a10dc00f86670a2e1ae41878a8f08fe22c441c9285095a0f6401d844727e6233c1e5403b951e22c4225847f0d72145c36286a708325dc48e9843f089e0afc01d84c9085a0f2c030859b2d963cd200fc4430d4e185400584df09ba055422584810a2611442238385024206041d28127003d055602e851909a6185422386bb02a9063626986150d6e06320dac05d089506c635b85390d4e1bd428b830f151e11fc22588af0a624a8c15f84472ee210fa0d6c6ad035a161c0d88447058e49c426981b505e60e0c21b949f03a6146403c831708960b5433341b58d5a06b42c3927109a64bf421f844f06e2146448c41b18c2a06c422792e71166216c20a85eb253d06c61b1941d087e628c459885b0bd661d40d7c2992d6d06b62f581ad088e4bf4364843f035e113c1b8833e835f0b1c1798383086e0c740e98899253222c4bc38a8f0ccd06b62f58415035a113ca0e843f06de0cfa0d6c6bb099d069604d84350a81068636286ea831b14640aa4187842237820c2c5c50749001e28a8006830710340f2417d8a320ec20b9d1df19b24b9c17241718e424c7435d856682cf059c1668219247a268417b41678dd607fc3044073a5fa016e1ac836b00b601b405183a880b70dacaaf815106ba627c987802b00ce059c02d837d06e612ca02dc05b02ce0dacaaf802b261e05441ae834100e6019c1a185df0bae1a2c341855d0b1625d42bf81710a1613d4238857501661a9442a417186e6159c241855904de144c183405ba61e05441b5835d074a03bc076805a82cf0dacaaf802b261e05441ae834100e6019c1a185df0bae088c34582bb0d06162c14c897501de03b4b31816702e2016e773821f032e016cbb541718afe15740b9837304de1a74b3e8b2902e22caa0b9c5f10c3205cc34e967d30c62d9a0b9ced90b262d84616826f187a1a841a891ff03b61afc7ed88a509ce228a0b3c37d06e629cc3028ab482c72574935404f8146013c0b1837f02ce0d1a0b8c6b70c3d05b623283dd08ad05a610e8b0682cb17c420d85113015055e21f82bf10bd0536451949c82930e240c3413182a63d3a05ec38d06d60dfc1c28131017a17f430a837d01ce231424e8b710a0e0a3205ec36b070a04c40a6814906fa17d405e97dc82930dac1bf8131029a554c459885b029205941ef414986d60e241bf8385026205340a4955311661f1c30a88af23f62184a429625116220e442d86bb05b6055c271850702ca0d541f887fb0a2e1e4462e92ee82af554c459885b02ae100c0b2c5f52d6d055eaa988af258e5c820a4c2e50292102c28785f52aa602f605e88b2829b04c41c2837f07120dac356814d05ca0524205850f0bea554c45988b510b61d5c57c81dd0a91052630a80e702910536098838506fe0dac14f837d2aa622bc3a9814d30960f7a0a6c36b02620e1414f837d2aa622bc96388b110721aec1c4838d029a055c28383f10a2e0c540b085e107b24fcc1924157ae9a100a0a6c29f029317c41be97e72aa504c61c2837f07120e341b58149026204ec14f814d11262aaa0a6c69f0a0e0d8455a414995c6)))) (q (q (ReplayFast.packedGroup 6 0xfc402e97990a4a0df400f96110d7614649848e13028a22ca001c5f5009e17aa000c03b02a6017c00085ed0b7617d42f5840b02be18bca8e83d680031854008803b0946009454788b1107222d43ab88b310b618dc28b86b90046084403c82a70a2e1ae426a847f25de14d41ab8129191a02ec3cc8001000614ec3c28791029608a4450811080f3185454788b310b618dc28b86b90046084445a8757116220e425884af09aa02ec068853480bf2a3c45a8757116220e4459885b0a2e1ae430a805f053e0a8c15084b1095e01e431b80bb89aa4bbc0b0853507ea629203cc05f053e12bc25882a105462a3c45a8757116220e4459882b0a2e1ae430a85bb08c2135497783db314a14d202fc255151e22d43ab88b1107222cc42d87c70076128c01285170d721854bf9863d0b6e007c2fa8ff30b0e606428284b107be1aac1e687390d1213540b08371290a61e437584e1144a14d41fa80bb040e03bc7688f3a8077017c0cf807909a200ea02fc011261e149c1c4819f0ab201e429186b909a2185402f419f802201e42918a8f1166216c45886b909a2185437a92fd0a4e100c2fa86370046161c14c829f31a2154c1b194cd08c603c428f40798022185403c92fd070a0484bc387410a4e0aec0e9819f0aa614641158371070e132445981430f8e5cfc0cb419f80f20e143a081d32f0e1a5c00881210d8e1464468851f263a5eb40cf88b480f3004430a85590d76146401d930f0712149c02fc4030bea5e9c0118299020100ee008855300760a7c201403b8022156435d93091166216c4158553243e083430a96b7242a16ec2f781db08c20f3c215851e8023591c289861500be105c3ef8477075e06cc01d80790d6e20ac482837109b6136412d8461034648e43cc80110f2d017e2898615082e11dc1d7803b00f21aec415836b00e6134c2b1846100be0f64bc386970ad5017e20b84e30a8606ec02f83691056050c5ff825a80431aec010420d80e6077a05bc585016e0cd2067c6ad019e0b5a08bc11705a5017e28984e30c2a22cc113805e841706940d78397036107160a8829f038905f63768897011a029408c8e6f1e9d00ae015817c82c700ac0b1413b805604ea00ac02b002902ce01580b280ef00ac03b4205805617ea100c02b059d07fe015832483fb00ac1cc40db8056036a00dc02b003500e6015803883ef00ac41e41df8056077a03dc02b00f507ce0158ed883db00ac43c41eb80562ada0f4c02b0bb50796015858283c700ac50541e18056281a0eec02b12b1075e0158a20835300ac0d441d5805615d20e7c02b1795071e0158c1e838b00ac58241bf80562d4a0ddc02b0a5506d60158bd4836300ac5ae41af80562c3a0d6c02b186506960158ba0834300ac285418d805614220c5c02b09fd061e01584fa830300ac27a417f805612ca0adc02b09350566015847082af00ac539415580562ad20a8c02b155505260158bda828f00ac60c412780562c5a091c02b185904560158b60820f00ac61e410186920e9207cc2992d6e01b2030c41100da028c03080d881d7056c1ac825301d613cc974802481eb028c05586ab01c71b1c373405986b20dfc0a88058816f08a4115840a813f0d2c2be8351069e2cd2044c17f02f60d8c0c5407f834a048c04f86ec80d71aac5e7405f8a4e4df42a1404faf320fc201dc4810a2611ea016c06705c9002e35581a0801300ac27d86f90012002c27f96110a2a007c26a92bf1c0e18ea005c02b001613ec37c849b0a22584400f8f4f2e423834112400b8056002400586c7090e5ad429281530a0e175408f96b3008a131c238811b24ea57e401482df12820e8c1cf835b033a01dc09d80bf0d5655744c0878880170024b5a8525023e16aa004c02b0012002c02e84d300f2126a005c02b0012137426f86c7001600b436f803b08e2013c0c08f4f01f2384423c8684809f017c286802b007611c401686df0dc60024363800b09a6007c24383c32d7e014c2ba804f078e20c40359611225e0b7c8a9405382b21bfc29485610f1207142ea808900a5017e01d802b005a1b7c37180090d8e002c269801f0a5e2144426804f258e479424d86ff090e248c1e185cd2d7e14a42b0807f016e3b4a01dc02d001200ac26e84df001602f42838149074a3d3c0ef83d122f900b6004800b00910026015803b00121b7c37186c909fe007c2b981a9151a488c5f0810709361bfc016836307460e7c238860d20ba3ae47618eb1030e0344762813b299a13d42c69312805b2a34364802d09c2247c09f813d08e20b8c1c981c8805b1bfc54686c9005a11c43068e2905c500b620084070d9213fc269801f119219d408081b703c215d49df802d09e9002601d802b0092002402f8383027501862c3881a809f2084c138574807700ec01584ff0a161b0427d82c50df2007c26a847f0cf215d428586c10c2e145463984f527e60f6432c9538807700ac27d82290965007e00f803b005613ba01dc02b009e00ec03088930ccd0186c25889d25f6007c28380608077007c02780e3087e2d2cb1388a510b617c41a69391007603d444e8aa1057e1a8418d81150cce2a6c2c3800b04524bec45187d70d8e018400f84e30dd6023c35581bd17f9045600f8b4b009e1a844e789d305f100ee00f836b071200ea07ac0e3087e007c5a5804f2c4e229442d80e58be2) (ReplayFast.packedGroup 6 0x1140f4802b1d2e227497d88a5105609542f8861700ca105c0b2851108ce024c276402b80524c3c000804503d217c40ab81dd0362185c03284170836059428881a701a2209c4268137054a04242304029802200ec00e8487001a1b1c02283892eba5e64b5a852502ee58442f485dd098e0d6c6da865f051e5724000804500221b1c01d800d0dd61aac1c481532eba5e64b5a8525076a05d400f96110bba6184224802904d604540eb8ed11d4d00469878001008a07a42f8870b113a4bec90e80110056050c023958f036206d4a098154807b17c438588a510b620ac000861715365adc23387c304220fec20b813703c24c4a015c011037607ac9878001008a07a42f8870b113a4bec015804b009a00f4b9081b4809b5c840aa404b8be2227a01ec03b003a00441c481eb0be209549878001008a07a438588a5272207b493a803d02ee098c114889d243a22949c88389261e000402281e904aa17c4025804d0f321e6c3d5935d2be63fa4c388378809b068cc6180ae8097392474080f304a100f600091171ece46147fc904d02f60344bff80a90f321e6c8a387ab0efa0734ae5883506ed00ae21296111e9e46da008d30f000201140f485f10e1622940258505003e01340158515008a17c4379800102a2004411484132da600f40e3404d8076012c0bb801d02a61414b088db50002007c987804503d217c438588a51056095444f87c3026e068c3cc876f1b4a0cf2025c153261e000402281e90be2012c08f823b0c8e13f464386810d1214340bd87c3030633e2025c1530dfe0e24025966b08de46ec0ce949b0111012e0a98389007600749878001008a07a412a85f10a1a3fc4884904322fa1f0c06881372af63bcc89c81911c8d011e0f48151039e504c0df403bb0ea0004022869f261e07a4c50803b11490116c2588a5004a00ee2f8885b01f100d6157801306c6247c08582d7199e00d44e2807d02625c641e0403586c6029c0954027804e1ab41608bcf06c6059c0fc810b0b36333a017c001040a0552013c02f004e008a012c36330e9008e1b1891d01fe00c40d582f6802f04541378149072e049a008c00130c2051a001c20b0369000600088c50046005c001800100222f0c551930f0592019c3278b4c8047005c00180010be2004430a8023017a1f8446288a515464e4465a834f045219345c640238662005c00180010be2004430a85f70372008c3508e970586227457f89d91546477c0f5954d263a012c606803d1815008e00b8011000600044628b4c802f00042f887e1114a216c01d8017000217c43f088a70eae60643448681076e1baa00bc01f0a32000446285f104ae1f82001c00306d6000428c849c800700042f887e1114e1d5c1db8035000217c400187e1114620bc452885b10561a7c363804f008a005c28683650cde04e45768a9b2dc2227c09b84d904220344989804d008e009200bc363002e000c4a88022808b00042f880450fc1013e00080110d3e185408085f705321ab4b6e92b0808b229442d80e5000100d600085f10fc222748ef80732fb9008e00080110c2a17dc074802315b6039a011c00100222dcc016869f157d005e0008017053204e200bc035002e143498780110202000c00085f10c2a008c027804511a2053434f882f06ca19bc35d96e112de0df409c8aed054e227c152826c809f00042f886150d6e0a0a022caaf0e6e039c1b7822917360484c498197053a2d5a011c0170a1a008c00f80030d8e00040088045286a1a7c1b286bb0d6e080c5cd40458172143405386c7000201c449783d9044e20ac012c61508d1005e9878023003e004408080a700061b1c00085f10c2a5f0c01280bf0e1622944348035008a01c40188055002e131c1f183d9015a49a42378941044241940e98571155e2e6c65a8736808b009405f80350006008c00f81010d8e00bca1a804f008a58cc6a184c7081a540a022c1c1046200042f8870b114a216c434930f04aa004430a894106b60d8c175817702ea36d40998029008a102402f808707de0f340b181d11d7207340e58ed1196a265202fc02f0d8e01441f384c7204a05a4a81404f809e00d4237404f8d8e03f4b198d430bc6131c20686810e59009608080010be21c2c452885b004a00ee2c38a9a804b55b4b2788e7033a008c00f814f247a530401281f930ea021c320816f02d607d2012c025006b00341d24025829e08c414985dd005e008c00f956d033a1b1cc3a950302de273426340238c2a009442d83210045009600088a5279d008e42d930f2a2a161c1d28001001a0d8c212800300221cb4035869b051200d2001c6c7000217c430a9799003e054c28385250336067493a80b9293605e41a4800d0e1654f445283d910560bfa000c03b0c2a0004001804f004a5e6413481fd0a86008c01d802530321234344869700025e64134854303fa013c1c2949f03a6017c2a48203014e045a02fc38706e249e44394025809e000402f803b004a150c114801f000618540fe841300f202ec011c0210aae008cbd38299013e02f408040bb807600942a186150dea0c0491083c50b361dd42e384d319d101e60278001007600942a1822900061bd42cb850106be4c2202fc01f0076017428385252c22113402786150dea1464709814511665f74978817103be120c01e88bf04dd013e000803b0dea)) (q (ReplayFast.packedGroup 6 0x207400e859923d608a4c1380fa803b000403680a501aa02044e880f680370004446953901720f6406a810e8017000420980030a321884300800f01c201b437a877f0ac61aecc348f1f116602e4415953907b2035439b96d30016088c01683890239005e0008013871204ba007c001001d0046000800301c20df435d81530026005c0088258802f0004070806d024a03240ff840a802300041f884d508fe00441be82bd00061bd44b08679106e007c0b08019019607fc2d4401380025ad4bcc80f5003e018412c40118a32000a005c001116621a438685870102036437e86ed2d6a60645dd4007800207a400f8587014a00e400186f3310204540a380f1020d000e0008007001602ac35580e30002001c055800b0066000c06e80c3030202640d0818b09aa145418b81db01620632005c0010145001e00380098002016a003c001000e062c0ac817f03aa000c0d080db00ee026c28294fb1936015c0c381e90286060437c9871121607943fa87f319660e3c24a91dc800f075400d815b02b205fc23f80070df2061c1348076800f0004051806d0006068436086a5057a14dc44787f3075601241b583592a26061a001c0e10003001c2a380110cc6000c0008013001200441b1800b0342012400b9223151a1b8c067801d02b61414c0c97c1017a12340118036803b001c00080030026061c005818b062a213c26a8bde802f00441b180070002000c00981870016062c18a884f0012135403d850517be056a009c2c90023000c000800b0316001c0ac801102b6004c97e82690342007c36082bd08fe13549eb85c90cf1004e0018001030e05fc11481e9000e151c05980090022056c0ac800b031617bc23f82090302004c3dc87f30eb2093ca899413031a0a641b58143286a5044247848d014e00c2009c001000605640bf800b0316001c0c3847f0412060411481e90a8e02cc15f86f900221a942f78537035220343eb81d928ca0ba428181a10b0e163c2c88103020a3ffca66832d30fe06343f187b70c321e4490e92d3012e5db2008c0010036001a005c00700060004005815b0036000c000800b02b6001c2f78363017a0e9414c848a8017000c000979901d60022003c011000600040ea800b0012182c1e686ab000e005c00981810b36169493880ef09c1004e001800103aa002c00483cd002e15941f5818b07ba004400981870d56007405a851522b245dc8d183330376054c7f54017800600040058187000e0634115861700125e640ad8017030214e404885f502fd005e001800100160024bcc815b082e144430b801103aa182c355859b0b3a5874b908843105611841ec965927e607c4c4981c8800f0044001800103aa002c004860b0d560ac41578007030258c45a2859b0b4a009caed961c800f000c000800b030e00240bf82290bea07541e6801100de14e400b818b004a056401a8587000d00960018001001600240bf85f5030e08a429c801703161be415f86a70621005e00180010c2e0092008c0030002002c0c386f903aa0024305817f0bea08a400b94bf0082161c0c085390c2600440ac82bf0d4e1d9c0c58025af3202440ad4011804a004200bc0030002004400b802502b1005e00180010016002400882db002e4f940ea95db168a060435596cd079a0e24b278ec107ce02fc0d080511a86399c08d813d0322062c26a88c6802f0044000800303aa002c16d95db168a06040c382bf0df21aac2d786a730ea1cb4188818a80230004001818d03aa00441a4836302b205fc09d80170d9200a41b5802b00c64172015c0030002002c0c3818d06920d8c0ac817f0276005c014836b0bea0afc30c86f903aa002430594bf0082018c2c38181008618e419d818a805317d400180010016061c30c81d50012182c44887f52722216c09681b72d0e52fa00bc003000204ec0bf836306920634005818703aa068410680b70f821fd40c093911fa20102008c3a506d6000c000800b030e0634115861902fe04ec2fa98d1017a06840f48313084e1fd2005c00300020754164835900e64c3c001800102b2002c009955f02ba03bcc4f810d00e9002e0008003261e04ec0008003261e063497e81a100e60dfcb478059254242ac0c040038006120404a984a80070044005800302a6005c1b18507017a0e9407780ed038613840cb8ee10689005e00b984b114a216c0154017800603ac0a9800b002217c400086c7090e53e4b5a8525003e185c34f8411084219549d48587114a20841ea8429002e0efc35580528007004400081af02aa00a416481b12cfa000c09140298002002c0d28011035e06d41b680288007000400581a502aa00440d785f105b647fc00188a500e601643e396eb0359002e000800b04024bf40f4815500221b6c0d7400b870a004402e802f0d5a0d8c1638675123e1974122866331a206142aa800b2446020a017d2fd000207a434f98a1114a216c02e802b912600442f88001038a5ada014c0110be20004001802f03690046014930f000201140f485f100561a8474b88a5114622749c8885b0fae48740238155036a504c11482bf1536161c0088425011e06dc0de94c1024500460008029008e05542f8930f008a07a40158e97114a216cb5b82a70c2e227490e81b52826078c01d8011001a095400f96112f2a381c68d852d012600f2023d30f0002) (q (ReplayFast.packedGroup 4 0x184497d91df243a29b49c681f6801f000436e800901c203040038505154a1734335856c800f000405581e70e162274451869f014a007c00388c3263205cc0698adc800b0004070806d001e001404280a5009204bc2d080a1027a04fc00b9535003a3d0c0cc40058dda0054000806d01b2003c37e84f90dda00fc024801b07d607ac002401d8312266a00dc00100da00fc27080812b4a015a007c00100da003c04e80d5018e029406684b700232eec040400f801e1bb40088015801a0122008c00100da003c04086ed2bc20384546812f032a0e240fd899a801f000409781950712064c00080e12a6a01b44cd40058002001403682eb2352445c8269147238e04d41fa8068801700042d585a102323d3a001c00100da559c00080e10016000c10685e680170004001800b0a321b7429386210012118c070855906de61a445791fb2a26100a005c00b0006004428c800100060384004802108ca120c310800f0a7a0dbcc3488b110720c540b083c927c205b2008c0010016121c2929777003e002407a83c900c25ad2005c0110002003c070815305b6000c37a800b0a0a5e64c0c841d0196006400a8519004211f410687250d4e0d2445888af03de11b42b1400b8002003c070806d00061bd400f86010c421464209800b06d60834092801b104e) (ReplayFast.packedGroup 3 0x80a300020024070806d000600140058017009204bc1a4835902ea05dc1b5819503260034376814101ae037c7a78525000d00361a4800d001e14140dd400f8002000c0038010801700040098001000a01240b781750016003404585ab19e602140be400b800204bc1b58005009205dc0ba816f06921b7400480e1018201b40018015011a02ac052800703ce1c2c2128505113a07ac8ef921d001e002c4d185ab00fe0504111818f1dfa0bb453e862503e602440fb400f800202140b783490006044c050813d001d005600080030102036437e843d2cfe03147a781e70e16033400c889d03d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35688 : (runProg 6 (evenMask 217) (s35688,get4 s35688 0) p35688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h39 h40 h42 h46 h48 h64 h78 h79 h86 h92 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35688 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R (R Z7407 u46 46) u80 80),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z4642,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5700,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),Z6646,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3827,(R Z7527 u46 46),(R u68 Z170 68)⟩,⟨Z1163,(R Z5098 u86 86),Z1163,Z1163⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6034,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2933 121),(R Z6836 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,(R Z4188 u86 86),(R Z7669 u46 46),Z440⟩,⟨Z1341,Z5281,Z1341,Z1341⟩,⟨Z2347,(R Z6298 u80 80),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7038 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4362,(R (R Z7786 u40 40) u64 64),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 Z1583 96),Z5446,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2662,(R Z6478 u46 46),Z2662,Z2662⟩,⟨Z3418,Z7212,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R (R (R Z7440 u46 46) u80 80) u92 92),(R u65 Z26 65)⟩,⟨(R Z1018 u92 92),Z4691,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u117 Z1914 117),Z5812,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u39 Z2820 39) 53),Z6680,(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R Z7561 u46 46),(R u65 Z212 65)⟩,⟨Z1189,(R Z5137 u86 86),Z1189,Z1189⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z6100 u64 64),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u57 Z2953 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4236,(R (R Z7691 u40 40) u92 92),(R u79 Z538 79)⟩,⟨(R Z1391 u92 92),Z5309,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u39 Z2418 39),(R Z6330 u80 80),(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨(R Z3232 u64 64),(R (R Z7081 u64 64) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z4403,(R (R Z7819 u40 40) u46 46),(R u79 Z757 79)⟩,⟨(R u96 Z1641 96),Z5487,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2698,(R Z6514 u92 92),Z2698,Z2698⟩,⟨Z3477,(R Z7246 u92 92),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R (R Z7473 u64 64) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,Z4716,Z1087,Z1087⟩,⟨Z1963,Z5859,Z1963,Z1963⟩,⟨(R (R Z2885 u40 40) u64 64),Z6734,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z321 79),Z3955,Z7589,(R u79 Z321 79)⟩,⟨(R u57 Z1244 57),(R Z5185 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,Z6162,Z2230,Z2230⟩,⟨(R u57 Z3015 57),Z6946,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4278,(R (R Z7723 u46 46) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1496,Z5354,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u124 Z3301 124),(R Z7119 u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z887,Z4494,(R (R Z7842 u40 40) u64 64),Z887⟩,⟨(R u42 Z1720 42),Z5531,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2728 53),Z6549,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3536,(R Z7286 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,Z7498,(R u4 Z153 4)⟩,⟨Z1137,(R Z5071 u86 86),Z1137,Z1137⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z5986 u92 92),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2910,(R Z6790 u80 80),Z2910,Z2910⟩⟩,⟨⟨Z387,(R Z4158 u86 86),(R (R Z7629 u46 46) u64 64),Z387⟩,⟨Z1302,Z5220,Z1302,Z1302⟩,⟨(R (R Z2290 u106 106) u112 112),Z6222,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u124 Z3092 124),(R Z6990 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4314,(R (R Z7755 u40 40) u46 46),(R u79 Z640 79)⟩,⟨(R u78 Z1536 78),Z5407,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2610,(R Z6434 u46 46),Z2610,Z2610⟩,⟨Z3353,(R Z7161 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z941,Z4601,Z941,Z941⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨(R u117 Z2747 117),(R Z6598 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3579,(R Z7342 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R Z7414 u80 80),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z4646,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5707,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z6654 u40 40),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3831,Z7536,(R u68 Z174 68)⟩,⟨Z1172,(R Z5106 u86 86),Z1172,Z1172⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z6853,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4196,(R (R Z7674 u40 40) u46 46),(R u78 Z472 78)⟩,⟨Z1348,Z5287,Z1348,Z1348⟩,⟨(R u78 Z2394 78),(R (R Z6306 u80 80) u92 92),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7052 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4367,(R Z7795 u64 64),(R u79 Z745 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5452,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2667,Z6486,Z2667,Z2667⟩,⟨Z3425,(R Z7223 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R (R Z7447 u40 40) u80 80),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z4695,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5824,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2834 117),(R Z6696 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,Z3879,(R Z7567 u92 92),Z228⟩,⟨(R Z1203 u32 32),(R Z5163 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6900 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4246,(R (R Z7701 u46 46) u92 92),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),Z5319,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u79 Z2446 79),(R Z6342 u80 80),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3237,(R Z7089 u40 40),Z3237,Z3237⟩⟩,⟨⟨Z833,Z4413,(R Z7827 u46 46),Z833⟩,⟨(R u96 (R Z1656 u80 80) 96),Z5499,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨Z2704,(R Z6526 u92 92),Z2704,Z2704⟩,⟨Z3495,(R Z7259 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,(R (R (R Z7478 u40 40) u64 64) u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z4720,Z1093,Z1093⟩,⟨Z1967,Z5868,Z1967,Z1967⟩,⟨Z2895,Z6745,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),(R Z4122 u86 86),(R Z7599 u40 40),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z5192 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,(R Z6174 u80 80),Z2237,Z2237⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6958 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4291,(R (R Z7728 u46 46) u92 92),(R (R Z620 u14 14) u15 15)⟩,⟨Z1500,Z5361,Z1500,Z1500⟩,⟨Z2576,Z6390,Z2576,Z2576⟩,⟨Z3317,(R Z7125 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z911 u86 86),Z4505,(R (R Z7850 u46 46) u64 64),(R Z911 u86 86)⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u53 Z2733 53),Z6558,(R u53 Z2733 53),(R u53 Z2733 53)⟩,⟨Z3543,Z7290,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7506 u40 40),(R u4 Z158 4)⟩,⟨Z1146,(R Z5079 u86 86),Z1146,Z1146⟩,⟨(R (R u39 Z2002 39) u40 40),Z5998,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u57 Z2917 57),Z6803,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4168 u86 86),(R (R Z7639 u46 46) u92 92),(R u1 Z398 1)⟩,⟨Z1313,Z5227,Z1313,Z1313⟩,⟨(R Z2316 u46 46),(R Z6232 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7005 u46 46),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4334,(R Z7762 u64 64),(R u78 Z685 78)⟩,⟨(R u78 Z1545 78),Z5413,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2623,(R Z6446 u64 64),Z2623,Z2623⟩,⟨Z3372,(R Z7172 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z950,Z4608,Z950,Z950⟩,⟨Z1815,Z5672,Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z6610,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3585,Z7367,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R (R Z7428 u40 40) u80 80),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z4674,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨Z2806,(R (R Z6660 u40 40) u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z182 1),Z3839,Z7543,(R u1 Z182 1)⟩,⟨Z1178,(R Z5111 u86 86),Z1178,Z1178⟩,⟨(R Z2131 u106 106),Z6062,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),Z6866,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4206,(R Z7678 u46 46),(R Z514 u15 15)⟩,⟨Z1363,Z5298,Z1363,Z1363⟩,⟨(R u48 (R u39 Z2403 39) 48),(R Z6314 u80 80),(R u48 (R u39 Z2403 39) 48),(R u48 (R u39 Z2403 39) 48)⟩,⟨Z3200,(R Z7068 u80 80),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z749 79),Z4386,(R Z7803 u40 40),(R u79 Z749 79)⟩,⟨(R u79 Z1591 79),Z5476,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2679,(R Z6492 u64 64),Z2679,Z2679⟩,⟨Z3441,(R Z7234 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R (R Z7455 u40 40) u80 80),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4704,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5830,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2847 117),(R Z6710 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3883,(R Z7577 u64 64),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),(R Z5168 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2216,Z6138,Z2216,Z2216⟩,⟨(R u121 Z2979 121),(R Z6911 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4250,(R Z7709 u92 92),(R u4 Z560 4)⟩,⟨Z1447,Z5326,Z1447,Z1447⟩,⟨(R u48 (R (R Z2476 u40 40) u46 46) 48),Z6351,(R u48 (R (R Z2476 u40 40) u46 46) 48),(R u48 (R (R Z2476 u40 40) u46 46) 48)⟩,⟨Z3261,Z7099,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z849 65),Z4418,(R Z7834 u40 40),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5505,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2709 124),Z6534,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3503,(R Z7271 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3761,(R (R (R Z7485 u46 46) u64 64) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z4732,Z1101,Z1101⟩,⟨Z1972,Z5954,Z1972,Z1972⟩,⟨Z2901,Z6761,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z351 4),(R Z4126 u86 86),Z7615,(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),Z5206,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,(R Z6190 u92 92),Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R Z6971 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4298,(R Z7740 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1518,Z5388,Z1518,Z1518⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,⟨Z3327,Z7134,Z3327,Z3327⟩⟩,⟨⟨(R Z916 u86 86),Z4510,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1761,Z5562,Z1761,Z1761⟩,⟨(R u117 Z2738 117),(R Z6566 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3550,(R (R Z7301 u40 40) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,(R Z7513 u92 92),(R u68 Z162 68)⟩,⟨Z1153,(R Z5086 u86 86),Z1153,Z1153⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6008 u40 40),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2922 57),Z6815,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4174 u86 86),(R Z7651 u64 64),(R u65 Z421 65)⟩,⟨Z1322,Z5233,Z1322,Z1322⟩,⟨Z2321,Z6254,Z2321,Z2321⟩,⟨Z3105,(R Z7021 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z695 78),Z4340,(R Z7767 u64 64),(R u78 Z695 78)⟩,⟨Z1568,Z5422,Z1568,Z1568⟩,⟨Z2639,Z6454,Z2639,Z2639⟩,⟨Z3384,(R Z7193 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z958,Z4620,Z958,Z958⟩,⟨(R u4 Z1822 4),Z5679,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z6622,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3591,(R (R Z7384 u40 40) u46 46),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R Z7433 u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z4685,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),Z5806,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2810 53),(R Z6666 u40 40),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R Z7554 u40 40),(R u65 Z202 65)⟩,⟨Z1182,(R Z5130 u86 86),Z1182,Z1182⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6078 u40 40),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2945 121),(R (R Z6873 u40 40) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4222,(R (R Z7684 u46 46) u64 64),(R u79 Z525 79)⟩,⟨Z1387,Z5303,Z1387,Z1387⟩,⟨(R u48 (R u39 Z2409 39) 48),(R Z6324 u80 80),(R u48 (R u39 Z2409 39) 48),(R u48 (R u39 Z2409 39) 48)⟩,⟨Z3208,(R (R Z7076 u40 40) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4398,(R (R Z7807 u40 40) u64 64),(R (R u79 Z753 79) u80 80)⟩,⟨Z1597,Z5482,Z1597,Z1597⟩,⟨Z2693,(R Z6502 u92 92),Z2693,Z2693⟩,⟨Z3469,(R Z7241 u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R (R Z7467 u64 64) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4708,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,Z5837,Z1955,Z1955⟩,⟨(R Z2881 u64 64),(R Z6725 u40 40),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z281,Z3907,(R Z7585 u92 92),Z281⟩,⟨(R Z1231 u86 86),(R Z5179 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2221,(R Z6146 u40 40),Z2221,Z2221⟩,⟨(R u57 Z3011 57),(R Z6934 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4257,(R (R (R Z7719 u40 40) u46 46) u92 92),(R u4 Z566 4)⟩,⟨Z1471,Z5334,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6362,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u96 Z3294 96),(R Z7112 u40 40),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z869,Z4482,(R (R Z7838 u40 40) u46 46),Z869⟩,⟨(R u65 Z1698 65),Z5526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),Z6542,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3530,(R (R Z7279 u40 40) u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3776,Z7491,(R u4 Z145 4)⟩,⟨Z1131,(R Z5061 u86 86),Z1131,Z1131⟩,⟨Z1976,(R Z5970 u80 80),Z1976,Z1976⟩,⟨Z2906,(R Z6778 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z372 68),(R Z4135 u86 86),(R (R Z7622 u40 40) u64 64),(R u68 Z372 68)⟩,⟨Z1282,Z5213,Z1282,Z1282⟩,⟨(R u48 (R u42 Z2253 42) 48),Z6206,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R u124 Z3084 124),Z6980,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4309,(R Z7748 u40 40),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5393,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2602,Z6414,Z2602,Z2602⟩,⟨Z3339,Z7155,Z3339,Z3339⟩⟩,⟨⟨Z928,Z4591,Z928,Z928⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R Z6578 u40 40),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3568,(R Z7319 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R (R Z7521 u64 64) u92 92),(R u68 Z166 68)⟩,⟨Z1157,(R Z5093 u86 86),Z1157,Z1157⟩,⟨(R (R Z2081 u103 103) u112 112),Z6020,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2929 57),Z6826,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4183 u86 86),(R Z7659 u64 64),(R u65 Z428 65)⟩,⟨(R Z1337 u92 92),Z5253,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2342,Z6286,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7031 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4354,(R Z7778 u46 46),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5427,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2658,(R Z6470 u40 40),Z2658,Z2658⟩,⟨Z3390,(R (R Z7201 u64 64) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z967,Z4632,Z967,Z967⟩,⟨(R u4 Z1834 4),Z5694,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z6632 u40 40),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3596,(R Z7392 u46 46),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7408 u80 80),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z4643,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5701,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2780 117),(R Z6650 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3828,Z7528,(R u68 Z171 68)⟩,⟨Z1164,(R Z5100 u86 86),Z1164,Z1164⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6042 u80 80),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2934 121),(R (R Z6838 u64 64) u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u42 Z450 42),Z4190,Z7670,(R u42 Z450 42)⟩,⟨Z1343,Z5283,Z1343,Z1343⟩,⟨Z2382,(R Z6300 u80 80),Z2382,Z2382⟩,⟨Z3158,(R Z7042 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z742 79),Z4364,(R Z7787 u46 46),(R u79 Z742 79)⟩,⟨(R u96 Z1584 96),Z5448,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2663,(R Z6480 u46 46),Z2663,Z2663⟩,⟨Z3420,(R Z7214 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R (R Z7441 u80 80) u92 92),(R u65 Z27 65)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z5813,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),(R Z6690 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R Z7562 u46 46),(R u65 Z213 65)⟩,⟨Z1192,(R Z5157 u86 86),Z1192,Z1192⟩,⟨Z2189,(R Z6110 u80 80),Z2189,Z2189⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6882 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z543,Z4238,(R Z7695 u92 92),Z543⟩,⟨(R Z1392 u92 92),Z5312,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2439,(R (R Z6334 u46 46) u80 80),Z2439,Z2439⟩,⟨(R Z3233 u64 64),Z7082,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4406,(R Z7820 u40 40),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1647 96),Z5494,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u124 Z2700 124),(R (R Z6518 u46 46) u92 92),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3489,(R (R Z7247 u64 64) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R (R (R Z7475 u40 40) u46 46) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z4717,Z1088,Z1088⟩,⟨Z1964,Z5862,Z1964,Z1964⟩,⟨Z2891,Z6736,Z2891,Z2891⟩⟩,⟨⟨(R Z330 u103 103),Z3959,Z7594,(R Z330 u103 103)⟩,⟨(R u57 Z1245 57),(R Z5186 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R Z6166 u64 64),Z2233,Z2233⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6947,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z599,Z4282,(R Z7724 u92 92),Z599⟩,⟨Z1497,Z5355,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6377 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R (R Z7122 u40 40) u92 92),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z888,Z4496,(R Z7843 u46 46),Z888⟩,⟨(R u42 Z1723 42),Z5551,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2729 53),(R Z6553 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3538,(R Z7287 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R Z7500 u64 64),(R u4 Z154 4)⟩,⟨Z1138,(R Z5072 u86 86),Z1138,Z1138⟩,⟨(R (R u39 Z1999 39) u40 40),Z5989,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2911,(R (R Z6792 u64 64) u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z389 1),(R Z4160 u86 86),(R Z7631 u64 64),(R u1 Z389 1)⟩,⟨Z1305,Z5221,Z1305,Z1305⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨(R u124 Z3095 124),(R (R Z6991 u64 64) u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4315,(R Z7756 u40 40),(R u79 Z641 79)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5408,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2611,Z6438,Z2611,Z2611⟩,⟨Z3355,(R (R Z7162 u40 40) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z942,Z4602,Z942,Z942⟩,⟨Z1805,Z5582,Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R Z6600 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3581,(R Z7350 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7420 u80 80),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),Z4647,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5790,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),(R Z6656 u40 40),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z175,Z3833,(R Z7538 u64 64),Z175⟩,⟨Z1174,(R Z5107 u86 86),Z1174,Z1174⟩,⟨(R u121 Z2125 121),Z6054,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z6855 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4198,(R Z7675 u40 40),(R u78 Z478 78)⟩,⟨Z1349,Z5288,Z1349,Z1349⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6308 u80 80) u92 92),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7062 u40 40),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4368,(R Z7796 u64 64),(R u79 Z746 79)⟩,⟨(R u96 Z1588 96),Z5453,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2669,(R Z6489 u64 64),Z2669,Z2669⟩,⟨Z3427,Z7224,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R (R Z7449 u46 46) u80 80),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z4701,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5826,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2836 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3880,Z7569,(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),(R Z5164 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2210,(R Z6126 u92 92),Z2210,Z2210⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6904,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4247,(R Z7702 u92 92),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),Z5322,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6346 u64 64) u80 80),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3258,Z7092,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z840 65),Z4414,(R (R Z7829 u46 46) u64 64),(R u65 Z840 65)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),Z5501,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨Z2705,(R (R Z6530 u64 64) u92 92),Z2705,Z2705⟩,⟨Z3498,(R Z7261 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3758,(R (R Z7482 u64 64) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1094,Z4729,Z1094,Z1094⟩,⟨Z1968,Z5871,Z1968,Z1968⟩,⟨Z2897,(R Z6747 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z340 4),(R Z4123 u86 86),(R Z7601 u46 46),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),Z5194,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,Z6178,Z2238,Z2238⟩,⟨(R u121 Z3036 121),Z6964,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4293,(R (R (R Z7729 u46 46) u64 64) u92 92),(R (R Z621 u14 14) u15 15)⟩,⟨Z1505,Z5362,Z1505,Z1505⟩,⟨Z2581,Z6394,Z2581,Z2581⟩,⟨Z3319,(R (R Z7127 u64 64) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z913 u86 86),Z4506,(R (R Z7851 u46 46) u64 64),(R Z913 u86 86)⟩,⟨Z1744,Z5558,Z1744,Z1744⟩,⟨(R u53 Z2735 53),Z6561,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3546,(R Z7291 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3792,Z7510,(R u68 Z159 68)⟩,⟨Z1150,(R Z5080 u86 86),Z1150,Z1150⟩,⟨(R u39 Z2003 39),Z6000,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u57 Z2918 57),(R Z6805 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4169 u86 86),(R Z7640 u92 92),(R u1 Z401 1)⟩,⟨Z1314,Z5229,Z1314,Z1314⟩,⟨(R Z2318 u46 46),Z6238,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7010 u40 40),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4336,(R Z7763 u46 46),(R u78 Z686 78)⟩,⟨Z1553,Z5414,Z1553,Z1553⟩,⟨Z2634,(R Z6448 u64 64),Z2634,Z2634⟩,⟨Z3373,(R Z7182 u40 40),Z3373,Z3373⟩⟩,⟨⟨Z952,Z4614,Z952,Z952⟩,⟨(R Z1816 u103 103),Z5675,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),(R Z6614 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3586,(R Z7377 u40 40),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R (R Z7430 u46 46) u80 80),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z4676,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 (R u39 Z1874 39) 53),Z5795,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u53 Z2807 53),(R Z6661 u40 40),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3840,(R Z7545 u64 64),(R u1 Z186 1)⟩,⟨Z1179,(R Z5113 u86 86),Z1179,Z1179⟩,⟨(R u42 Z2138 42),Z6070,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2942 121),(R Z6868 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4218,Z7679,(R Z515 u15 15)⟩,⟨Z1367,Z5299,Z1367,Z1367⟩,⟨(R u48 Z2404 48),(R Z6318 u80 80),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3205,(R Z7070 u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z750 79),Z4388,(R (R Z7804 u40 40) u46 46),(R u79 Z750 79)⟩,⟨(R u79 Z1593 79),Z5477,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2690 u60 60),(R Z6493 u92 92),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3443,Z7235,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R (R Z7457 u46 46) u80 80),Z35⟩,⟨(R u117 Z1064 117),Z4705,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z5831,Z1951,Z1951⟩,⟨(R Z2857 u103 103),(R Z6716 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R Z7579 u92 92),(R u78 Z263 78)⟩,⟨(R u96 Z1217 96),(R Z5170 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨(R u121 Z2981 121),Z6914,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4251,(R (R Z7711 u64 64) u92 92),(R u4 Z561 4)⟩,⟨Z1450,Z5328,Z1450,Z1450⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),Z6354,(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,⟨Z3263,Z7104,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z851 65),Z4419,(R Z7835 u40 40),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5508,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2710 124),Z6537,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3505,(R Z7272 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,(R Z7486 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R Z5057 u86 86),Z1102,Z1102⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨Z2902,(R Z6763 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z361 68),(R Z4130 u86 86),(R Z7617 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z5207,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6193,Z2242,Z2242⟩,⟨(R u121 Z3040 121),Z6974,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4305,(R Z7742 u40 40),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5389,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2598,(R Z6406 u92 92),Z2598,Z2598⟩,⟨Z3331,(R Z7136 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z917,Z4511,Z917,Z917⟩,⟨(R Z1762 u106 106),Z5564,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2739 117),(R Z6568 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3551,(R Z7304 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,(R (R Z7516 u40 40) u92 92),(R u68 Z163 68)⟩,⟨Z1154,(R Z5087 u86 86),Z1154,Z1154⟩,⟨(R (R Z2078 u103 103) u112 112),Z6010,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2926 57),(R Z6817 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4176 u86 86),(R Z7654 u40 40),(R u65 Z422 65)⟩,⟨Z1331,Z5234,Z1331,Z1331⟩,⟨Z2323,Z6262,Z2323,Z2323⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7023 u40 40) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4346,(R Z7768 u64 64),(R u78 Z696 78)⟩,⟨Z1571,Z5423,Z1571,Z1571⟩,⟨Z2645,Z6458,Z2645,Z2645⟩,⟨Z3385,(R (R Z7196 u40 40) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z961,Z4626,Z961,Z961⟩,⟨(R u4 Z1827 4),Z5683,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R Z6626 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3593,(R Z7386 u40 40),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R (R Z7435 u80 80) u92 92),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z4686,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z5807,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z6668 u40 40),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R Z7555 u40 40),(R u65 Z206 65)⟩,⟨Z1183,(R Z5132 u86 86),Z1183,Z1183⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6080 u40 40),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z2946,(R Z6874 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z526 79),Z4224,(R Z7686 u64 64),(R u79 Z526 79)⟩,⟨(R Z1388 u92 92),Z5305,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u39 Z2412 39),(R (R Z6325 u40 40) u80 80),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨Z3209,(R Z7077 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4400,(R Z7812 u46 46),(R (R u79 Z754 79) u80 80)⟩,⟨(R u79 Z1598 79),Z5483,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u124 Z2694 124),(R (R Z6509 u40 40) u92 92),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3470,(R (R Z7242 u40 40) u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,(R (R Z7468 u40 40) u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),Z4713,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1959,Z5855,Z1959,Z1959⟩,⟨(R Z2882 u40 40),Z6728,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u39 Z291 39),Z3915,(R Z7586 u92 92),(R u39 Z291 39)⟩,⟨Z1235,(R Z5181 u86 86),Z1235,Z1235⟩,⟨Z2222,(R Z6148 u40 40),Z2222,Z2222⟩,⟨(R u57 Z3012 57),(R (R Z6940 u40 40) u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4258,(R (R Z7720 u40 40) u92 92),(R u68 Z574 68)⟩,⟨Z1472,Z5336,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6366,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u124 Z3295 124),(R Z7114 u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z877,Z4484,(R (R (R Z7839 u40 40) u46 46) u64 64),Z877⟩,⟨(R u65 Z1700 65),Z5527,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z6545 u40 40),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3531,(R Z7280 u40 40),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3778,Z7492,(R u4 Z146 4)⟩,⟨Z1132,(R Z5065 u86 86),Z1132,Z1132⟩,⟨(R u39 Z1988 39),Z5974,(R u39 Z1988 39),(R u39 Z1988 39)⟩,⟨Z2907,(R Z6781 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z373 68),(R Z4136 u86 86),Z7624,(R u68 Z373 68)⟩,⟨Z1288,Z5214,Z1288,Z1288⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z6212 u40 40),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u124 Z3086 124),(R Z6981 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4310,Z7751,(R u78 Z635 78)⟩,⟨(R u96 Z1530 96),Z5395,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2607,Z6418,Z2607,Z2607⟩,⟨Z3341,(R Z7158 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z935,Z4592,Z935,Z935⟩,⟨(R u39 Z1770 39),Z5576,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u117 Z2743 117),(R Z6586 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3569,Z7322,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,Z7522,(R u68 Z167 68)⟩,⟨Z1158,(R Z5094 u86 86),Z1158,Z1158⟩,⟨(R Z2082 u112 112),Z6022,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2930 121),(R Z6828 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4184 u86 86),Z7664,(R u65 Z430 65)⟩,⟨(R Z1338 u92 92),Z5256,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2344,(R Z6290 u64 64),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7033 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4355,Z7779,(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1580 96),Z5429,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2659,(R Z6471 u40 40),Z2659,Z2659⟩,⟨Z3412,(R Z7204 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z968,Z4634,Z968,Z968⟩,⟨(R u4 Z1838 4),Z5696,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),Z6634,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3598,(R (R Z7394 u46 46) u64 64),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z7410 u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4644,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z5703,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2781 117),(R Z6652 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3829,(R Z7530 u64 64),(R u68 Z172 68)⟩,⟨Z1165,(R Z5101 u86 86),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R Z6044 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),(R Z6847 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4194,(R Z7672 u64 64),(R u42 Z456 42)⟩,⟨Z1346,Z5284,Z1346,Z1346⟩,⟨(R u78 Z2383 78),(R Z6302 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7047 u40 40),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4365,(R Z7791 u46 46),(R u79 Z743 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5449,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2665,Z6482,Z2665,Z2665⟩,⟨Z3422,Z7220,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7442 u80 80) u92 92),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z4693,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R u53 (R u39 Z2822 39) 53),(R Z6692 u46 46),(R u53 (R u39 Z2822 39) 53),(R u53 (R u39 Z2822 39) 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R (R Z7563 u46 46) u64 64),(R u65 Z214 65)⟩,⟨Z1195,(R Z5159 u86 86),Z1195,Z1195⟩,⟨Z2196,(R Z6112 u80 80),Z2196,Z2196⟩,⟨(R u57 Z2955 57),(R Z6883 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,Z4240,(R (R Z7696 u64 64) u92 92),Z546⟩,⟨Z1393,Z5313,Z1393,Z1393⟩,⟨(R u79 Z2440 79),(R Z6338 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R Z3234 u64 64),Z7085,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z811,Z4407,(R (R Z7822 u40 40) u64 64),Z811⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z5497,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u124 Z2701 124),(R (R Z6520 u46 46) u92 92),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3491,Z7254,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R Z7476 u40 40) u80 80),Z88⟩,⟨Z1090,Z4718,Z1090,Z1090⟩,⟨Z1965,Z5864,Z1965,Z1965⟩,⟨Z2892,Z6740,Z2892,Z2892⟩⟩,⟨⟨Z334,Z3967,(R Z7596 u64 64),Z334⟩,⟨(R u57 Z1248 57),(R Z5188 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R Z6168 u64 64),Z2235,Z2235⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6953 u40 40),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z618,Z4284,(R (R Z7726 u64 64) u92 92),Z618⟩,⟨Z1498,Z5357,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6378 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3305 96),(R Z7123 u92 92),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z894,Z4498,(R (R Z7845 u46 46) u64 64),Z894⟩,⟨(R u42 Z1726 42),Z5554,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2731 53),(R Z6554 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3539,(R Z7288 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,(R Z7501 u92 92),(R u4 Z156 4)⟩,⟨Z1141,(R Z5073 u86 86),Z1141,Z1141⟩,⟨(R (R u39 Z2000 39) u40 40),Z5990,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u57 Z2914 57),Z6798,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4166 u86 86),(R Z7632 u64 64),(R u1 Z392 1)⟩,⟨Z1308,Z5223,Z1308,Z1308⟩,⟨Z2310,Z6226,Z2310,Z2310⟩,⟨(R u124 Z3099 124),(R Z7000 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4316,(R (R Z7758 u40 40) u64 64),(R u78 Z683 78)⟩,⟨(R u96 Z1539 96),Z5410,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3357,Z7164,Z3357,Z3357⟩⟩,⟨⟨Z944,Z4604,Z944,Z944⟩,⟨(R Z1813 u103 103),Z5583,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2749 117),Z6602,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3582,(R (R Z7352 u64 64) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7422 u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z4648,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5791,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R (R Z6657 u40 40) u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3835,(R Z7540 u40 40),(R u1 Z176 1)⟩,⟨Z1176,(R Z5109 u86 86),Z1176,Z1176⟩,⟨(R u121 Z2126 121),(R Z6058 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z6857 u40 40),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4199,(R Z7676 u40 40),(R Z490 u106 106)⟩,⟨Z1358,Z5290,Z1358,Z1358⟩,⟨Z2401,(R Z6309 u80 80),Z2401,Z2401⟩,⟨(R Z3183 u46 46),Z7065,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z747 79),Z4374,(R Z7797 u40 40),(R u79 Z747 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5473,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2672,(R Z6490 u64 64),Z2672,Z2672⟩,⟨Z3428,(R Z7226 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R Z7450 u80 80),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),Z4702,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5827,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3881,Z7575,(R Z250 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5166 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2212,Z6129,Z2212,Z2212⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6905,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4248,(R (R Z7704 u64 64) u92 92),(R u4 Z555 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5323,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u48 Z2461 48),(R (R Z6348 u64 64) u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3259,(R Z7094 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z843 65),Z4416,(R Z7832 u64 64),(R u65 Z843 65)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),Z5502,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨(R u124 Z2706 124),(R (R Z6532 u64 64) u92 92),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3759,(R (R Z7483 u46 46) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1097,Z4730,Z1097,Z1097⟩,⟨Z1970,Z5903,Z1970,Z1970⟩,⟨Z2898,Z6752,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z345 4),(R Z4124 u86 86),Z7602,(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5200,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6182,Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z6965 u40 40),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4294,(R (R Z7731 u64 64) u92 92),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨Z2582,(R Z6398 u64 64),Z2582,Z2582⟩,⟨Z3321,Z7128,Z3321,Z3321⟩⟩,⟨⟨Z914,Z4507,Z914,Z914⟩,⟨Z1750,Z5560,Z1750,Z1750⟩,⟨(R u53 Z2736 53),Z6562,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3547,(R Z7292 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3793,(R Z7511 u64 64),(R u68 Z160 68)⟩,⟨Z1151,(R Z5082 u86 86),Z1151,Z1151⟩,⟨Z2068,Z6002,Z2068,Z2068⟩,⟨(R u57 Z2920 57),Z6808,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u86 86),(R Z7641 u92 92),(R u65 Z415 65)⟩,⟨Z1319,Z5230,Z1319,Z1319⟩,⟨(R Z2319 u46 46),Z6242,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7015 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4338,(R (R Z7765 u46 46) u64 64),(R u78 Z687 78)⟩,⟨Z1564,Z5417,Z1564,Z1564⟩,⟨Z2635,(R Z6450 u92 92),Z2635,Z2635⟩,⟨Z3375,(R Z7187 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z954,Z4616,Z954,Z954⟩,⟨(R Z1817 u103 103),Z5676,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,Z6618,Z2753,Z2753⟩,⟨Z3587,Z7380,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7431 u80 80),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z4678,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5803,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),(R Z6662 u40 40),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3854,Z7549,(R u1 Z192 1)⟩,⟨Z1180,(R Z5114 u86 86),Z1180,Z1180⟩,⟨(R u42 Z2145 42),Z6074,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2943 121),(R (R Z6870 u40 40) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,Z4219,(R Z7681 u64 64),Z517⟩,⟨Z1378,Z5301,Z1378,Z1378⟩,⟨(R u48 (R u39 Z2406 39) 48),(R Z6320 u80 80),(R u48 (R u39 Z2406 39) 48),(R u48 (R u39 Z2406 39) 48)⟩,⟨Z3206,(R (R Z7071 u80 80) u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z751 79),Z4391,(R Z7805 u40 40),(R u79 Z751 79)⟩,⟨(R u79 Z1595 79),Z5479,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2691 u60 60),(R Z6494 u92 92),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3445,Z7236,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3715,(R Z7458 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4706,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,Z5833,Z1952,Z1952⟩,⟨Z2859,Z6719,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z269 78),Z3885,(R (R Z7582 u40 40) u92 92),(R u78 Z269 78)⟩,⟨(R u96 Z1226 96),(R Z5171 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2219,Z6142,Z2219,Z2219⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z563 4),Z4252,(R Z7715 u92 92),(R u4 Z563 4)⟩,⟨Z1469,Z5331,Z1469,Z1469⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R Z6358 u92 92),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨(R u124 Z3291 124),Z7105,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z859,Z4420,(R (R Z7836 u40 40) u64 64),Z859⟩,⟨(R u65 Z1692 65),Z5523,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2715,Z6538,Z2715,Z2715⟩,⟨Z3506,Z7275,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R (R Z7487 u64 64) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z5058 u86 86),Z1129,Z1129⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨Z2904,(R Z6773 u40 40),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z366 68),(R Z4133 u86 86),(R (R Z7619 u40 40) u46 46),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z5208,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 (R u42 Z2243 42) 48),Z6194,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u121 Z3041 121),(R Z6976 u40 40),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4306,Z7745,(R u78 Z631 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5391,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2599,Z6409,Z2599,Z2599⟩,⟨Z3335,(R Z7139 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z922,Z4512,Z922,Z922⟩,⟨(R Z1763 u106 106),Z5565,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2740 117),Z6570,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3563,(R (R Z7306 u64 64) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R (R Z7518 u46 46) u92 92),(R u68 Z164 68)⟩,⟨Z1155,(R Z5088 u86 86),Z1155,Z1155⟩,⟨(R Z2079 u103 103),(R Z6014 u46 46),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2927 57),(R Z6823 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4181 u86 86),(R Z7656 u46 46),(R u65 Z424 65)⟩,⟨(R Z1335 u92 92),Z5249,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2325,(R Z6270 u40 40),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7026 u40 40) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4350,(R Z7775 u64 64),(R u78 Z697 78)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5425,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2648,Z6462,Z2648,Z2648⟩,⟨Z3386,(R (R Z7198 u46 46) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z964,Z4628,Z964,Z964⟩,⟨(R u4 Z1828 4),Z5685,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),(R Z6628 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3594,(R (R Z7387 u40 40) u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R (R (R Z7438 u40 40) u80 80) u92 92),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z4688,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z5809,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 (R u39 Z2818 39) 53),(R (R Z6670 u40 40) u64 64),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R (R Z7556 u40 40) u64 64),(R u65 Z207 65)⟩,⟨Z1185,(R Z5134 u86 86),Z1185,Z1185⟩,⟨(R (R u42 Z2159 42) u46 46),Z6094,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z2951 57),(R Z6877 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4230,(R Z7687 u64 64),(R u79 Z531 79)⟩,⟨(R Z1389 u92 92),Z5306,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2413,(R (R Z6326 u40 40) u80 80),Z2413,Z2413⟩,⟨Z3211,(R (R Z7078 u46 46) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4401,(R (R Z7814 u46 46) u64 64),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1634 96),Z5484,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2696,(R (R Z6510 u40 40) u92 92),Z2696,Z2696⟩,⟨Z3471,(R (R Z7244 u46 46) u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R (R Z7470 u46 46) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,Z4714,Z1079,Z1079⟩,⟨Z1961,Z5856,Z1961,Z1961⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6730 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z3938,(R (R Z7587 u64 64) u92 92),(R Z302 u15 15)⟩,⟨(R u57 Z1239 57),(R Z5182 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R (R Z6942 u46 46) u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4259,(R (R Z7721 u40 40) u92 92),(R u68 Z581 68)⟩,⟨Z1473,Z5338,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6370,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7115,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z882,Z4490,(R Z7840 u40 40),Z882⟩,⟨Z1706,Z5528,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z6546 u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3533,(R Z7281 u40 40),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3780,Z7493,(R u4 Z147 4)⟩,⟨Z1134,(R Z5067 u86 86),Z1134,Z1134⟩,⟨(R u39 Z1990 39),Z5978,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2908,(R (R Z6787 u40 40) u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z379 68),(R Z4142 u86 86),(R Z7626 u64 64),(R u68 Z379 68)⟩,⟨Z1299,Z5217,Z1299,Z1299⟩,⟨(R u124 Z2276 124),(R Z6218 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3089 124),(R (R Z6986 u40 40) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4311,(R Z7753 u64 64),(R u79 Z637 79)⟩,⟨(R u78 Z1532 78),Z5396,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2608,Z6422,Z2608,Z2608⟩,⟨Z3351,(R (R Z7159 u40 40) u46 46),Z3351,Z3351⟩⟩,⟨⟨Z938,Z4598,Z938,Z938⟩,⟨(R u39 Z1782 39),Z5577,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u117 Z2744 117),(R Z6588 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3570,Z7329,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,Z7523,(R u68 Z168 68)⟩,⟨Z1160,(R Z5096 u86 86),Z1160,Z1160⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2931 121),(R (R Z6833 u40 40) u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4186 u86 86),(R Z7666 u64 64),(R u65 Z431 65)⟩,⟨Z1339,Z5257,Z1339,Z1339⟩,⟨Z2345,(R Z6292 u64 64),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4356,(R (R Z7783 u40 40) u46 46),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 Z1581 96),Z5430,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2660,(R Z6472 u40 40),Z2660,Z2660⟩,⟨Z3413,(R Z7209 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z969,Z4636,Z969,Z969⟩,⟨(R u68 Z1848 68),Z5697,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R Z6638 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3601,(R Z7402 u80 80),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R (R Z7412 u80 80) u92 92),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4645,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5704,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2782 117),(R Z6653 u40 40),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3830,(R Z7533 u40 40),(R u68 Z173 68)⟩,⟨Z1167,(R Z5103 u86 86),Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z6046,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z6850 u40 40),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4195,(R Z7673 u40 40),(R Z461 u14 14)⟩,⟨Z1347,Z5286,Z1347,Z1347⟩,⟨(R u78 Z2384 78),(R Z6304 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3180 u64 64),Z7050,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4366,(R Z7792 u46 46),(R u79 Z744 79)⟩,⟨(R u96 Z1586 96),Z5450,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2666,Z6484,Z2666,Z2666⟩,⟨Z3424,(R Z7221 u40 40),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R (R (R Z7443 u64 64) u80 80) u92 92),(R u65 Z29 65)⟩,⟨(R u53 Z1030 53),Z4694,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,Z5823,Z1931,Z1931⟩,⟨(R u117 Z2833 117),(R Z6694 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,Z3878,(R Z7565 u64 64),Z225⟩,⟨Z1198,(R Z5161 u86 86),Z1198,Z1198⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6899,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4245,(R (R Z7699 u40 40) u92 92),(R u4 Z548 4)⟩,⟨Z1397,Z5315,Z1397,Z1397⟩,⟨(R u79 Z2443 79),(R Z6340 u80 80),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3235 u64 64),Z7086,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4408,Z7824,(R u1 Z814 1)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),Z5498,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨(R u124 Z2703 124),(R Z6522 u92 92),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3493,(R Z7256 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,(R (R Z7477 u40 40) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1092,Z4719,Z1092,Z1092⟩,⟨Z1966,Z5865,Z1966,Z1966⟩,⟨Z2893,(R Z6742 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z335 4),Z3971,Z7597,(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),(R Z5189 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2236,Z6170,Z2236,Z2236⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6957,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z619,Z4290,(R (R Z7727 u46 46) u92 92),Z619⟩,⟨Z1499,Z5359,Z1499,Z1499⟩,⟨Z2560,(R Z6386 u46 46),Z2560,Z2560⟩,⟨(R u124 (R u96 Z3308 96) 124),(R (R Z7124 u46 46) u92 92),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨Z899,Z4500,(R Z7849 u46 46),Z899⟩,⟨(R u42 Z1729 42),Z5555,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2732 53),Z6557,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3540,(R (R Z7289 u46 46) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,Z7504,(R u4 Z157 4)⟩,⟨Z1143,(R Z5076 u86 86),Z1143,Z1143⟩,⟨(R (R u39 Z2001 39) u40 40),Z5994,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u57 Z2916 57),(R Z6800 u40 40),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4167 u86 86),(R (R Z7637 u40 40) u92 92),(R u1 Z396 1)⟩,⟨Z1310,Z5226,Z1310,Z1310⟩,⟨Z2313,(R Z6230 u64 64),Z2313,Z2313⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7003 u40 40),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4322,(R Z7759 u46 46),(R u78 Z684 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5411,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2622,Z6442,Z2622,Z2622⟩,⟨Z3359,(R Z7167 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z948,Z4606,Z948,Z948⟩,⟨(R Z1814 u103 103),Z5586,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2750 117),(R Z6606 u40 40),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3583,(R Z7361 u64 64),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R (R Z7423 u80 80) u92 92),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z4673,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5792,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2805 u86 86),(R (R Z6658 u40 40) u46 46),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z180 1),Z3837,(R Z7542 u46 46),(R u1 Z180 1)⟩,⟨Z1177,(R Z5110 u86 86),Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z6061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),(R Z6862 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,Z4200,(R (R Z7677 u40 40) u64 64),Z493⟩,⟨Z1359,Z5291,Z1359,Z1359⟩,⟨(R u48 Z2402 48),(R Z6310 u80 80),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3198,(R Z7067 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z748 79),Z4376,(R Z7802 u64 64),(R u79 Z748 79)⟩,⟨Z1590,Z5475,Z1590,Z1590⟩,⟨Z2678,(R Z6491 u64 64),Z2678,Z2678⟩,⟨Z3430,(R Z7232 u40 40),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R (R Z7452 u64 64) u80 80),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),Z4703,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1949 u46 46),Z5828,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6708 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z251,Z3882,Z7576,Z251⟩,⟨(R u96 Z1213 96),(R Z5167 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2215,Z6130,Z2215,Z2215⟩,⟨(R u121 Z2977 121),Z6910,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4249,(R (R Z7706 u40 40) u92 92),(R u4 Z557 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5325,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),Z6350,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,⟨Z3260,Z7098,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z845 65),Z4417,(R (R Z7833 u40 40) u46 46),(R u65 Z845 65)⟩,⟨Z1659,Z5504,Z1659,Z1659⟩,⟨(R u124 Z2707 124),Z6533,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3501,Z7269,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3760,(R (R Z7484 u46 46) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z4731,Z1098,Z1098⟩,⟨Z1971,Z5914,Z1971,Z1971⟩,⟨Z2899,(R Z6758 u40 40),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z346 4),(R Z4125 u86 86),Z7609,(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5204,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2240,Z6186,Z2240,Z2240⟩,⟨(R u121 Z3038 121),(R Z6970 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4295,Z7738,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1509,Z5386,Z1509,Z1509⟩,⟨Z2583,(R Z6400 u64 64),Z2583,Z2583⟩,⟨Z3323,(R Z7131 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R Z915 u86 86),Z4509,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1760 u106 106),Z5561,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2737 117),(R Z6565 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3548,(R Z7295 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3795,(R Z7512 u92 92),(R u68 Z161 68)⟩,⟨Z1152,(R Z5084 u86 86),Z1152,Z1152⟩,⟨Z2072,(R Z6006 u40 40),Z2072,Z2072⟩,⟨(R u57 Z2921 57),Z6809,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4171 u86 86),(R (R Z7642 u64 64) u92 92),(R u65 Z418 65)⟩,⟨Z1320,Z5231,Z1320,Z1320⟩,⟨(R Z2320 u46 46),Z6253,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7019,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4339,Z7766,(R u78 Z688 78)⟩,⟨Z1566,Z5419,Z1566,Z1566⟩,⟨Z2636,Z6453,Z2636,Z2636⟩,⟨Z3382,(R (R Z7191 u80 80) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z956,Z4618,Z956,Z956⟩,⟨Z1818,Z5678,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z6620,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3589,(R Z7382 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7432 u80 80),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z4680,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z5805,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u53 (R u39 Z2809 39) 53),(R Z6664 u40 40),(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3861,(R Z7551 u64 64),(R u1 Z193 1)⟩,⟨Z1181,(R Z5129 u86 86),Z1181,Z1181⟩,⟨(R u42 Z2151 42),(R Z6077 u40 40),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2944 121),(R Z6872 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4220,(R Z7682 u46 46),(R Z518 u15 15)⟩,⟨Z1381,Z5302,Z1381,Z1381⟩,⟨(R u48 Z2407 48),(R Z6322 u80 80),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3207,(R Z7073 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4392,(R Z7806 u40 40),(R (R u79 Z752 79) u80 80)⟩,⟨(R u79 Z1596 79),Z5480,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2692 u60 60),(R Z6498 u92 92),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3446,(R Z7237 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R Z7465 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4707,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z5834,Z1954,Z1954⟩,⟨(R (R Z2880 u40 40) u64 64),Z6721,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z277 u86 86),Z3886,(R (R Z7584 u46 46) u92 92),(R Z277 u86 86)⟩,⟨(R u96 Z1228 96),(R Z5178 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,(R Z6145 u40 40),Z2220,Z2220⟩,⟨(R u57 Z3010 57),(R Z6931 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4254,(R (R Z7718 u40 40) u92 92),(R u4 Z564 4)⟩,⟨Z1470,Z5332,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6361,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3292,(R Z7106 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z864,Z4478,(R (R Z7837 u40 40) u46 46),Z864⟩,⟨(R u65 Z1694 65),Z5524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),Z6541,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3527,(R Z7277 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3775,(R (R Z7488 u64 64) u80 80),(R u4 Z144 4)⟩,⟨Z1130,(R Z5059 u86 86),Z1130,Z1130⟩,⟨Z1975,Z5966,Z1975,Z1975⟩,⟨Z2905,Z6776,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z367 68),(R Z4134 u86 86),(R Z7620 u40 40),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5210,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2249 48),Z6202,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u124 Z3083 124),(R Z6978 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4307,(R Z7747 u64 64),(R u78 Z633 78)⟩,⟨(R u96 Z1527 96),Z5392,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2601,Z6410,Z2601,Z2601⟩,⟨Z3337,(R Z7151 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z926,Z4590,Z926,Z926⟩,⟨(R Z1764 u106 106),Z5573,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2741 117),Z6574,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3566,Z7317,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,(R Z7520 u92 92),(R u68 Z165 68)⟩,⟨Z1156,(R Z5090 u86 86),Z1156,Z1156⟩,⟨(R (R Z2080 u103 103) u112 112),Z6018,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2928 57),(R Z6825 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4182 u86 86),Z7657,(R u65 Z427 65)⟩,⟨(R Z1336 u92 92),Z5252,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2332,(R Z6272 u40 40),Z2332,Z2332⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4352,(R Z7776 u40 40),(R u78 Z698 78)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5426,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2649,(R Z6469 u40 40),Z2649,Z2649⟩,⟨Z3388,(R Z7199 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z966,Z4629,Z966,Z966⟩,⟨(R u4 Z1833 4),Z5686,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z6630 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3595,Z7389,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R (R Z7439 u80 80) u92 92),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z4690,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z5810,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R (R Z6672 u40 40) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,Z7558,(R u65 Z208 65)⟩,⟨Z1186,(R Z5136 u86 86),Z1186,Z1186⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6098 u64 64),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6878 u46 46),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4234,(R Z7688 u92 92),(R u79 Z532 79)⟩,⟨(R Z1390 u92 92),Z5308,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u39 Z2415 39),(R (R Z6328 u40 40) u80 80),(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨Z3229,(R Z7079 u80 80),Z3229,Z3229⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4402,(R Z7817 u64 64),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1636 96),Z5486,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u124 Z2697 124),(R (R Z6512 u40 40) u92 92),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3472,(R Z7245 u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R Z7471 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,Z4715,Z1081,Z1081⟩,⟨Z1962,Z5858,Z1962,Z1962⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6733 u80 80),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z315 79),Z3954,Z7588,(R u79 Z315 79)⟩,⟨(R u57 Z1242 57),(R Z5183 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6160,Z2225,Z2225⟩,⟨(R u57 Z3014 57),(R (R Z6945 u64 64) u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4266,(R (R (R Z7722 u40 40) u64 64) u92 92),(R u68 Z587 68)⟩,⟨Z1495,Z5339,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6372,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u96 Z3299 96),(R Z7117 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z885,Z4493,(R (R Z7841 u40 40) u64 64),Z885⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R Z6548 u40 40),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3534,(R (R Z7282 u40 40) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,Z7494,(R u4 Z152 4)⟩,⟨Z1135,(R Z5069 u86 86),Z1135,Z1135⟩,⟨(R u39 Z1995 39),Z5982,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2909,(R (R Z6789 u46 46) u80 80),Z2909,Z2909⟩⟩,⟨⟨(R Z384 u80 80),(R Z4154 u86 86),(R Z7627 u46 46),(R Z384 u80 80)⟩,⟨Z1300,Z5218,Z1300,Z1300⟩,⟨(R u124 Z2278 124),(R Z6220 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3090 124),(R (R Z6988 u46 46) u92 92),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4312,(R Z7754 u40 40),(R u79 Z638 79)⟩,⟨Z1533,Z5406,Z1533,Z1533⟩,⟨Z2609,(R Z6426 u40 40),Z2609,Z2609⟩,⟨Z3352,(R Z7160 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z940,Z4600,Z940,Z940⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨(R u117 Z2745 117),Z6594,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3577,Z7340,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,(R Z7525 u40 40),(R u68 Z169 68)⟩,⟨Z1161,(R Z5097 u86 86),Z1161,Z1161⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6028 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2932 121),(R (R Z6835 u46 46) u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,(R Z4187 u86 86),(R Z7667 u40 40),Z436⟩,⟨(R Z1340 u92 92),Z5277,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2346,(R Z6294 u80 80),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4361,(R Z7784 u40 40),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5445,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2661,Z6474,Z2661,Z2661⟩,⟨Z3417,(R Z7211 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z970,Z4641,Z970,Z970⟩,⟨(R u68 Z1851 68),Z5698,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),Z6644,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3606,(R (R Z7405 u40 40) u80 80),Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35688 ok35688)
