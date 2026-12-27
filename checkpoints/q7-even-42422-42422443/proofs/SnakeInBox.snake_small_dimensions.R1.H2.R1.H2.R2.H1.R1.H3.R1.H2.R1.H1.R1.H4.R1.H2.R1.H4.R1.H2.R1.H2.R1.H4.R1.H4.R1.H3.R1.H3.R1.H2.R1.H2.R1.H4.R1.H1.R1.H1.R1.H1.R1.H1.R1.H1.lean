import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39973 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 936853186164686910) (lf 90117)) (node (lf 125906229436579) (lf 981902375571374166) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441184869865881632) (lf 9150611993433217990732) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1892455) (lf 720658413146865676) (lf 1892455) (lf 1892455))) (node (node (lf 756688309946728580) (lf 3260753) (lf 7010555469509138186272) (lf 756688309946728580)) (node (lf 90673421238059478307651596) (lf 810734801861902366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1144040757645934694) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 891795199121473550) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 3375485) (lf 6936768496512700645414) (lf 14027071633)) (node (lf 12550824083) (lf 917548) (lf 12550824083) (lf 12550824083)) (node (lf 114912791199888) (lf 103364160151612) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859795) (lf 90170020102164) (lf 1859795) (lf 1859795))) (node (node (lf 12617728140) (lf 11678048302) (lf 8560226100085774745656) (lf 12617728140)) (node (lf 105016045559987) (lf 113261777895476) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357895706) (lf 936845487771353136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000063164) (lf 720660612841209882) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1138823) (lf 3457325) (lf 127553416003676) (lf 1138823)) (node (lf 11745419427) (lf 15436144742) (lf 11745419427) (lf 11745419427)) (node (lf 13758931139) (lf 9298185947122674466894) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 6493992581253686394892) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3195229) (lf 7674701306558673305632) (lf 1155085)) (node (lf 105015240155303) (lf 10604118046) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062963875027697860) (lf 1022439170599796748) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484325) (lf 6936696425724523053070) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 783713205641134110) (lf 1153022671488221232) (lf 14429659287)) (node (lf 103366241173668) (lf 98967723868206) (lf 103366241173668) (lf 103366241173668)) (node (lf 14698569875) (lf 1022431474957811738) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 792721498568917012) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014166282395) (lf 918833289090400308) (lf 1153043563014766652) (lf 105014166282395)) (node (lf 8389107771) (lf 136351522422836) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451415) (lf 1022421581634715708) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099197104318) (lf 828750302433181728) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1155205) (lf 3391803) (lf 7010555466210603302938) (lf 1155205)) (node (lf 11342766245) (lf 1135032458745249797) (lf 11342766245) (lf 11342766245)) (node (lf 1035941177349128326) (lf 1144031961552912470) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807456308923179341512744) (lf 7674674273965792755724) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96216999387275) (lf 3457383) (lf 8560226086891635212320) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 963865983540641836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1022431474152505358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 7010555459613533536270) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458905) (lf 1134993976576671774) (lf 1153025970023153712) (lf 12416458905)) (node (lf 855785096216887446) (lf 963865985285799982) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804653084887) (lf 1044959918857977888) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496542763149099064) (lf 828759092217905172) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 122608365592727) (lf 1135006071204577332) (lf 140750776664134) (lf 122608365592727)) (node (lf 8523341883) (lf 9298086856935755857978) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612319) (lf 1022431477910601798) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178761) (lf 90170020560932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3293509) (lf 936833391063072794) (lf 204817)) (node (lf 3959808043) (lf 837756396002181150) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 136354877866086) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 1153049057351761932) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3482023) (lf 7674692301558441803812) (lf 3288473615)) (node (lf 97318457376912) (lf 13690830892) (lf 97318457376912) (lf 97318457376912)) (node (lf 8191291231262545068174) (lf 124807320944660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958547) (lf 1153025967741452302) (lf 958547) (lf 958547))) (node (node (lf 14698111115) (lf 1105964) (lf 1153043562209460272) (lf 14698111115)) (node (lf 16711622809) (lf 9298194936729743179822) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882121) (lf 1022413883576811558) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040507) (lf 1044938474622779412) (lf 1040507) (lf 1040507))) (node (node (lf 2617548835) (lf 1144016568860000314) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 1144016568390123578) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 675618018826502156) (lf 1859779) (lf 1859779)) (node (lf 3293455) (lf 1044931880640380976) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3227941) (lf 936856484699570244) (lf 286727)) (node (lf 8412526037914533249156) (lf 1026938371710943318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 1144026463994773580) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 855766401968226316) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5033271307) (lf 3178841) (lf 8560081971703559094304) (lf 5033271307)) (node (lf 26941189349415) (lf 8412553054010376405022) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132727140365) (lf 124803965157388) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 1044917586452348942) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812111379) (lf 3473789) (lf 1153022670817132582) (lf 1812111379)) (node (lf 31339638464533) (lf 125351842578476) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 124808529625168) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 108861718052884) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121435) (lf 95666438012974) (lf 8560289150480558047288) (lf 34636831121435)) (node (lf 103916399648923) (lf 9150512901047276126260) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 140754334122032) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902398014) (lf 846761402407813146) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204363) (lf 3408175) (lf 140753058840680) (lf 1204363)) (node (lf 8486285992611741450374) (lf 16644087928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 9371981930616901648462) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 7674593209172499939340) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797121270329483268) (lf 3162463) (lf 1153025968949411872) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 8486529181489698734110) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062962225558880396) (lf 124804637245454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 8191075022739054264334) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 927828393717252126) (lf 7674692308155511570480) (lf 14429708439)) (node (lf 12416606359) (lf 102266258800686) (lf 12416606359) (lf 12416606359)) (node (lf 14497235140) (lf 1022408385615937568) (lf 14497235140) (lf 14497235140)) (node (lf 2040055) (lf 87967104499732) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326807) (lf 12080021509) (lf 8191291221909447508030) (lf 122606352326807)) (node (lf 4094074925) (lf 1026919678603984948) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451359) (lf 936852083230507068) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304291885304) (lf 891800697216483360) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 122887) (lf 3522875) (lf 1153018271965249562) (lf 122887)) (node (lf 11879653541) (lf 126451354222599) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 136354072559706) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659625) (lf 1153024868095590412) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 96217938911371) (lf 3342697) (lf 1153043561135718432) (lf 96217938911371)) (node (lf 3288719401) (lf 1116988373152940076) (lf 3288719401) (lf 3288719401)) (node (lf 122609573945543) (lf 140752723230734) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040714415) (lf 8191147080333092323342) (lf 16040714415) (lf 16040714415))) (node (node (lf 50029859659795) (lf 98964972404780) (lf 1153029268558086192) (lf 50029859659795)) (node (lf 1107989974287171734) (lf 125356003328046) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804250415255) (lf 1022408385884373028) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 96763197653012) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191210140627843104918) (lf 963872583899070522) (lf 999913472794525776) (lf 8191210140627843104918)) (node (lf 34638576082975) (lf 9298122885732774887482) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699514015) (lf 140752723689542) (lf 140202699514015) (lf 140202699514015)) (node (lf 3293449) (lf 828753600968065062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598041) (lf 3227975) (lf 6789140497428692369440) (lf 598041)) (node (lf 12550791339) (lf 1035914782559272990) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 16912449648) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 792711602964168718) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3391859) (lf 8191210142822503530532) (lf 5435957261)) (node (lf 1466419) (lf 1144026463994478636) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 15234465812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 1153030365788028942) (lf 974899) (lf 974899))) (node (node (lf 120409073901723) (lf 126452897726508) (lf 8560136028093227171896) (lf 120409073901723)) (node (lf 1531963) (lf 7896044232040197341236) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 1022431475763118118) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089211) (lf 140750239547412) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 1026932871938015239) (lf 12013838499) (lf 12013838499)) (node (lf 4228358193) (lf 119860458373196) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 8190993956846249820172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 882806692101259320) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 972891878788366416) (lf 548875)) (node (lf 10846892702916925472774) (lf 14630821978) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1613893) (lf 9298140911126400680014) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 140747555831820) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476770955) (lf 3342681) (lf 828750298540867616) (lf 11476770955)) (node (lf 34637770743823) (lf 8043699237328807100446) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939107644646129676) (lf 1022407284762116108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 7010456380421731205134) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 3383707) (lf 1153049059096592422) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1144040757645852716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761491) (lf 1022405086678351898) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 122055857782804) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030448159) (lf 1135002772669693998) (lf 1153025970828460092) (lf 52231030448159)) (node (lf 9224227824150620029098) (lf 963869283820683316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 936849884207251512) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358953183) (lf 936833394955386906) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597587) (lf 3375413) (lf 7231844337501482516506) (lf 1597587)) (node (lf 3825541159) (lf 16912539772) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 14362214486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 7231916387398939181068) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918813498284261508) (lf 3375461) (lf 8191237162221244547104) (lf 918813498284261508)) (node (lf 105015105904783) (lf 9371972897029367824414) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139599) (lf 1022408384407977998) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 738668410388643854) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410069) (lf 10604290078) (lf 8560136023695180660784) (lf 3825410069)) (node (lf 12416508055) (lf 918829989012013102) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587207) (lf 1022420480244023328) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 828752495148040212) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421577519247) (lf 1026919680013271092) (lf 1153043563148984382) (lf 87421577519247)) (node (lf 12685107381) (lf 9372080995515052818484) (lf 12685107381) (lf 12685107381)) (node (lf 69825364353055) (lf 1044938474623098940) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249042680) (lf 999887088273571872) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1237127) (lf 3473729) (lf 1153022670011826202) (lf 1237127)) (node (lf 15637815465) (lf 138547391594608) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 9298185953719744233562) (lf 5973286981) (lf 5973286981)) (node (lf 128108541542568) (lf 1153029266142167052) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6420178585566483398790) (lf 3457387) (lf 7231916400593078714404) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 918833285130780716) (lf 3288702993) (lf 3288702993)) (node (lf 122609573945487) (lf 124805307432980) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992464) (lf 8560117990604973473806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10404368998033136959498) (lf 102263507337260) (lf 936845485690978352) (lf 10404368998033136959498)) (node (lf 3825639449) (lf 138550143057966) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1022425978070679588) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 846777889042399252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1318945) (lf 12482723847) (lf 1153043564893814872) (lf 1318945)) (node (lf 12819325103) (lf 126456320278586) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915530023070) (lf 1130531063778312272) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244301) (lf 846773497035718704) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3457357) (lf 8560027928508030550048) (lf 1253511)) (node (lf 837765199679471754) (lf 7527055295275178770462) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893198019) (lf 139654889193596) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 693636815516811278) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3375481) (lf 1153029267752779812) (lf 9731956877)) (node (lf 1482931) (lf 1117005965339246636) (lf 1482931) (lf 1482931)) (node (lf 62127843418185) (lf 17181728788) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 1153040261392826382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797005) (lf 136347495268359) (lf 8560145035292481929272) (lf 10805797005)) (node (lf 34638576115755) (lf 9150422829054728552500) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043033) (lf 1022418282294476848) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675347548) (lf 114355383959572) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8338730055520019054755) (lf 1135019265209892940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228259873) (lf 125358016593996) (lf 4228259873) (lf 4228259873)) (node (lf 130307766132901) (lf 747674506507747340) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162395) (lf 1044936278686892088) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 140751448227920) (lf 1138821)) (node (lf 10847144907794593103878) (lf 15301640199) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 136353267253326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 6789122472035066576908) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3473755) (lf 7674692299359418548256) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 8486466131094915432478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 846753702403866636) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 1153006176531857422) (lf 7315693613) (lf 7315693613))) (node (node (lf 1243006692703223812) (lf 3506559) (lf 7674674293757002055728) (lf 1243006692703223812)) (node (lf 103916265447589) (lf 7527082325669036064814) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 1022418280818081818) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 792718200033984532) (lf 8121147495) (lf 8121147495))) (node (node (lf 52231030431759) (lf 837768495797583924) (lf 8560226102284798001212) (lf 52231030431759)) (node (lf 9224227823600260169882) (lf 9298140896832749518900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 191323345494106) (lf 1130531062167699512) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304358756543) (lf 140747824349210) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106501) (lf 3522869) (lf 7674584209669826576410) (lf 106501)) (node (lf 7046766629) (lf 125353251962980) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 9298185951520720978006) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 8191147079233580695564) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370651179753903570950) (lf 3539301) (lf 8560181050895361425440) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 9372062969021915398174) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534031) (lf 1022420479036063758) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523735119) (lf 7674593210272011567118) (lf 8523735119) (lf 8523735119))) (node (node (lf 5973155865) (lf 86870344990750) (lf 7969849220534656024624) (lf 5973155865)) (node (lf 12013854871) (lf 8486430111093989425198) (lf 12013854871) (lf 12013854871)) (node (lf 12618104422856248672326) (lf 1130517866417356832) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66527500640313) (lf 1044925280483049492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606218076303) (lf 98965107114036) (lf 1153043563551637572) (lf 122606218076303)) (node (lf 138551150198964) (lf 8043708259921224646714) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699612375) (lf 936853182742134846) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 828752501456437284) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3178821) (lf 8191210137324945391642) (lf 204807)) (node (lf 3154485291) (lf 1135043454465704056) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 136354743648356) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1153035863212032012) (lf 909421) (lf 909421))) (node (node (lf 7600842271574514024582) (lf 3375473) (lf 7674674287159932289060) (lf 7600842271574514024582)) (node (lf 7583703057) (lf 12482723884) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 124806381305876) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488242360368) (lf 7305766415188206534670) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14698143899) (lf 119855827861548) (lf 1153040263674527792) (lf 14698143899)) (node (lf 12416622761) (lf 9150611976940543574062) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 1022439172210409508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315055288) (lf 140749836845076) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805829785) (lf 102263641997370) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866543) (lf 139650460008506) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 140754334498910) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 936845489583292464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3490127) (lf 8560036935707285307424) (lf 1384581)) (node (lf 33538124849165) (lf 9371729702649489375262) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 9371981942711529554020) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 828744804338171918) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 3473785) (lf 1153035864822644772) (lf 10805715085)) (node (lf 1532083) (lf 1144031961552699436) (lf 1532083) (lf 1532083)) (node (lf 12396716465226540187664) (lf 124805576835108) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023603) (lf 1153043559927758862) (lf 2023603) (lf 2023603))) (node (node (lf 103364831690892) (lf 837765197262700590) (lf 1153029269094957112) (lf 103364831690892)) (node (lf 94905178124558541550665754) (lf 8412634130898297126964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189211) (lf 855780692867924016) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304224653501) (lf 127550328897556) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274378863047984037892) (lf 13825531982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3825606689) (lf 138552156323916) (lf 3825606689) (lf 3825606689)) (node (lf 1062977070778040484) (lf 936825693675880460) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408159) (lf 999902481436360764) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 104463671722046) (lf 548869)) (node (lf 125906229469349) (lf 14362386518) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 9371972922318135263308) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 738672811656380428) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3342673) (lf 7674638256163890004000) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 9150395795362336374814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458688525) (lf 9372063008604333998182) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056395) (lf 936831195395260430) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 3391869) (lf 8560081975002093977638) (lf 14027202705)) (node (lf 1482805) (lf 16643981356) (lf 1482805) (lf 1482805)) (node (lf 114912791199888) (lf 124807187447868) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859763) (lf 96767089967124) (lf 1859763) (lf 1859763))) (node (node (lf 12617777292) (lf 1026916379263352837) (lf 1153035866164822072) (lf 12617777292)) (node (lf 105016045559979) (lf 8412643138097551884340) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584816600607743361050) (lf 1044959919931719728) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 738675011350724634) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204359) (lf 3506477) (lf 17181098076) (lf 1204359)) (node (lf 127005338427555) (lf 1089648) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 1035941171509903438) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 7674584201973245181964) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3244381) (lf 855771896305139744) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 136350046027806) (lf 97318524477583) (lf 97318524477583)) (node (lf 936861435992506508) (lf 1044959917515800588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676941) (lf 7010483402019495477262) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671546515) (lf 810734803405406238) (lf 7010609521500759752752) (lf 10671546515)) (node (lf 103366442524836) (lf 8412526041208705155118) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564352197) (lf 1044959918455324698) (lf 14564352197) (lf 14564352197)) (node (lf 17114800375) (lf 828750296124751892) (lf 17114800375) (lf 17114800375))) (node (node (lf 122606352326811) (lf 927840488345157684) (lf 1153049060572987452) (lf 122606352326811)) (node (lf 33539064504365) (lf 138550545711156) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 882808887701962812) (lf 52232909938719) (lf 52232909938719)) (node (lf 9408965512754617893054) (lf 846764700942696480) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1351813) (lf 3440955) (lf 7674638252865355120666) (lf 1351813)) (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575395639430) (lf 125358956118106) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 8560117989505461846028) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938927759) (lf 3211625) (lf 1153035864554209312) (lf 96217938927759)) (node (lf 1450033) (lf 11677319212) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 124804099964942) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 7231916388498450808846) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563942553) (lf 95666437472300) (lf 7674728336952530599984) (lf 14563942553)) (node (lf 1107989974287270054) (lf 9298122879135705120814) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881943) (lf 1130531060557086752) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956300009) (lf 846773490995822612) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 122608365592719) (lf 1144013270325116980) (lf 1153043563685855302) (lf 122608365592719)) (node (lf 4228243487) (lf 117660227125306) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579599) (lf 1022435875957178438) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211529) (lf 999889287296827428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3342661) (lf 1153035864151556122) (lf 335889)) (node (lf 3959775267) (lf 927828389891768350) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 138553901154406) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 82472901705742) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3506545) (lf 8560136017098110894116) (lf 5435957263)) (node (lf 11879694480) (lf 112157702848556) (lf 11879694480) (lf 11879694480)) (node (lf 8781587041621250719886) (lf 124807857881108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 1153029266276384782) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 125351036813317) (lf 1153049059767681072) (lf 14698373275)) (node (lf 136901614280873) (lf 1135002771931398190) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882073) (lf 846767996055027750) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007707) (lf 140750105313300) (lf 1007707) (lf 1007707))) (node (node (lf 3422855203) (lf 13691297868) (lf 3422855203) (lf 3422855203)) (node (lf 140200551768223) (lf 9372062984415078187066) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859747) (lf 5903597691702104670220) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 140749300744240) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 140750642921540) (lf 548871)) (node (lf 1026919682161262724) (lf 1026938369496236039) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13624729795) (lf 117661569302606) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 891795198987255820) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1812062219) (lf 3211609) (lf 1153018272367902752) (lf 1812062219)) (node (lf 26941189349391) (lf 837756399626174494) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458639373) (lf 124804637229068) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 140747555848206) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 3506557) (lf 1153024869840420902) (lf 5570207763)) (node (lf 33538661720085) (lf 1144039658134208556) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 127558583763048) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 114359276273684) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 95666572230702) (lf 1153043562746331192) (lf 52229017165851)) (node (lf 103916399583387) (lf 9298086853637220974644) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868874) (lf 846777891659677752) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544365527102) (lf 855768601662570522) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335435) (lf 3457327) (lf 6493974574551758274586) (lf 1335435)) (node (lf 1384489) (lf 16644104312) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6789194529629104635916) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940491) (lf 3277151) (lf 7305793446681575456800) (lf 9731940491)) (node (lf 131403519221903) (lf 1026907583976079390) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 1022401787338113038) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211047) (lf 1153009475066789902) (lf 7584211047) (lf 7584211047))) (node (node (lf 7895918115861830975622) (lf 963857190736281630) (lf 7969840213335401267248) (lf 7895918115861830975622)) (node (lf 12819308711) (lf 837765195719196718) (lf 12819308711) (lf 12819308711)) (node (lf 1720516) (lf 1022413883174158368) (lf 1720516) (lf 1720516)) (node (lf 17114783975) (lf 999887084514967572) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282383) (lf 12080685108) (lf 8560226103384309628990) (lf 105014166282383)) (node (lf 8389107765) (lf 9298194940028278063156) (lf 8389107765) (lf 8389107765)) (node (lf 69825364418639) (lf 1022431477239513148) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304291885304) (lf 936836693490270240) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 319495) (lf 3350935) (lf 7010591495007622332442) (lf 319495)) (node (lf 12416524453) (lf 126452897808486) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 138553095848026) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 7674701295563557027852) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124955787) (lf 3359083) (lf 1153049058693939232) (lf 113810124955787)) (node (lf 3288719377) (lf 1135002771930857516) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 140754333843470) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913457) (lf 8560081961807954444302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738740763) (lf 98959536521223) (lf 7674737344151785357360) (lf 50031738740763)) (node (lf 1107989973884518550) (lf 126455514972206) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609976631447) (lf 1022418281489170468) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775325369) (lf 999895880608120852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8191210140627843104910) (lf 981886982408585274) (lf 140751447752784) (lf 8191210140627843104910)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915530088654) (lf 1022435876628267088) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326217) (lf 1044926383082242086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3260743) (lf 6936714450018637217824) (lf 598057)) (node (lf 11745452171) (lf 86868935147550) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 17046683760) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 882783596853755918) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3424627) (lf 7674728330355460833316) (lf 3288604689)) (node (lf 3959857203) (lf 13825065004) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 124809468690452) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 8191291195521168441358) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 8926396460) (lf 1153024871048380472) (lf 120409073868947)) (node (lf 34638710399027) (lf 102266661453876) (lf 34638710399027) (lf 34638710399027)) (node (lf 1549304248486395928) (lf 1044959919260631078) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2056411) (lf 936856480001851412) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 1026932874287022156) (lf 11476983971) (lf 11476983971)) (node (lf 4228358177) (lf 8412697194487219961932) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 1152999579327774732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 936849887629803576) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 114359276372048) (lf 286739)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505150531) (lf 125358150811726) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288167) (lf 6493947545257412608012) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624254603) (lf 3359067) (lf 8191183119025716002848) (lf 13624254603)) (node (lf 34637770711055) (lf 112160789856286) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 1022408384273760268) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 7674539167076483022862) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 3408255) (lf 6936804530807277813808) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 138546787516460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794259) (lf 1022407285701640218) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 127553416003604) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 1144009971790233646) (lf 1153029269363392572) (lf 34636696870927)) (node (lf 9224227824150620029082) (lf 9298122882434240004148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 1022431476971077688) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953151) (lf 84672462422042) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597603) (lf 3391797) (lf 7674566195271317061658) (lf 1597603)) (node (lf 7046766631) (lf 17046683653) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 136353804124246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 7305703363693911605260) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3391845) (lf 8560172043696106668064) (lf 1171471)) (node (lf 105015105872015) (lf 1035914783230836766) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 1022413881966198798) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 8191093037137563779086) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893717) (lf 10603446279) (lf 1153024870511509552) (lf 5972893717)) (node (lf 16577405079) (lf 9150503890549486485550) (lf 16577405079) (lf 16577405079)) (node (lf 52232775721031) (lf 1022421579755667488) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023655) (lf 882795691481792532) (lf 2023655) (lf 2023655))) (node (node (lf 105014032031895) (lf 1026919677798285319) (lf 1153030369411907652) (lf 105014032031895)) (node (lf 139100906021045) (lf 112162668904506) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913148743045081579550) (lf 1044959920737026108) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162371) (lf 1044923084547358752) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3506497) (lf 7010609509406131847194) (lf 1368199)) (node (lf 15637881001) (lf 138547525812336) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 1144034160576168026) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425576) (lf 1153030365653811212) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7600770206283894702214) (lf 3506539) (lf 7674638258362913259556) (lf 7600770206283894702214)) (node (lf 7583703085) (lf 927840484519739436) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 137999446966292) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992432) (lf 1153022669206519822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671579283) (lf 102263641554988) (lf 8191291214212866113584) (lf 10671579283)) (node (lf 8120639541) (lf 139649654702126) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 936838889090973732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 855785088431357972) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846489) (lf 12483354682) (lf 140753058463836) (lf 2214846489)) (node (lf 12819325087) (lf 12483166266) (lf 12819325087) (lf 12819325087)) (node (lf 1144036915261587614) (lf 140752723771472) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3260685) (lf 855780696290476080) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3408207) (lf 1153011675298037792) (lf 1384583)) (node (lf 33538393350181) (lf 95668115193886) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 1035953266137808996) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 720658413281083406) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 3408249) (lf 8560181053094384680996) (lf 10805715087)) (node (lf 12550840499) (lf 14362001452) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 17181925396) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 999877188910809102) (lf 2056439) (lf 2056439))) (node (node (lf 12684894363) (lf 138547391594540) (lf 1153025970560024632) (lf 12684894363)) (node (lf 34638576050203) (lf 9297996781644673400884) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 846773493613166640) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 1044949469739221012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 963883579015348302) (lf 1351717) (lf 1351717)) (node (lf 4094107697) (lf 126457528238156) (lf 4094107697) (lf 4094107697)) (node (lf 128108474179749) (lf 792710503452540940) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195163) (lf 140749837615160) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1044953870872936536) (lf 1204357)) (node (lf 11342766243) (lf 15301927012) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 138552290541646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 7010483400919983849484) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476885643) (lf 3490139) (lf 8191201133424225517600) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 119857371365406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 1022421578413490188) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 6125039686479826386958) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 828759094633889840) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 7600869301964008489006) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134467) (lf 846761398985261082) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 855768595756695572) (lf 8121147479) (lf 8121147479))) (node (node (lf 86441664369572614550798350) (lf 918833285130780677) (lf 1153035866433257532) (lf 86441664369572614550798350)) (node (lf 1548349) (lf 125356405981236) (lf 1548349) (lf 1548349)) (node (lf 191323345494092) (lf 140752723574840) (lf 191323345494092) (lf 191323345494092)) (node (lf 9445881521099734106334) (lf 738678309885607968) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 172037) (lf 3309881) (lf 1153011674895384602) (lf 172037)) (node (lf 3825606697) (lf 125351842578439) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1035945569556414550) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 8560081960708442816524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723237347941498886) (lf 3359079) (lf 1153030366995988512) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 810743593928343596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 1022421578547707918) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 1153012773601722382) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780631) (lf 86870479208478) (lf 855780692398161968) (lf 10805780631)) (node (lf 12819161239) (lf 9298086850338686091310) (lf 12819161239) (lf 12819161239)) (node (lf 122610110882003) (lf 1022435873407041568) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164312) (lf 140748494503956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122608365592731) (lf 1116991672560844852) (lf 1153035867104346182) (lf 122608365592731)) (node (lf 1564735) (lf 113262180548666) (lf 1564735) (lf 1564735)) (node (lf 122610245099679) (lf 1022431477373730878) (lf 122610245099679) (lf 122610245099679)) (node (lf 3514795) (lf 846766899965952036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 3195205) (lf 8560145018799807512602) (lf 335879)) (node (lf 3020251171) (lf 1144050653250650119) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 138553766936676) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 1153040261258608652) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3408241) (lf 828752497564123172) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1116994970222805036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439662223) (lf 124806918242324) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312604388730732592) (lf 7674701296663068655630) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 360453) (lf 1044931877553274928) (lf 12550627475)) (node (lf 12416622745) (lf 9298185929530488422446) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 1044959919126413348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531562716496056) (lf 855787287454646292) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805829777) (lf 1116994971095728186) (lf 10805829777) (lf 10805829777)) (node (lf 140200551866527) (lf 1026922977138868282) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 140753059471464) (lf 811043) (lf 811043)) (node (lf 3211535) (lf 972874286602321968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253521) (lf 3178833) (lf 1153012774809681952) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 6862999530218191224862) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8043708269824413548682) (lf 1144039658134306916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 846759202847686670) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3539321) (lf 999889283538714660) (lf 11879456909)) (node (lf 1466531) (lf 14630469676) (lf 1466531) (lf 1466531)) (node (lf 12396716465226405969936) (lf 124805711052838) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056419) (lf 1153049057485979662) (lf 2056419) (lf 2056419))) (node (node (lf 10738679948) (lf 927837189676056622) (lf 7674737348549831868472) (lf 10738679948)) (node (lf 94905178124558541550600218) (lf 918833287546896436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909840411) (lf 1022425978875985968) (lf 52232909840411) (lf 52232909840411)) (node (lf 140754468946156) (lf 17180622868) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 88255274414891845003001860) (lf 113258624057422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441185969646010416) (lf 139651667968076) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8707908163813707907236) (lf 1044912086343385100) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178785) (lf 1044938477710147644) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 1044939577221775422) (lf 90119)) (node (lf 810740302977712260) (lf 14362402902) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4765294659) (lf 1035940071998275660) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 792716007184924684) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1006739467) (lf 3424599) (lf 792721501521838112) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 9371756724247253647390) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 138001326563388) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 82472902295566) (lf 2056363) (lf 2056363))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 1153018272770555942) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 16912449580) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027440272) (lf 124807321665598) (lf 14027440272) (lf 14027440272)) (node (lf 1728691) (lf 101165136543764) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 1026916379263352839) (lf 1044936275599786040) (lf 1302559)) (node (lf 105016045559963) (lf 8486430114392524308532) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 140749300326448) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 792718206879268890) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335431) (lf 3522861) (lf 1044957169407819870) (lf 1335431)) (node (lf 15503515811) (lf 917511) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 9150621001731984375886) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 8191093036038052151308) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797105876965343236) (lf 3277149) (lf 8191210140623480274976) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 138549069316126) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 140754333827084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 7231844330904412749838) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171532435) (lf 837756401169678366) (lf 7231970450385677025328) (lf 118208171532435)) (node (lf 12819308723) (lf 8486313017503677579310) (lf 12819308723) (lf 12819308723)) (node (lf 14497235140) (lf 140754333941786) (lf 14497235140) (lf 14497235140)) (node (lf 16712130791) (lf 846764694902669332) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521357582479) (lf 963869285229969460) (lf 7674737351848366751806) (lf 88521357582479)) (node (lf 68723570860085) (lf 139650057355316) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451407) (lf 891816086956720188) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304359002361) (lf 855771900197453856) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1613957) (lf 3473723) (lf 792718202986954778) (lf 1613957)) (node (lf 12416524455) (lf 1135032458745249799) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575865442438) (lf 126458467762266) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108807751488355205487591464) (lf 1153022669072302092) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113810124972175) (lf 3228009) (lf 1153040262600785952) (lf 113810124972175)) (node (lf 3288719405) (lf 1035923578652311596) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945547) (lf 1022439170734014478) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718415) (lf 7674638246268285353998) (lf 17114718415) (lf 17114718415))) (node (node (lf 14564139161) (lf 95666571690028) (lf 882802290162434096) (lf 14564139161)) (node (lf 1107989974287270038) (lf 119858445107246) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804250415303) (lf 140752723378208) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956299993) (lf 855780690384781332) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7010483411371519295630) (lf 918836587491065914) (lf 1153049061244076102) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 963872582355566650) (lf 8523341871) (lf 8523341871)) (node (lf 122609976598687) (lf 1022439174492110918) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227913) (lf 1044925283570614308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3162439) (lf 1153049058291286042) (lf 598033)) (node (lf 3959775243) (lf 963857187447603230) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 139653412798566) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 720654007852498958) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3539313) (lf 1153024869706203172) (lf 2214731789)) (node (lf 97318457376912) (lf 1117004865827602476) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125297806) (lf 114355853721620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 7674737325460087685134) (lf 974947) (lf 974947))) (node (node (lf 102815008776339) (lf 125353251864620) (lf 7674692312553558081592) (lf 102815008776339)) (node (lf 136901614280857) (lf 1144009971320356910) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549287205854838808) (lf 1022425978204897318) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007675) (lf 936853181466918932) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 13691314252) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 113263388508236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 6493893502061884063756) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 846777895082229816) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 999907978994499654) (lf 155659)) (node (lf 1026919682362613892) (lf 117656670568534) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14161600707) (lf 963883577471844430) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 936831195261042700) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9597722763) (lf 3227993) (lf 6936804522011184791584) (lf 9597722763)) (node (lf 26941189316623) (lf 9150422816960100646942) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 1022401787203895308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 5903651735997144842254) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 3539325) (lf 7674701309857208188966) (lf 10403111059)) (node (lf 64324987297813) (lf 126451354222636) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107586627) (lf 17181728918) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 118757322850324) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 1116988373152940039) (lf 1153049060304551992) (lf 34636831121423)) (node (lf 105015911276699) (lf 117659824472116) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868826) (lf 1022420481854636088) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457101795695841518534718) (lf 882790199426842650) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3522863) (lf 6789122479731647971354) (lf 1597579)) (node (lf 2751782949) (lf 16912523388) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 125358687682646) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 6936768482219049484300) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758472331) (lf 3318163) (lf 7674728328156437577760) (lf 13758472331)) (node (lf 105015105904807) (lf 9150611968144450551838) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 1022405085873045518) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 6493992582353198022670) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 981871589245796382) (lf 846773493143404592) (lf 1253401)) (node (lf 12819308695) (lf 9371783754641110941742) (lf 12819308695) (lf 12819308695)) (node (lf 1769668) (lf 1022418281220735008) (lf 1769668) (lf 1769668)) (node (lf 17114783959) (lf 1044923081459761172) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606352326799) (lf 12080021511) (lf 1153035866567475262) (lf 122606352326799)) (node (lf 8389107757) (lf 9371981916323250487348) (lf 8389107757) (lf 8389107757)) (node (lf 52232641437727) (lf 972880880249536572) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249059068) (lf 972865490509299744) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 581639) (lf 3375425) (lf 7674674281662374150170) (lf 581639)) (node (lf 15637749925) (lf 1135033558861054054) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 139652607492186) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 8560145011103226118156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198697611) (lf 3391851) (lf 6936768495413189017636) (lf 113811198697611)) (node (lf 7583703087) (lf 1144009971319816236) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 15234940948) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722499121) (lf 1153018271159943182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 50031738707987) (lf 98965106622508) (lf 8560181059691454447664) (lf 50031738707987)) (node (lf 1515577) (lf 11677859886) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 846766896543399972) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185305) (lf 1044931877552914452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8191210140627843072142) (lf 12482723845) (lf 1153043564356943952) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 9298140900131284402234) (lf 69823216705567) (lf 69823216705567)) (node (lf 1004422578034032798) (lf 1022439175163199568) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178765) (lf 140748629655590) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 7674584212968361459744) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 1144001175226777630) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 138555109113976) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 936826793187508238) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 3539315) (lf 8191237164420267802660) (lf 5436088337)) (node (lf 3959840803) (lf 1026933971449659436) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434573) (lf 127558583386132) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 8560226076996030562318) (lf 811059) (lf 811059))) (node (node (lf 120409073868939) (lf 9060614188) (lf 7305766438277950718008) (lf 120409073868939)) (node (lf 34638710399003) (lf 8412553066105004310580) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 140752723427366) (lf 16711885015) (lf 16711885015)) (node (lf 2056379) (lf 936857579513495572) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 112159112429644) (lf 12013854883) (lf 12013854883)) (node (lf 4228325425) (lf 8486484170782192386124) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 82472767488012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 101165136838712) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 999913476552638544) (lf 548899)) (node (lf 10847144904496058220550) (lf 119855693824090) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 126457662455886) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 7674539165976971395084) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3391835) (lf 8560118000500578123808) (lf 10403045515)) (node (lf 91276186993368266130636814) (lf 113260301500446) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082829) (lf 1022413881831981068) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 693632414114856974) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 3441023) (lf 7010591507102250238000) (lf 14161240211)) (node (lf 103916265447603) (lf 139646433361964) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728707) (lf 1022408385213284378) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 17181098004) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915343) (lf 1144009971924451374) (lf 8560181066288524214332) (lf 52228882915343)) (node (lf 9224227824150619963546) (lf 119858847760436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 1130517868027969592) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358887647) (lf 999883789738688538) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8191075029336124031002) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 17046741118) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 138552827412566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 7674638245168773726220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863667727) (lf 3424613) (lf 1153029267484344352) (lf 43433863667727)) (node (lf 131403384938639) (lf 9150620975343705309214) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 1022418280012775438) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1153011674090078222) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825475609) (lf 10604306462) (lf 7305766433879904206896) (lf 3825475609)) (node (lf 12819259559) (lf 9371864819434403758126) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038939215151174) (lf 1022425977802244128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 936838887815544852) (lf 2023639) (lf 2023639))) (node (node (lf 122606218076311) (lf 1035926879268028468) (lf 1153035866970128452) (lf 122606218076311)) (node (lf 16980091067) (lf 918836586081779770) (lf 16980091067) (lf 16980091067)) (node (lf 12913288357382577569822) (lf 140750105632828) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195139) (lf 140748227002400) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3522881) (lf 7674692296060883664922) (lf 1630343)) (node (lf 8560118009301034123428) (lf 139646903238768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973352521) (lf 126459138850916) (lf 5973352521) (lf 5973352521)) (node (lf 136355080093864) (lf 936825694481678348) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 7600842263877932630150) (lf 3539307) (lf 8560081973902582349860) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 12080021548) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609439695047) (lf 124805575901204) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225344864161882050265136) (lf 7674692289463813898254) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10671579275) (lf 112159246352428) (lf 8560226095687728234544) (lf 10671579275)) (node (lf 66524279119913) (lf 8486529190285791756334) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 1022431475628900388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186392) (lf 936849882931986452) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214846481) (lf 1026922978548154426) (lf 1153049062854688862) (lf 2214846481)) (node (lf 17114325179) (lf 136351925076026) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 140754334384208) (lf 827491) (lf 827491)) (node (lf 3293453) (lf 882802294054748208) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187973) (lf 3440975) (lf 6789149504627947126816) (lf 1187973)) (node (lf 26941055082509) (lf 8412499010814847860766) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 9150621013826612281444) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 738672811790598158) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 3424633) (lf 1153030367264423972) (lf 11879456911)) (node (lf 12148170915) (lf 1035945568885194796) (lf 12148170915) (lf 12148170915)) (node (lf 12396576851988690042896) (lf 124804905746458) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 140747018567694) (lf 2023651) (lf 2023651))) (node (node (lf 12684845197) (lf 138547525812268) (lf 7674728341350577111096) (lf 12684845197)) (node (lf 32439015923739) (lf 9371783757939645825076) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354006220952) (lf 1022420481317765168) (lf 136354006220952) (lf 136354006220952)) (node (lf 14020088513050138345532) (lf 140751447654420) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 55528894341157) (lf 981897977524863054) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094107681) (lf 13691125836) (lf 4094107681) (lf 4094107681)) (node (lf 130307497435301) (lf 855760899175251980) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244315) (lf 855787293360242748) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 140751985098840) (lf 1335429)) (node (lf 11745435815) (lf 15436128358) (lf 11745435815) (lf 11745435815)) (node (lf 11953940561512599404548) (lf 139651802185806) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394278) (lf 7674566187574735667212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624369291) (lf 3539291) (lf 8560136014899087638560) (lf 13624369291)) (node (lf 105015240155307) (lf 125354929586206) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323533) (lf 1022425976460066828) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 6493974567954688507918) (lf 8389500973) (lf 8389500973))) (node (node (lf 1243022085866012676) (lf 8925839367) (lf 8191183127821809025072) (lf 1243022085866012676)) (node (lf 103366442524850) (lf 7896017207143898185774) (lf 103366442524850) (lf 103366442524850)) (node (lf 14430134419) (lf 1022420479841370138) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 936833390257324052) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615255) (lf 918833288956182580) (lf 1153040264479834172) (lf 88521357615255)) (node (lf 4094124085) (lf 126455917625396) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 140754334187576) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 747685509140365344) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 303109) (lf 3326265) (lf 6789194537325686030362) (lf 303109)) (node (lf 7046832169) (lf 125353386180708) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 9150621006130030886998) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 1153018271025725452) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044590043142) (lf 3408231) (lf 936836689597956128) (lf 81605370723245044590043142)) (node (lf 8781505959783715651726) (lf 837765192095219756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 1022425976594284558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 6789194530728616263694) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393367) (lf 1116979578067157022) (lf 8191210149419573297200) (lf 12416393367)) (node (lf 16577454231) (lf 117659421818926) (lf 16577454231) (lf 16577454231)) (node (lf 119311441748119) (lf 124805307924512) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 91265639432212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014031999119) (lf 1116991671687872519) (lf 1153040265150922822) (lf 105014031999119)) (node (lf 4228341807) (lf 8412643141396086767674) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612367) (lf 1044959920871243838) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 855774099220709412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3227973) (lf 1153025968546758682) (lf 598023)) (node (lf 3959791659) (lf 1144052852743716988) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 139653278580836) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 140746884349964) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3441009) (lf 8560118002699601379364) (lf 1140973581)) (node (lf 97318457376912) (lf 1135009369000722476) (lf 97318457376912) (lf 97318457376912)) (node (lf 131406606491791) (lf 103360737280020) (lf 131406606491791) (lf 131406606491791)) (node (lf 974965) (lf 8191210130727875624974) (lf 974965) (lf 974965))) (node (node (lf 14698111123) (lf 1089580) (lf 140749300269104) (lf 14698111123)) (node (lf 16711622837) (lf 1035923579323858990) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 140752723410980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058409375531192) (lf 936852081955274772) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 88521290481808) (lf 1135009369605242938) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819226783) (lf 9298185936127558189114) (lf 12819226783) (lf 12819226783)) (node (lf 1876195) (lf 140754334580840) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 96767090327600) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384593) (lf 3211601) (lf 6789194540624220913696) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 98966650126366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 9298276031209849946212) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 855766402102444046) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 3187075) (lf 1153049058962374692) (lf 14026940557)) (node (lf 1466515) (lf 15301640236) (lf 1466515) (lf 1466515)) (node (lf 114912858316945) (lf 124806382141488) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 84672461881364) (lf 2056403) (lf 2056403))) (node (node (lf 12617777306) (lf 11678031918) (lf 936849883737489464) (lf 12617777306)) (node (lf 94905178115550791936065562) (lf 9298077846437966217268) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 936845486160740400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910140) (lf 140752387293204) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88255274414894044227608580) (lf 113258758275150) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1441185969646010400) (lf 8486529206778466173004) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1044961022799544484) (lf 140746883760140) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211553) (lf 140750106050620) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 140750240268350) (lf 155655)) (node (lf 1026913085091496068) (lf 1026938369496236037) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13356277955) (lf 9150621000632472748108) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 828744804203954188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812045835) (lf 3473751) (lf 8191147090228696973344) (lf 1812045835)) (node (lf 1433647) (lf 102265185058846) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1022395190134030348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 999881590178562062) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 3441021) (lf 8560118003799113007142) (lf 1204243)) (node (lf 33538930286613) (lf 17046683692) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027423888) (lf 124807858536518) (lf 14027423888) (lf 14027423888)) (node (lf 1126035161941164210) (lf 103364159832084) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18144022454287) (lf 1035923580867362862) (lf 140749837140024) (lf 18144022454287)) (node (lf 103916399648939) (lf 927840486801653812) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066907) (lf 140752723509296) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529086) (lf 828747003898298394) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3359023) (lf 140752387752030) (lf 1597575)) (node (lf 15503581351) (lf 1106032) (lf 15503581351) (lf 15503581351)) (node (lf 15369609413) (lf 9298194954321929224270) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 1153011673955860492) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797121270128132100) (lf 3342685) (lf 8560145022098342395936) (lf 9887797121270128132100)) (node (lf 105015240155279) (lf 139648580960286) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697804) (lf 124804099375118) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 138554371768524) (lf 7674566188674247294990) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 14429642899) (lf 918821194462494750) (lf 7305757426680649449520) (lf 14429642899)) (node (lf 12416606375) (lf 810743597954924590) (lf 12416606375) (lf 12416606375)) (node (lf 1769682) (lf 1022407286104293408) (lf 1769682) (lf 1769682)) (node (lf 16712130775) (lf 936836688792256532) (lf 16712130775) (lf 16712130775))) (node (node (lf 105014166282391) (lf 963869285364187188) (lf 8191246185913173721150) (lf 105014166282391)) (node (lf 68723570860077) (lf 8486529193584326639668) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909873183) (lf 1022425979681292348) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304291885304) (lf 882793497961725984) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1105927) (lf 3506491) (lf 8560081968405024210970) (lf 1105927)) (node (lf 15637749927) (lf 1144039658604183652) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 14630649946) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 7674692288364302270476) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113811198713999) (lf 3309929) (lf 140748226527264) (lf 113811198713999)) (node (lf 62125695688749) (lf 95665028186156) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 1044959917650018318) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 792711605917188110) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 98959536521221) (lf 8560172052492199690288) (lf 1269787)) (node (lf 1107986675349635222) (lf 9298140893534214635566) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441649815) (lf 140754333990944) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299961) (lf 936845484885409812) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8191075032088930599054) (lf 927843786880041018) (lf 1153040265822011472) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 9150548933142830039098) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 1044959921408114758) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260681) (lf 792724803949035558) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3211591) (lf 6493992592248802672672) (lf 335897)) (node (lf 11745452195) (lf 10603560990) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 16643981424) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 738668406630416398) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3359091) (lf 7674701308757696561188) (lf 3288473613)) (node (lf 11879645328) (lf 1135019264605519916) (lf 11879645328) (lf 11879645328)) (node (lf 8781650092566125265038) (lf 124808529051668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 8191246159524894654478) (lf 974931) (lf 974931))) (node (node (lf 102815008776331) (lf 126452763508780) (lf 8191201146618365050936) (lf 102815008776331)) (node (lf 1116994424494424216) (lf 7600896326860307644468) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1549304248486510616) (lf 936839988602601510) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072827) (lf 1044939574134423572) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 1026932874152804428) (lf 11476967587) (lf 11476967587)) (node (lf 4228358201) (lf 117661435084876) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 7674485122781442850828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 855785094336987192) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3326245) (lf 140750777139270) (lf 286731)) (node (lf 1368103) (lf 1135024762768031830) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 119860592590926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 1044917586318131212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403029131) (lf 3277145) (lf 7674674284960909033504) (lf 10403029131)) (node (lf 34637904994319) (lf 9371783745845017919518) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 1022405085738827788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 6493947546356924235790) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 3359103) (lf 1153035864956862502) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1117019159478976556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586579) (lf 17181925526) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 10067083284) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 1135002772535476270) (lf 7674701321951836094524) (lf 52229017165839)) (node (lf 105015911211163) (lf 8412679166894570913844) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331803290) (lf 1022421581366280248) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358953199) (lf 891797398681600026) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335443) (lf 3211569) (lf 7010483408616565243930) (lf 1335443)) (node (lf 3288670247) (lf 16912449543) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 126458199326806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 7010555458514021908492) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13758505101) (lf 3514795) (lf 882793494069411872) (lf 13758505101)) (node (lf 96218744414351) (lf 9298185920734395400222) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784587) (lf 1022407284896333838) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584211023) (lf 7674584203072756809742) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797333) (lf 10603446277) (lf 8191201142220318539824) (lf 2214797333)) (node (lf 16577454265) (lf 112161863598126) (lf 16577454265) (lf 16577454265)) (node (lf 1761367) (lf 846764697520144416) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 140748226035732) (lf 2089207) (lf 2089207))) (node (node (lf 122608365609119) (lf 12080701492) (lf 140750239793214) (lf 122608365609119)) (node (lf 68723570810925) (lf 1144013269855240244) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 124807186972732) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249059064) (lf 87970997305376) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1171591) (lf 3408193) (lf 8560117997202043240474) (lf 1171591)) (node (lf 12416589993) (lf 1135033558995271782) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 8486529214475047567450) (lf 5436416069) (lf 5436416069)) (node (lf 136355080093924) (lf 1153025967607234572) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 113811198828687) (lf 3441003) (lf 7010555471708161441828) (lf 113811198828687)) (node (lf 3288703017) (lf 837768490630152236) (lf 3288703017) (lf 3288703017)) (node (lf 131406606508239) (lf 124804904730644) (lf 131406606508239) (lf 131406606508239)) (node (lf 62129454063665) (lf 7674674275065304383502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10404224882845061103626) (lf 102258474057733) (lf 1153030368069730352) (lf 10404224882845061103626)) (node (lf 3825639465) (lf 136351119769646) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 1022420480512458788) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185273) (lf 140749299908628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140077751713934) (lf 12483338298) (lf 1153049061915164752) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 125356808634426) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915530088606) (lf 1044959922079203408) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195149) (lf 828759098526203952) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3342663) (lf 738678305993293856) (lf 1187975)) (node (lf 12550758539) (lf 6862972508620426952734) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 139654620758136) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 140747017977870) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3252619) (lf 8560172045895129923620) (lf 5436219409)) (node (lf 3959840787) (lf 1035941170838618156) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434513) (lf 138004279394324) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 1153035863346249742) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 136348368306220) (lf 7674701319752812838968) (lf 8043618172539877081226)) (node (lf 33539064487963) (lf 837768494254080052) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 140754334040102) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 108857825738772) (lf 2072701) (lf 2072701))) (node (node (lf 12013887651) (lf 112159246647372) (lf 12013887651) (lf 12013887651)) (node (lf 4228325409) (lf 981896876469731404) (lf 4228325409) (lf 4228325409)) (node (lf 130307766132933) (lf 738667307118788620) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 999900282413105208) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 1044949472826425424) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 15301910628) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953832472922519257092) (lf 13825343566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 6493974566855176880140) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3440987) (lf 1153022670414479392) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 117658348077086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 1022418279878557708) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 8191048001141289992206) (lf 7315693645) (lf 7315693645))) (node (node (lf 945853788618670227) (lf 3473791) (lf 7231952435987167510576) (lf 945853788618670227)) (node (lf 103915996995749) (lf 1144052852273938476) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 1022413882771505178) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 720660604922314772) (lf 8523817079) (lf 8523817079))) (node (node (lf 52231030431771) (lf 837768495663366196) (lf 1153030368875036732) (lf 52231030431771)) (node (lf 9224218816401005428890) (lf 9150566944242804670516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 191321265094732) (lf 1044959920468590648) (lf 191321265094732) (lf 191321265094732)) (node (lf 141304358887615) (lf 1044919786012475418) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1153009475872096282) (lf 1089541)) (node (lf 3825541157) (lf 17046757502) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 139652339056726) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 792710506405560332) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81604190059559036492267526) (lf 3457381) (lf 7674737335355692335136) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 1144001175227334686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 846754801915494414) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 7305658328797149446158) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972959257) (lf 1035914784774340638) (lf 7674701315354766327856) (lf 5972959257)) (node (lf 12819259543) (lf 113261375242286) (lf 12819259543) (lf 12819259543)) (node (lf 12618104422856315822162) (lf 1022431475360464928) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2039929) (lf 90166127788052) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 98964972896308) (lf 140750642446404) (lf 105014032031887)) (node (lf 16980091061) (lf 7896134307331279798330) (lf 16980091061) (lf 16980091061)) (node (lf 122610245099727) (lf 140754334220348) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227907) (lf 792723704437407780) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139271) (lf 3547567) (lf 1153024869035114522) (lf 139271)) (node (lf 1400875) (lf 139647037456496) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 15301738596) (lf 7047094345) (lf 7047094345)) (node (lf 136355080077480) (lf 8191291194421656813580) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 7600842271574581174406) (lf 3285391) (lf 1153018272636338212) (lf 7600842271574581174406)) (node (lf 7583703081) (lf 1135006070465789996) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 124805710135316) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 1153024868229808142) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550660251) (lf 117656670355500) (lf 1153035865627951152) (lf 12550660251)) (node (lf 11511308765289616048152) (lf 1026916380069101614) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 124805576359972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186360) (lf 1044936275599491092) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1297054836638023696) (lf 102263507779642) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911243935) (lf 138550948364346) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 17181925468) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 891809493309505584) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253509) (lf 3457359) (lf 7674593220167616217120) (lf 1253509)) (node (lf 33538393350157) (lf 783713204097630238) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 9298194966416557129828) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 792716007319142414) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 3449251) (lf 8560226089090658467876) (lf 14026940559)) (node (lf 12148170899) (lf 117655261069356) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 124805308399648) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 8560289127390813863950) (lf 2023635) (lf 2023635))) (node (node (lf 12684894349) (lf 139646903238700) (lf 8560172056890246201400) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 112162266251316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1130506872374657072) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 140751984590868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88253503491431971867082756) (lf 13825515598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094042145) (lf 136353133035596) (lf 4094042145) (lf 4094042145)) (node (lf 1062977070778040516) (lf 891789696731086860) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277083) (lf 936852086653059132) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 122055857782876) (lf 1597573)) (node (lf 15503532199) (lf 15435874311) (lf 15503532199) (lf 15503532199)) (node (lf 11953940561512800755716) (lf 9150611994532729618510) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 1153009474932572172) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7453250302387237781643) (lf 3178845) (lf 1153024869437767712) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 126454441230366) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 1022431474018287628) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 6789122473134578204686) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243022086067363844) (lf 86870478651422) (lf 8560118009296671146032) (lf 1243022086067363844)) (node (lf 101167217918116) (lf 8043591159733843034158) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698569923) (lf 1022425977399590938) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 140747823333396) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357615247) (lf 918833285130780679) (lf 140750105575484) (lf 88521357615247)) (node (lf 4094124077) (lf 12080513076) (lf 4094124077) (lf 4094124077)) (node (lf 52232909938767) (lf 855787289937690684) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099733975230) (lf 792721505414152224) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 565253) (lf 3359035) (lf 6936768489915630878746) (lf 565253)) (node (lf 7046897705) (lf 1117018060839911524) (lf 7046897705) (lf 7046897705)) (node (lf 963883583311200390) (lf 9298194958719975735382) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 7010591487311040937996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81605370723245044522893318) (lf 3424615) (lf 8191291205416773091360) (lf 81605370723245044522893318)) (node (lf 8781505959783715618958) (lf 918829986595848236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 936826794463068174) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 6936768483318561112078) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877015) (lf 1134993976442454046) (lf 8560145030894435418160) (lf 14563877015)) (node (lf 16577257623) (lf 8486466139891008454702) (lf 16577257623) (lf 16577257623)) (node (lf 122610110881991) (lf 1022439171941974048) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 140748628738068) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 122606218043535) (lf 1135006071070359604) (lf 999907975236386886) (lf 122606218043535)) (node (lf 4228341791) (lf 927843785336537146) (lf 4228341791) (lf 4228341791)) (node (lf 122610245034143) (lf 140750239850558) (lf 122610245034143) (lf 122610245034143)) (node (lf 3383707) (lf 936838892513525796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204805) (lf 3260741) (lf 7674728324857902694426) (lf 204805)) (node (lf 3020251147) (lf 810734797835304990) (lf 3020251147) (lf 3020251147)) (node (lf 5167996995) (lf 15435956326) (lf 5167996995) (lf 5167996995)) (node (lf 892971) (lf 1153043559793541132) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3457393) (lf 7010609514903689986084) (lf 2214731791)) (node (lf 11879694504) (lf 1144016568389681196) (lf 11879694504) (lf 11879694504)) (node (lf 8781650092566125297862) (lf 124807186710548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958563) (lf 8560145012202737745934) (lf 958563) (lf 958563))) (node (node (lf 12550627467) (lf 360455) (lf 8560289146082511536176) (lf 12550627467)) (node (lf 16711622825) (lf 9150620984139798331438) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 140754334023716) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 972880879511109652) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 1135009369739460666) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 9371972912422530613306) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 639588114242846732) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 999895884366594096) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384601) (lf 3244369) (lf 6936768493214165762080) (lf 1384601)) (node (lf 90673421184014633310388236) (lf 8412526032412612132894) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921869) (lf 9372063007504822370404) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 882787999866716174) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 3219847) (lf 6789194543922755797030) (lf 11879587985)) (node (lf 12550824099) (lf 15435874348) (lf 12550824099) (lf 12550824099)) (node (lf 14027440332) (lf 124806919012408) (lf 14027440332) (lf 14027440332)) (node (lf 2056371) (lf 87970996813844) (lf 2056371) (lf 2056371))) (node (node (lf 103364831690892) (lf 11677319175) (lf 8191291218610912624696) (lf 103364831690892)) (node (lf 94905178124557991190806554) (lf 9371864822732938641460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 1022431476434206768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946108) (lf 140753058463764) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 99517145063587) (lf 1135020364721520718) (lf 99517145063587) (lf 99517145063587)) (node (lf 1441185969645944864) (lf 1026932872743518284) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1062975421309026468) (lf 693636815382593548) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244321) (lf 882809990636142654) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p39973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73299ac141266923a648288e90de11f1e3e3806ca6b74d5408c935991161f9e47f87e6a6af16545fd535588a215aa9a9d33b0f854d462ca89e4a69f0fe46a3534da69a30742cf8c36a69b16842d28c0aa6973134928cc0f0b5630aa3e7d2510f9d4d2622184e8a68f0144029834aa68b1c4c475c8f711d61bc2419c90510652236477888ca6871fec9a0c8fd0fb14cfe44688ef0ffd4cf643e933b91fe1f3a99cc1c1068d4cde0a1933581fe0202999c13f068d4cc60808080a65f285c50d80808f8f1f1c08c88d70fd54cb6225932b8ad64976036925d111d4c9e99387c4a6532234993c8ef10fd20264778808a64b03dc0405323a3ca0fea990c14501014c7e12e83a706f51e063b3878090930dec4248584a63b1464206843ea6370d2c1a1810d027a04aa98cc40d080e1492957c1010a0922763b486c7255d2126424885711394c5e3b4872b0d7e1e723bdc76b0ef54c5612e826303ed4c4e3b3877aa62303fc0ee488591ee2212457c5130b1521ce35784ed0cd621cc25e4879915e21e2987c10301014c3642b884891832384460530b8d7a02d4984c2c50531243e487883f0f0f1d843c386e906ed4c1e90c8900a60b040c2835303877e47a293ac5d724e94c0638e86b30f094bfe07a80d2a5fb19fc3808590a5f710b430252f9884200d297bc6250da54bd68eb92f3849e0d9a8f9c76d0cea47ca978c3ad25df0b141ff52ed88d21282975c46d0a261642974c76d23be0e5c8f082ff06024a92973c3b50eda1ebc3bf47f191fa1fc2972d25d00d9477e3b6868704da09bc8ef48cd849a1952439c8cd120a21ca41dc8ad10754b8e30a86528f7f1efc40d52e18d5a1e12468c8d10cd54b7e396879aa5bb1d7c38f8788a5471db438282ff06024a8c2c949038eda163438283988f731ee448152db89da1b5a93ec2f924f94a263b184610d364a2296cc7bf12021dca96bc46b0d114b5606784e4a5a7109c25052d182ae4af2967c7050a4d224e48888928f171d843c552cd887a476a965c6b90f154b261ff92c79206241442752c58ebe243c48987bf0f72240444a85810afe19743708770a58714442ab52c184de059c94d52bf82ae4a6e1e9876d253549b63b682f924d94af63b682f907a60e4a95dc5150a2e00d2171c76d07b61e8a16fc2e300fa0b7a95cc73502520d2a2adc735069515562ad86f70aa94ade23a847100694ad693d92b38ec21c7435987868c13175c30452b18bbe1b0421e87310c414abe1ec879ca55b0f7c3ce52ab848e09042fc52a98bbe178c11448cba3e21e1244dc7bf119619aa3ddc7bb11354a2e3b6928aa54f241444a52a588f24a8e23b803488d711bc2358034a42f485c44a52a18d26243c3df88d9253f0b4c369529da4f2245294dc2f907314a662f085e300694a5e38f85ab0f0921c64708870a52b13ac27252939206241446d5291a3c62362947c5110ab14a36230876125114a2e1da8780a513244c3dc8895121e1efc48085950ee21b842be52878d5a4a163b08786a5070b4c36b526785f21db41e9826924cd4a062ee86a10bf149fe067826907ae0af293ec73502520d1293dd263121d20b6382855c8f7b1ef4416527991ee22fa93bc259058e0a5a8f7d1ef0cd549d62168608a4e713ac36b527181f60b92937c66b11322384468526d87a60e42935c5190e6a16ec094855c8f0b1d843c25269828a0d9a933c15707314996449926392222402415c8e11055498641588e1122d497e06c80d7005201ec095525d91ae1f1a92dc2fd0e0e04441a25259880e110292bc0450126125c0585255808609040f28208a4a71f9c928c8ff0ff9493e28c858ca49b0bcc1c8524b8e6a04aa924c2f10689476e39991daa48f1be43828552a48b14ec2a08706a487490c83e823f2111490e11d823d212949060f28206a47f01542058469087d48de2ee85e1085142ce91b90b3089e4302855d0ab0892111c85650aba16e113c855523d8d46194226ac4d5081610fa91dc2ad071e48e60f58270a46f115c22990aca46b051491752338d8211a4344523180821274058522f80a609140404001801e000411b81f6a45b1324282522b80aa0202914d0cb244f1b3c86152258bbe1da43958706a44705dc190480791fe201a910c14103b9219647e8864a43f1d7c41f88470f7e1eec480889b0afe1604370865d0eed066e1e480b5033548763b386a10ef9196e32d877712021efc41f88e706ee199c378465b8cb6197c378837711d623dc421521b8d9213a290cc911107d485e3dc8912a42b04a40e751dda3ba164a8fcc5d50e261a648fc521385e60c822fbc5dd0bed484639a8706a41f1dac2368590a41b246c1ff88558f7a2152905c76b0a3216dc239858aa4131dac28c85b708e6164a903c5dd084e17fa902c7110d3a0ebc3b952038eda0be41c851fd8ec2480a420c76123fa1efc48091f710821ee448992038f121e2c36e86590ee547de1bc86e323ed480648991ff920a21028fec761107e243c1bc86e90f1147ee1758376a3f307d42f651f786f6197c3b951f58fb223f443d51f385f20e5a8f8c66b122647be48288cca3db1c2434d8772a3d71c341a9873ea3d31d8c0a5837aa3cf0b1435d83c507f61e1c8f2c84d23c7244448751e18b221c141cb51df8b22477628f85210069476e2ef86c3044e18828ecc72f0f45475e03d807f05cd) (ReplayFast.packedGroup 6 0x4e6e1288650a6f7118c2be5369884e17da9b3c0f301014d7e130837ea693094432a53358e4621d6362879a8a6b21d44428534a63f03d406b531b84b22342270c67b09c14c568c5873923a14bee2038442a5b31c4c9cd52ad8ebe4d9a424c765109121ce22e88728cb71d7c32d528d809e4f0293bc0212691497e9a3931aa3bb1dac8ee51f78ebe47da8f3c76123cd47ee39092faa3c31a3c94649118eda4782482c761278923fe3b092d891fb1dac9ce48f78ed24ab247ac76d26f523be3b291fa91db175c9b448e780a64d7a470c24f266915fe3b0857e91bf00f498a48d78eca4c7a46ac6b124ed234e028925e919f03ec173437b8eca0dea2f4c5d50bd118162eb860483f300f40fc41fb807a07ea0fbc03d03ed107601f841c883300fc20c4417807e105a20dc03f0835029e01c80a6814700e405140a580720292054c0390151046e01d811a816f012405b40bb809202ea05cc049017102fe02480be817b012405e42138096084a10ac04b0429084602582108433012c10c411f8076047a20fc03f083d07f601e81fc842f012c10b411d8076047208cc03b023110c6026843088670134219442f809a10ba21ac04d08691e263b087888c0f175c303481d920a2072459c9051165231648888ce9177244445d485f91ae217a405c8d710151f4e46b87d28fbf235c3ef488191ae2202435c8d710d5005e477801690d323bc462485d91de217240ac8ef10291fa647787e890af23bc434483990ae20e2412c8571049234647088d09193238446f48b591ee23d241ac8f71069229e47b88b49097212c45348639096218a463c84b1191224642588909107212c441486f909621ba456c8ad118d205e4568816901b22b440647b591fe1ed2450c8ff1141216e47f885a8fe723fc3f947b391fa1eca454c8fd1151204647e88108de323b437848cf91ce1bc2335c8d50cd51f2e469866a8f93233c335406d8f9601b23e1c7c900d91f063e1806c8f6f1f0403640178f6e005a3dac7b5002d4f1e48d878c912b16a41e6814b06f21bbc3b0837b0cd21ba4332878d1226241444a8584a5971d8496543778eca0dda1bfc76506fd0de63b2837886fb1d941be47718ebe1dc23bbc75f0eed1dd63af8774a3db1d7c8f6478d8ec21e322c0c7630b0116163b185848afb1d8c2be45838ec6160a2f5c5d50bd517b62ea85eca5ff013c97f531d80aa4c7296fc76925bd492e028924aa5571774955525980aa496293fc6c924fd4a5e35c9296a49f1dac927524d8eda493226ac05509a949061209240a477026c91d523181fa48c2114c0530451110e02a844288830154220443f80aa10fa222c05508891e7e3b4879e8f3b1da43ce47a18ed21e823cdc7690f351e8e3b487a2a3b31da48ec42078086081a2c7c76b0b1d16363b5858c87331db41cc45938ed6164a2c5c76b0b1516463b58590915f1dac457477f8ece1dfa0f8c5e303e1103e2f0840e81ab013c06a40d9809e0362310c5df0c4104ae028812a81af013c06b40d1809e0342069c04f01a502c602080b08bf317742fc45fd8bba17f230fc5df0c3d18762ef861c8c37177c30d420580860812106c0430419082602182088417010c1054429808a10a21c8c76d07210e4e3b68392872b1db41ca43978eda0e5a902c75f240917ee2ee85fa8bff17742ff477d8ece1df29d9c04f27654ebe3af93aea5d71dac97551a9808646a297ec76b25f94aa602992a8a46f011491b4e2784ee09cc71353c5879e16bc96c47b38f66005a9e1c0eb01de423a9e0c0d1012e444604c8688a21f4444367910e96c73bec0c390649627458c8ac873922412b2e58982cd05a62b2a589cb63058a2c4a9dfc4430bc2103438353bd8e0e045c9dc53bb8d0209bc13687070a3b146c28e8034a7731a049dc535b826600fc9ad53b98cfe027c94c5339a6720d0a9dbd09f22d60fe489953b5830605f404780b0a76703dc263809901a54ec6027805305754ebe3b1876517994eb634c81f504f94eae17c83d325714ea662585a915494b6635b871d0f190d861b092d8a74f1c9c2b68758a69300b423a9348a74b306c2d28c4aa74711d4065809ea74304fc09e8758a73f11a4272539d8a261c1a96cc35f010146a603980250411469e76e91a9096a469a487c75f25b120fe3af890e8f7f1efc41f539b8baa22c441885eb061e188c1a68756a7331c3c34a87738ebe1dca9cbc3c725694e5641b882191c22082931d0e51ec60c248b552138086484a8fdc26123f515fe28585a10afd243e3b99263121d21de4708876a72716843c252d9a5b220fa9c8c90d10aa0fea95ac75f256a1dca9c4c1f527114e3e175830ea71b010c17983b106414e2e18788b7916e238441b53898e26175434c82c504b20ea42f5827d270f22d447b881ea6ef0b149bb5385905621129c1c04327030bc49c048279222209a9c0c35d063d4dfe0fa8d4ea6fb08b46b55353a6a601b29bdc29f054e0e629bcd21910994dde12c8296a6eb144c29548bf917e23dc43a537385f20d0a9b8c07500f20b729b7c56d0aa54db647088b6a6d736246af827519491f6602488fd0fb202e29b4c6b30c091f1647787c500d9200e44181d71096200a993d32700d94d9e38786950baa0c7c18e81f3073617ac3b99365916a23dc48353638fb223f43fd81d6a6c304f4040535f854208a29aec53f0a8e)) (q (ReplayFast.packedGroup 6 0x56a631285e8ab4f232436955a58dee1d6aad1c72906ba4922ad0d1e30f09567e38883a50ee556769488784ab37058c9755599a5221b42acbd593027e04ac29e83372b2156561f0812aab27043c08895918e921c1aac7c29304215306221843f247e5302ac6c7530e960cc430e558b8222043c383558990de1f8aac3c6c30571561609f8547025512ae32894650cad128e25586730945200e076880309e9560e22384050232557420b55818c06084aabfc02b016155f607687ff10fe075c27a8185095a5402abdc005014955e63018213086a21bc40c5577807203a43db55758c22151422155738cea1a1c2535571828203cc5b944e7880a105a270c4e109cd54ce35f87a2900b54cc40247d7882e218c3eb556f8caa55b603f8574aad71cbc1f0879eaad301ec2ba54ab80fe52aaab3c8f705bd559628981590b194e7e362939eaac71bdc29355618cda19ec253555f8e5e21d2aaec8630fdd556e099950eaab31cbc3cf5557909a0ff2aaac6cf23a9554e03e8504aaa31d4c32a554f81161f62aa6c44d0f89552e0818504aa931a3c38883ab0ee5551e17894ee905b1cd4094882d2571551639986c3044e1872aa1c8c910a10d2624a849d0d110d061a486f90681550612987530cad018e0f0806100c6205c41d880d042a54fe1ab862703f554f62ba87250e0d54ee2918706aa73126ca9bc0fd0a0d54d601680b0aa67204410940c781e2031aa98c0fd0a0954be3f487dcaa5b044c383552b8d821ccc30e55298106028aa93c5f30cad5496034806500d607dc40687ed0faa548e08d800d0145545e0348065001e004ca8b552180fa1942a8fc33306521c1aa8ec3390e0d546e40687d4aa331f440515517814652bc08c551583ce081aa89c4cd2a2303dc281550f82120462455c7df11551326264854f087d54363f38118aa171f944088214aa0b0214a825509a6761f6aa83c0850175541605c87db26760292a81c1510fe21f32a80c08d01e2034a3c3d1e324321e1aa7fc84f109a47fc8f18786a9fb1d94a7d88d1108a245c3c354fb8dca1bb4a7cd28529ef48041bb54f584920822a79c31d064253c61258206a9df1ca41a154ed81fe4882a75c1e103f608542f286010ca52dce022808095af2dcc1cf8ad6818f023405840c5818a031c1f254e9916a1cf2a73c5a11885539632c9284a6cb4d942f454e38dd20ddaa70c0e101be420aa6fc08b0171537607680e31d393cce01d803f007a3ccaa6dc7330c41536640687c2a9af093c16e451d8a3a155a476c71d25664a7447654d5822e00d2a69c2610531534645a8914a99f07840fb54cd854e03d416e54cb875a0e841d58acea9931db417c9210a9530be4a5454c7a6ce0af2a62c0f31da9530e36082250c4153063608688a97f20d418854bd87660bcc3be8675072d52ee17c8344a97309a492654b784724b92a5ac3d904d2227437c8398a9670be41ea948f29210e4e1c983950df219f43ce54b185f20f541c954af8fa61faaa56c2eb073a0de2a55c07b05c952a61e894a784d20e62a52c7170f11528e1748396a8ef1ca4a3b54a18e3e1e22a4fc2270695487e0a5921ea93b1a6c3ba549b821a04aaa4cc3c304b2517aa4bc3b1292b0d74a3e49199232242c3c587890cb21b743b8549382960efca46521f87420efc90f54918e5e0f543ce548f8cfa0e62a46c3a123ed522e17c8706a9131b04398843d0c35521e0fa87130bd55216334837ea8ff0f3ca3f54838dd21e32a40c3a511dd51fe35d878aa8fb0bc418e48f78e5e1b1c47b547b8e3223aaa3cc2fb045151de1ae8758a8eb0bc41ae831aa8e70394054547183ea0c3aa37c6c707b21e8a926c3b12499518e1d89462a8db0e24383546b8e621c1aa18c6c1286151a634d8bf4a8cf1c8c3cf54658e4a18829f2c69b27c9518e1798392a6371af498d54618c461872a2fc0b50d7a0a62a2ec8c51201516e3e287dca43f487c1bc5459861e20e4378545788d21732a2ac6230bf1514e3348584a8a31444293544f88421492a26c07b0a0d512e179831ca8931cb43d15447a4f64b72a22c7e70f814ba60b192e8a8870e7c12e837aa8831b24344543f916a210aa1ec1430ae950ee1798706a8730efca085327a64e13daa1bc7bb12321e22a1ac09701b150ce136826f257550c621e84dea85f11b4457542d8c8e4da23bdc8af0ce61deaa15c72b0d7e1e6aa14c69d075a1dcaa13d2010f115096311842b0c35508e2af873aa843144c292541fa4f61dcaa0ec1e90409506e07b82bca8330bac1d29410a82f101c21f54158a26504e213852aa5f30bd497c852aa8231dcc9838378a81f1afc39586210c36091c32b540d8a221492060c26b01820af220cc86710b61062a05c10d24955026953857ca80f105c431806ca80b1a8498954038e1617a2a00c8bb11e14ffe35085f6a7fb025406853fb8f7223ca9fcc1450ae94fde1298650a7eb1c2c313873ca7e7094c32a53f187620e5a9f7c26907214fb69f28580a7d70bac1bc53e983ea4b629f3c09501b14c5698a91d4a7cb49943bb53e388e622ba969c6a325a54f8604a92fea7bf025406953dd8d8e4f6e391879aa7b311b42c553d78d8e4b7a9eac69b0ee14da63519368a7a71c249e8c69b0b2a4f149328770a79f21dc44c53cd8d8a4b7a9e5c53f0ae94f263529312a78b142c2ca93c188c215f29cec2490419) (q (ReplayFast.packedGroup 6 0x1872b5ac12f2a1d5ace04880930d115ac62a1969cad5f1f140038118ad5b17cc21456ab896e063c05c4e9f81da038c74f56a9852602dab53c2412c495a9625a80b88f8f00ec3e356a3807604cc22a87c6ad4310143018430ad3f06dc9fe569d827e526ab4dc5110ab95a6602080f901015a5e08182e6898f131c2698688ad2b216c43356938d8a1e8ab2cc4e108d2137cab086c92cb15a461ce83bd11dd5a3e3848772ad1b0f0412e8786a79b170c9e65583853e0aac344551b8212560aa67c1b52935029e053951b299d5a2e084830902350a160198439045109ee13d865f05094cfe0eb933f0ac95a2609f854302555a1e0f08817101a07dc1628210ad0b0424b41c1332d0304649ac8564acff152c088812aacfb136c21f567b845a07840fd567984a6092c2fc56778a2215b4294400390d64b94001842eaceb025c14f80d4ace7075c9298118ace3136ca0b566f811602da6d0cd8f07de3682459c8b3117959b6b368d7507f23632b36c3f507ee35c26c7c3f507d6363ab35c09525315986b308db2aca359446a58d8d0616336ab34c0df1981599e3678d36accb180c5c2566382464ee2b30c3f51b2d301e3128c06a6fb0fd466d4d499a924df46ad565f802607dab2ec30b299d596e0789659811a0342b2bc0e52cab021c05154f58bba178ca7a5653835a0b02b28d65119be0c1466a5651860e0c246a74d49847208cc6a454d9a9b207f2675cceb0f81593e3e287c10fa2548e3f3952299d71f9c08f4c238cee19fc26f8c2319d559360248cb09ad7023406a4d619ac2360c1178d6a9ac308f41198d609847177c6768ce719b2335c3678ce30966180c611564b80fa01ec1b355998d1a5662b24c0dd25c9591e448856a8f9f1f3c0eb4ee38bba178c7715645ac86315431a8c5eac87189c3158c56ac834864418563f9a32344c1848cceac7b013468342098bba178c1268208ac771344a805639a79248dab1bc5dd0bbe4fdc9cd8490915b22b43e156358bbe178429f8442ac670d341fd56318c4a376ab17c6f50e06177c2f18345068e0f74114562d8dea1c0c1f08344ac57356c67683091b2d56360368863083d547648991ff06f149760d28344a4ab365c1fc8d82943f17742ef8a21143618945134a198bba177c50c8a1f0c4a2892928c5ab15293bc62d88c0a9dc7092c1044ebb8f064d349284d9b9a5a349c1848cd0892335146cd83f91b0d117e0df82c088271a5c209845f09213ad62ee85df137b01fc32849b382c2057401a498d8d8a17248ec46198d5a1c5c94246178b422f0a02ec05d1d1515a692e85648aa319b433a82bc80bb01340258ee91d7626cc30a86170c3201743aa958d0ead01766648ccb00963aec0268ee91366186430a805d0aa215a47788339043e54ecb1285fc8ad3012c75d83311da626cc19d8ee1262e26322a8c05d00963aec1988ed3009a3ba44d986151df6495475a85510ad23bc22a8c04b1d76017492a8eb51992332c0268ee91366186430a8efb067254ec2a88ee29367012c75d804d1dd201446658cc9067e0ce42a689bc8aa3179c2a889b2937b01347748ccb277d15a639c89bd0aa30c24737405d80963aec0268ee91996332402e83390a9901760258ebb009a3ba46658cc90aa2017409e813f2a3a3b4c77886150e723bea02ec55100ba012c75d804d1dd20144665833f06720cc49df8ed30c2a3bec39c85751de1154602e804b1d760134774805119960cec19f83391dc24efc11393170aa10176181804b1d760134774800700b2332c39b8e6f02361fbc448962b009a3ba402c805d0a5e151c2b48ef0a5c7091c971562b80a20cfc19c83310eae18549df4a5b88e613924c6c04b1d7601347748615044e3bec39c855194b60f144c6454d8a9a154438356299d9a0fe4769551d8886103419f951cac4f492ca8e562583ca0812b11c24304a2187ab10c7110e1e2c8ab0fc2ff04da0e42b0ec5ff049a17da2f4c70b0bd1586e3a38706ac3303e4253561781e64ff2b0ac051009e073a0b4c1692546584e0b4961107314a8e38292a2ac231a1c136826f23b956861ea91d891e35684478560f87661df2b06c5110e0d4f969e2859527c9582ea0f8784a3f7175c8fd5609827604aab03c7050b0e477c1cc5605a4ca160ab01c77124ca4dea171c6c50b920b8ab00d42925264a7aaffc5b90f4557f63d293c8abf7420cafcd0a107da423aafbc90911921b42951c59308f24a8a9c9c71f272557d6394948aabe718d439d52338bbe48caa45c76d291557c648a88b50e7520be31286ab253d0b6e11e80e701460b6c99d882eabdf56dc39d54018e76500430255eda50a19941bb55eb8e7a57a645a88dcabcf0b4c13e538f86a64e3aaf2c7310c354a7e349929e8907120c14055e39136206aaf0d4d12509577e1a982eb11d223cc39e55dd849a0832aedc6ad078253f2aecc42d252e16ac48b88770979575e2de84feabab052ca5655d389d61b6aae8d37907f5573e3b4872f2b9b0bc438355cb85a60feaae4c25d06ed566635687170c6a566494255c788da11dc21455c5882212a2ad3d5a7122d570e45988daa9d353a448a55c18c6a17acadb873cab7f109cadec52d2b7714acadcc5110ae917a631a85e8ab6f22cc47955b5828656ce08081dcab63478c94255af85ee0c72ad6c6a3094212a42fb80fd0c9a0202ad5c5130a4d) (ReplayFast.packedGroup 6 0x139c03e8029095a12ec75f87f501a54d667e88f4300765c04026861109ce219c8808241219a0914889810d207e5a2c3f592e52e1e41fc0d49720802b10d421780152a7d219e9ac91130c223f447a1810d207e139c433824d219a5a2c2738867049a43340f096431d7e01f401487f501a20a1cb8087e510220842433d6431d7e139c03e80290fea034c25691310c06219c21a5359ac863afc01484e700fa1fd4068828701a612b4b80824b04a6433489881e12af11fd67e88125034a41fc3088fd11e86043481f87f5225615949ac96b4ac873f44b2196fd01be41fc0d4912f09765c72b7ec1851fa2043481f808b009a18447a1803b2e021f143ee94df2d5212ec89181c1225d590eb8e84ad1fa2043481f804d0c223d0c01d84e72e025c8483f96fd01be1f1403687d10fba218cb21572189ce5c7e03f807d03b95c7602686111fa23d0c01d810d207e139cb808867086a10bc3018405226244941268253219a444cb8e92e50fd65a2ab8ec4e700fa00a407180dd225238b4a86c49b0161219e3088f43020e5434433571b915a190aa96c43f2d6e110a08ac1152a595c662449713810a5c4ab8bc64f240f1a8c903571381ba0292b88c1e104215c261a480b0addf00fc22792e4ac87022c03e95752252140423e80a51c5a126c8928405088e105a3e7c7cf014955d604596a4a6cf115c2249131224e35d46bb8455225655d4383535bac86317a9aac1932d49139e7e8935b02765c24273913126aa44ac22c86111e865c04083802300361f1c02493671d7d4d6eb848fd109ce44c49aa912b08b218447a19701020e41fcb88912526b61f1c39c804b2ddd5c46086903f08b25c0408387c72ce60134024818b224e3afc897854f2ce15c3e07680df01ca44a475f963b1c595c3683f81a903b958ee0df963aae1318447a181070232036c7e884e722624d5489584590c22008c00d87ef1122020409e91130ad71ce42b55705899a10fab74c4db035a5402b6cd2e51002075a9aad355224e008c00d96e92db20202b74cd771aea3f4403d80312dc70444087970ca6ab184427391311e865c04083804d089a3f4409f9712a5c744cc3ebc7452b1518467a1812d026604c47e8912b222635d46bb958b0e9615242ba4567890e1f5cb7c44e79e86008c30884e7025e04cc83f97072255139e308970f1e8600ecb8080230036159c273912b2e0e41fcb6c80810aea036c07880fd1d7e44a4b7e8fd1021a151c81f912701161124a2d96a489cf159c3088f432e02041c08c87e50fd6204442f96e308fa4d54892845109ce107c20b91270bca005497186532202180410a56e38c223d0cb8796e3005202c2b71d701020e036c07e96a322514d56083970f2e02008c24d91292d46036c0768b732dd241fa2b3c6110046159c89597072dc5159e0838f4302321fbc44887370c2200c49aa91250ad6159c22584550a5e449c89484430936191c21453559e86041c08c87ef11221cdc9aa56fb8a8e15d2308cf431aea35dc308813302625c447e846119c5a008c00d861101b6039483f80812dd304ec7e84611820e3d0cb8797010052008c00d802f006235d46bb87c72dd2112c89392bb2e0a35d46bb86f90c22110c2a68fd0add33d0c71696fb22565ba489497090305105623e85e5082a10a489256fb820e04643f587d3014a021cb7d57158bca195ab87d70f1fa15c4e011801b0f8e036c0405711a256444cac9958b0a924fe2b87c031009a012c8939101024e1854221570d8a8e54f4221570b8ffa075ab84c14302025b32b83c1432d315c1617e87068c1f183c32a5703828a5b4ab80cfd11aea35dcb8091130666562ab80cd751aee08c4880833f2b155bfe199831cadfb061cb7dcfd1021a40fa455c1ad03b916d607184b70af202e445585b4adf303a424380a4adef122405256f5810e0292b67c72d0b865a4a42bc87f10fa215c99d96cf089210bab79c57915351fd63fa8fd0ade3144c2c856ed828603cc0ee56e9891244b2b68c14303b91fd6b74903f2da2050c7a196ed1c5a03e489681dd021206140d481a5034e44bc75f91230af2022c0a887f50fee1fa43ef811900c204c4b5496efa2260cc488056edadd202840c056eb8ce613a2b74d6d102863f44b70c19d29355b5e04280dd01715b4683f96d12dae5b8489756e5ab1604aab6cc13f1fa15b46b72912320fe44b4b70912f2da235d46bb8f43030605f4b7481d72ce61fec0068fd1268204fcb6f8ebf2d525aac8809129067e0ce407e953b2db24492b74c0df2dd23afab72d07f2dca037c75f817d2dd35b7c7e856e5a0fe5b44b7256e7866e0cf438356e5a0fe3d0c0be9673020e3f4409f81b302555b8e3a9874d276d5b860be96b11fa15b7e0d8969c865f0cbcb6ec3250e0d5b6e126922aadb300fc3fe87e726761fec9a087ff02325ad40838007001a40fcb638fd11c5a014409581b3008202040d8912304563afcb5487c52202114c1239130adaf06140c58fd12d3a40fab6ac5130b195b4e1298366ada304bc7a156cf80220292aa6c04d2a995b3600d802301015b2e00c802101015b2622484b309e95ac60da96b0aa474ceca9156c789160292b62c07b2b715b0e2048428ad831c9c3928442ad7f01342029406ad7b01ac13a951703f2202440587d10fd6028c0068118ad77094c32956b9880e4bec21f96b78d82)))) (q (q (ReplayFast.packedGroup 6 0x15421d803490cf0ea443357df8cf6164abeed24105720b0412497bcafb71a34312882f2b86521a45dc8bb11b15f6609f812aafaf3b2c25d914cafab094417357d385a60b145b2549f8e66527a63cc62b18f15f46028804f0399240e48186870b1d2b361668accaf9f0ae497f82c0af9b587432a85f6a5574aac11457cb82ae0e52be4d2030cfa4762be3c69305015f1625184a7008a11aa20ac48908295f0e95597c18caa17e2bdfc3ef1e415ef607a82e6af77568433e92beaf7317fcb0e8204af6f230430452dd878e16bc96e52d58d924b52bdac26907ae0e62bd9c3c70b521e22bd8c3c70b521e2aa04d3930a161684a048912af5f4a7c44d88d8af5b18d4346936d104223242f48281090e1b6abd5d36d119217ac13986d2af5304f409557a78c461b4abd2c2cd2b4d539631a968ca63b099c11081f089ab476c98e84d50b214a9638282f7254a164a427c7170e12213c42687b923c653943b9568d8d625a32bd1c51f136616342c785212f4311e401a451f8a3e11dc2c5579fab4e1c5c1f9979d8c6a5e6ea748618af33094c32b55a78d5a1a3430c86352b4d59061ce81f52b9259049c75797873a1a34bc787bf2b915e561d482c52f2709649d65791a92219f4bb6578f83ea0974af3576792021994bb3578d8b52052c3c587890cca198c3738848af1710fc8ed52f7859a4bdabc4d20524f651fa9f6c4610b2a4fb2af1c2c704b2578c1405787abd61b4abc2d4d10c315e0e1d78259058e48149d69781904a2432bb5d41f25095206acf93072901572617583a32b9153ae11694eaaa7b177ca9e51f18ec247c204ec68301395ce61289738ad0f08dcb43533f826e4cfa20ac0e908295afe22396be814f08b40534003809a000ab39c12f2ce54eee3b693baa77f01549df48738d2221cab9ac39d2ed55c8606e9734adf70394b9056c18d1e5beab46c68f2d8157661cf968ca6ab038c9aa45b5811616d230bc6171795554635c95d8a9f7094caa846618cc253eabaec72d2eb915ae22c856aae6f04c4b9b533180a24cc2b45c1312d1555d60719574ad4b038cb5256ab81c65aaab50c4532d415dfe2ee95cc8c1f091c307565d845a59726d0c34d1b415df60978118aa0b0374a82557184a655c2ac0c2332b014fd638c93f4aebf1cacbaf577b81f65d6abbcc3b70f01549e12695268bd31a342f4554786ba551a8fdc6b523f5530e39994c2aa0f0374a8357778492081aa70c0e329c1537607794dca8d31a3ca3448e78486239abbac24f119d5d56078975480bb012402e4d6b81e235aa4c6c3e1131954ce3959532aee71a943c0524180864902bb8c6c9019e0b028f8c5d723e24aca04ec115013a05babb7c39d059a5daa9c8c3ab059a4e44aa4576d87aa480ab91c2f72e454e3e386938eaed70ef4ae89690aed3076c0ec8080aecf48641bb576588da163abb1c5a50b015d8632c865f29f15d7e2e39532aebb1afca99854f0c414c861279320aa6b54d4214575b84920b9abacc2510cad5d5e22a80ef0f6d5d5604695010d920342ba9c1b12ea21b249fe575183624f7aba7d57f040d5d36398861eae9707840fc567581ea0354b3a9110ae93004405d42b584d60ad4888574781ee1344ba2c1b927bd5d0e36484e28ad704e42b55741807e21743e2800b082d5cfe07a93fca3eb037404284b72d5647d427a573d8cfa1a1c274573baa2e5492b9cd305240e195ab9bc309023d1f660eb96730ff600343ec573589165412b99c47d0a015cc6a07864eae5f061cb3756bd80d20194b5e572d804e10a2b95c74d0cad5ca6128930eae4f027404d8688ae4b0404283550d81fa5432b91c2f500695c8625b818f2a095c76b5980b0ae1f00cc103551189a254420b5d1dd02d600d2246c69b08c21654246533182764cc2a1dc76d28755c3636383e30f395c06ac180f525195bf622e848cadf70b4ca1496e3a5261b5ab60c2cd0da50afe37b8758856f0afc33e82b685331ac414c568187a6518ab21c6472a89584e54a85c7181556a63508780aaf319d43c0553f92361e2a9b3c58f0b2214642e9535985f24fba971c68d2b51492e07993dea25714642dc858aa24f1c14b039612a20319b43d14d778b22068c2c5486783ea433242bc5c10f3d1846925967f0e0d139e2a7812a882b5b242598856802b35d46bb84e700fe3f4400a852f082a44ac9718574882b18442258415224d184600a86111fa23d0c273807f00fa5c040838867224e0134299912f0f8e5c3cb864867802a00c443384e70a5e110c10f8031002a14bc22187332a59219e01884e7002a14bc22186010c223d0cb808107048e09341299101219a444c0f083092a16046a3fad33b2de900563fa912b002a449c20a86111e86041cb4047f5802a449c7e884e700fe00c46ba8d772dc510567e8810f09ce01fc0188d751aee1054898845908a644ac89285470aea5b04a9d441580623f44088810f26ce44a403286111e86043481f84e700fa041c0148247049a094c88090cd22260c243fa912b02361fac3e9880b2cf61054b7a84511c5a543489247f59fa2043c08884e700fe35d46bb95912df500567e8810f0222139c03f8d751aee0054225844d225644c4ac885750a92562a00acfd11e86139c4339101048a444c12090cd0612091c8988611021a40fcb80968b0fca1fac3f68865101620ec9ac912f002a) (q (ReplayFast.packedGroup 6 0x7d4a439939916e0c4ac9bc3cd2b9114de2d78536b26b16740e554f987961aec13094f8b2671464a6459318d261a44570592fa5aa1a1c15e55ff81660b02458d219116144aeaff867b225564b68ff95c8b2571af422e889ab0a3118cc2859298e5e649e3ce879f324b1b142e6592384420d0abd0c51f2f42162aaf6d1e3243257b2c90c2212f9d647e35c85b10f0960d62eb98348c131acc304591d8b422a5ac8dd3592c3e08a2c8cc4a717c9645e31a8c54b1b3636418f591588da44aaa2ec2eb28ba567ac89c72f31e9644634688d0b21f05f40c1808f02dd5f0610297c0b21b0f24a40590b81e6034ac84cbf9183613b46345903b2062ddac83c5b9301560ce17d9832b20b0564c7e484187822102c56d12b0cf662b2c81cb9f09da2e02c80c72d0e0d63feaec881a8b7f11cc2df858eb1fb16ec92758cd86a61c5cc6658fb8d3e63aac7cc3170e0d63de8ff986923dd63d63d8879eb1e720acc2458f18d0e1642c77c043064163b69009442b1d71ae422e94fcb1d31e04339912ab1cf1704c0558e586a65742c71c5bd2d25638690c95c8abff1cb4aff58df878a49428f8c6b323e152661629498b1bb1ebc3bf58db82e60732c6cc203040208a290ac3dd2429635e06782b6985716bc61558d5aede2cbac69d89b16020b145a658d1b1922dac1d58bd68cc31d843305437876a4b42941c693250515fe2d094370afd494635d92849de33bc42d792509de33bc454b58cf8d5a1a3cbb558cd8752479a333c8430ccd198633086f111d64c34333c9152bd919863338660b17762ec5ec83c51651630ec6198cbb19616c42d48c0eb19731342d38c1cb1930e841ce8ba2b18f3b5c0c7909eb18b63145d183a9160963161d583ad15a94d3e0ba84a69b3b4d3c6ce58c3954e2a6c2d28a94b18316945dd58bf8d3a0eb4bb5568182ae5a022aac5570aaa146c22058bda18e461c1fc915cb1770f041de8b52b173090c16e58b78bae118cc1a58b58b82627ac59c5bd10e9215e39783e110ad62c62e3879ea7230d4c9c858af82c6477ac56c5b925bd62ae1f098a98e5e1e72aeac3bf2ba9629e1df8376b14b1704c51c1592ec9584eb098a950b862a5ab09c1850b92584ac49c2f30762624ac50c46302960efc2d38848b13f0f848ec589d87c2171c8ec589b85a60b345615899838a1e640e357e987c62c362e4969288035fa42004b099612189c5865897858a5cd2ae2c0a12b8962561da9358ab830d4cae0589387b24fba1adc2f106b60c72c48c6bf0c355f9616697e4b0f71cb4363987ab11f0d4c5cf48e5877a236c46c88e523fe209c42a984ab11b1a842ff588b87c662262e49532b10f0b34c43576f86a65dbac3dc5c730f5621e35886d6b10b011402185feab830ea4ae0587387b661cac41c72d0aa56206079928cb0ff1674c05587d8d8e61ee1f187a2b0f30f8409485c7039929e61df83bd14f161de23684a6a8f7175c35a846311a14a6e2eb947a82cf1bd417c83d32536059c9a3816525314eee39a93bab0eb04f4979587382ae518ac38d21930d161be33f8706a54b0bd4952586d8d82186ac35d7230e0d1356bc584d50a3d61a633386ed06ed1f561ab87d50149618622b9860b0cf490418f58658e520d743ad5863808205eac30c0e9267b4cf405253f185e64fc2c2fc4570f89617612c95e68fab20ec3ea439587ae0e52585cb0b0c4a2c42c2dc1352db1616602580490535615e37c875ab0ab1a8c2fc585388ba2342c28c6bd11a1516ea6f813528b5613e3119544b09b014c02a8620b0970b34358983b29a6061c1ff57f78d565fda247c461091d61261e1945ea67b4cf427a5847a5f6137a303c6ab0c561c6430355cba8524b1cae55845a6c602e23e7c08701ca1f3ac21c1090235610692981d6b07f18ac38c873c8bf71a8c2fd548f85f20f54a4795a0ab970eb4ae557c987aa5f22a2dc45728b522ee45d86d2b07b1abc36958178bae605a98ec2fb26395bf627696fca93f0f74a4f583b877a09841bd58398bae1ad446858378a321c1ac1ac6b51135108e01984232f7160ce17e8034a71f09741ce827d272a4e3aaf5d7af0da61b94af558318b0619a41bd581d8d5e6072c17c6c908e61a22c16c39d271d60aebcc9544b0531a94bbc582786560af2c12c3f307f24272c11c6c909bd608603f8656b03f03ecbea55c18d2607d431a95c10bd61ba49c5581d89da1b42ae1c5e92b861b42ae8c39f2ba25722939d273094d606e063817ab0330ef489154618d6220ac46488d528c24a7ac0bc72111d5605641588c9052e1b4ca30c20f28c1604e42292191056213414b83fb041e0d341a158118d7e1cac30e580f82962122c06c7c52af9088e133822303e1602e36383df23b16026272845b11a1601e23f86d6b00b063c7605803806205bac00c11502dd5ffe07d80b0affb1a7c4684ff987ee3fe223dc40908f55fee1fa8ff99ff2063c73d57f99f425fce7f7818f1cf14b6e35792daa0fb5fcc83e57f587ea5fd2bfbc62b0da5584681e911d0af2446a951d61125460e5abfad12f031640fabf9d03d03164472bf8c3a906a6444abf7c6f70b255fb624b849f0d11529e1ec94a6ab831a34ae048c5918a22c2bf5c66d0cf61282bf4c85511f55f9eabc8396afcb1ac436957e38e4a18729acc3d126b15f4e036888309e92b36be98acd16295c6e22b971aafc3) (ReplayFast.packedGroup 6 0x493613a8fbc871b684c581838d18de4fb492683b518ce1ec416995672281587ed0e872d33f949369f6838d18de684c5818c6705a649345d083a922464d6416f524d9606319c1699a133126493416f867522460eb43c08c6ca7db0e341ea8c6e871b0e342d4815715450e36d109789160631b40ad815f27da0e34b0f8ba1344e0eb4d115a27945628a43878c5906420804d138034b4472c0c636869d3426507ab0fcb0318da1a74d0983af2c3d5e265818c6d0d3a684c1cd83b11742587e388941fa83e4b2a9f6cb03344231b434e815f02b6051c5158a292c3e00d4bc482f31742688c1d7871108464fb45fb5789945628a40ad815f2c3e00d4bc49a27a5766896212852aaf13688463681572f122a8ad11cc592c3e684c5818ba104160ebc0fa90deaf134fbc5a7961f16065e24a798ba0b4430ed4cb9c78331b94b2e965878b0f124c0460c86bb0e3e31845a792cd18654e4e8f188930a161684cb99392b42768845a794a934460ed40ab8aa3078e31bc3d89a12a4eb1ad493a5a23b4424d645a75a2194560f0c5518a29078a31bc397816705f20eec0ab83992866522ad0fc77928aa1b4abb1c4632ec5684e1e19a12b43b16742d396931831686e0478034b06f1dacc1b5a1984ba685e1cf8376b2c71bbc37386e107425d9e1e0976132c65d9c3b95a158792684e47b8b4eb423010c18f554388c247ba9afd54307fd005e3f4801700b2046a46bc50b029616123fcc3a711ae4c1c9cc419b8296118c0cd87f9254e47fc2c286ef26bd500638d842d0d6a5002963d429258e4bc2d07c39b26b14c6e2ea931ab29b1d94ca65a0da292179c86b58b981ea0a8cc5c524b833e492ad05c3a106f557ce38b95f2af0b0f341d3976aabe75e14af954018c4e5002d04c6ad0e2e24244838901119222d48f186d30e7a0fb430c59eb919267aad03c28301ce09f2ca1c0ef01d20a0298dc699263563c60b198f127e14a8635692a0a9a31c5cca194d12be568161e094e2a4f749ec3c55a0384b247baa61d2b317a150c6cb6843d2862530c09392b6a9c71e2c3c4866529c5135e34384d7058168062e0987cb3ff0984c2859fd8b4630caa75c817101a53aacfdc0ed2db1520e3b086b908ba2344422891729060ddacfcc69911a1221e4438538b3ef189455a59f5a4f64e62cf9c6ad0f1567c61638298b16762cc62459ef8c4a47eac5ac5a327895f7ec5a85c102b25f7acf6c3a130764c1cb474609809a012c30459eb87e61b4aa04c463281153a638b94e9328567a648488c92d1922b64568644b3cf088413382b8b3cb11cc2de858ab3c71c9c3ad59e1884a60cac00d7273001677e07f82e6b3bb0434cedc09502dd67662d892cab39b188cce659d786a61c3439e54098d725022ceac4733325674e2e49334b3a30b4c96d59cf8e3e4b82ce6c34d33971ca43ad59c982b24baac89c3e1322564be38b8784a57307ac1a3451d82521cd42e286c9019e0f7490a81cd325e4ae4110821d338e14742ab809b0e0a0af44708344b38f050c04052b987ba171441692b92ee210dc1359832b25f033c364810101fe64bace2c1f32501670e288856d0aad6706243827ab37f1c8c3d159bd810a02dacddc045009e03d4990517387e245cac57d8af33410e561348157072966e62d193d0ad4703a4b5159b78762512aa20c269288166d6285859f26f51236229848cb367114422a848cb363109c29659af83e6188c94059ad91922112cd5c59f27c966a629685150851669e23088d0b34b4a04b53861cb3470edc3bf4895879a2252402c22d100964fe2ee993eb16f1d8cc5b594587b66512211c6a3084560be3b5982eaf4b0f14bd2535581164d522dac1950b6965ae38f996aa8d71daca3546098e3a1822c58c72d3161059e3408166a90f1a64a435571809e55c2cd0c3b502c6662c488599fa456020402784e0a7171a64a4381f5271556de34c8627290e56dc9fa599d8cda4b7ac48c72b312151662ea9458b33713ac25359998c56189c5d459978d426212ccac7bf06ed664e067921aa8b307d4a2c599184c20dda96dc69125b565b6398996cb31f1cdcc6e598d915e662e3398780b3130e741875987880e10a2a42d1ff254e5212b29c1af2ca5661635686d0b3071ae4bfe5423a6d2109c31194230a495216a428584b0a71a6cc295981885214aacbfc67b095165f63b2825d0d262342af9c70b2be565ee45a8666b2f3031cbff847509c965de208852ab2df1b24cb7578daad2495a44ac89524025e32cbad30d1236211c3dd850b0b421e34cb9c6630b0965c631591fa900b078440281fab2df033c15d596d887a1572cb5c6b90b561e32cb4c7310d861872cb3c0ad02aa05facb2c0ad08de129acb1d7612ed509fe12c82c704fd51ae2ef946aabcb1b0caf259618c562a7abf7c5bd08e65fbcc59595db2ba0ddacafd947122d65769838776ab8718d4ae1595b8a0a5582cacc691058e601c13f5957886e103acaac6ad0d72305aca9c051009e0712a5fd4bf120d51ae28c946ab277189c34c993aa84b1174368942509795ede12382b6910f5edc443595182b216faca7c3af2ed56536130992aabdf18d4af785e8b29709a4ca4c3b52f95651e3b2825d2ffb1174bfe59458b8205a2ca1c71725c1485e90b9392b2831ab49c9593f8bbe193c6ed593da4820d1a9c3d387275961b6399986cb277))) (q (ReplayFast.packedGroup 6 0x4b6a74ac66b0afa31b43508c590baa1a945fb816917aa1d94581825d18ce167c439842b085a503c63048518baa6442417c26128be4e148f4466b8cd62c0a3dec46127922fda1b5cc330a160dac3dd816917aa052ccfe85848cd719ac32e866308c63064428816917aa0e7c12e857d18da319c4c687bd154631848f4884510422324af3929f105e41123dec72b18ce1b14428816917aa0e7c12e898d154647a442288c928c24a7cc278b4e8cd705a45ea839f0afa31b43b38e952c3e2a8c8298c67108a1cbc1f0898d0cd617542eb986918b231841de975f169e5e2c8ed8033081a101cbbf97b88cd71cbc169869302d22f5412e87650cd661ccbd787bd18b2188c3128c610d7e551430e8b4f041e0ef414b588b877a4502b0fc16917aa0e7c12e857d18da0efc8f4884520a72324410816917aa0e7c12e8c670d2665f4af3929f0baa41160f986232502316274ac16917aa0e7c2be8c6d0ece15dc3548e9518b2319c35786b10d56622c60c8b4f18c22a8c42885df0e56052cbcb8ba130020edc1ef90529d2b319c2be8c6d0bba1aa432c816917aa0e7c12e87670aee1abc355988b1832318455188510e5647a4c0088451042579c0f992810c4619240b48bd504ba0b4c1cf885123d2211441082810142486442688c90afa31b43b383ff0db613ac74a8bf72ae648ca74ac16917aa052c1b587bb09121604b0f818f208a533474a58738eca09741cf9872b1171abc35886ab18322d3cc458c60b0e7226cbd7881b0c466714af3587184ba52f634997ae91c71efc1be457d945628a441f857d17ee238c388870f174231643518427240e14ac1008517257611ac05684a891c720fc3b788e3169e1ec447b43758a161d94c0b8375316d238e41f94bd1546263460c816917aa0e841de88e32b631d943b98909120261c4cff54bd960605a45ea83bf029620fc2be8bf70742097434e94430ff2211462c8821240e07ccaf38c66921f243c1be465b8dd61b7c37286ed0cb515f60b48bd50742165434d846106d61eec0b48bd50afa2a8c0a585810b06587c37086ef077650422bec57d0b2a1a6c0b48bd506d61eec37187110e1e2e8462c8b0304ba52f461999b5183221441bb930d121a1dd2a5ec7690e5a1444bbf457d8b2a1a6c0b48bd507421dbc3bb8901243215f4377850b1866171c396987b31ea2d3c1dd99908afb1654230876f06d61eec2be859d297a30cc39683e131e952f61b587bb336a52f2a7bcaa332a23062a2ad691335a5f92329c5df0bba194a247c69b0b2a123aa0fc16917aa0974a0f8845261a486441088c9123621349658c6f18ce0efc1cf82d30d2609f41fd81f3069a60a41db8bf70636674438299e518314b2e0b48bd5079a4b2c2d885af1832482c619541f82d22f549dd83bf2886051c97e93ed8a26573a9ddc3b731b9238e34e8b0290a74db4a43483f98ce31bc0b48bd50d1e1ab4581882384ba0e9c1e0836f907e0dbc37194f686df4a1436e883e86d70dbc636836b108e05a45ea87b107422c0c12e8377077a0f049f68b4e86df05a45ea95b106de31bc1b5884702d22f541e08377073e2c0a1b7c36f1742211c0b48bd510460dc61b88aa2904705a45ea836f1742214c5fb86a5073a319c4718823131a30643578b0304ba1a4caf3978f253e07cca2a8c5890a7319c47188531546263460c99d11605214e423816917aa0dbc5d08371877e5724581436f86d6319c471884702d22f54581825d073e0ddc4288c1933a2507a1b5c84702d22f541b8836b06de510c581437182d22f5442983712f121bb4633876530e631bc39783bf077a21445518b4f1832680435793bb189161ce429816907822f52bc4d87318cd214e633978910a661ce3498b02af1305a45ea95b184ba2c0a429c853160552f64c68c1890a7242c63386e3296231b40b48bd505d62e84174885310460b4caf383fb03e60d341db831aa9631a3c3b9541fb0522fda9f6c8f718dd4eee23187ca88171884205843e9e371a843d84dbf8bba1cbc3b4867504d64aecae7870733c25ee2428c16917aa0efc2bdc98d15450e36126820685ff0bfc136839882d30e34a548f1b07a64fb40b483b518d905a65a7885118de1aec3b093ed1606096478d838d342628ac514876f0d3a1eac82e8dbf07625e245d0859d240a05a44848c490af62342428cf1b30e628ac78d8a29328a31243b183db169e4eec58182c504b2684c5d0941f069a592c4c694d7183235e41fd885130a21a4c633541f9e360f6c5a78b03058a0964d0982f9131a1cbc60c83430d7a083c14b88290f724814a1b8c6ca7db3c6c1c692bca7772c0c78d839b07520eb45d08c6d30e6637278dc38d34262c0ca548b4f1e3607449dd83d52962518c1da95b0a7772c0c5a782c5071a684c63792f105be1ebc63683b5297a44cc1d48ba09e374fb41c682f91e360ed4bf34f1b96060e34a548b4f04b20be45519a13145628a463683ad1e362e841d893f1277652c46198c6f0f561aec96e9057122e061c41593089e372c0c1d6869d071a52a45a782c504b22a8cd098711240a242448688211056215413e83fb069a0c2478d8c6f0d76507c0c793089e370be41ea872f0686083c14a81871e3556c66368ba10e224b1a978c6bb25e24b1c42686dd2b614fb6581838d29522d3c1629a1305be42041ea87af21150e361c681631891) (q (ReplayFast.packedGroup 6 0x2d961818b651dc6352c2ee8c7b162a07d46ae4d4b86062d9477185dd18f6295c5f08b15075207d46a783b50f592d9652b8be116ca1eb418185dd18f6178c58a820b075207d41da8d4e96cb295c5f085dd18f61bd438194d50c4661ac1a183d116ca4e2458a4c53834e077252bcd5b14ae0c0cc3985dd18f619fc38085e3162a082c0fa8d4b1a9e355c6d98d2702e616446898c530af2052c6ac8ab7035233e26d9c25d05d60fe41f799952759356e52b8baf1ab636cca6a986f876e1eb2a6ac5dd18f6177c64086f530dd36ce5d78a570e060c7c2ee85e30719356e52b87030639295ec3985dd18f6177c6408db314ae0b0c1a698730bba31ec6ad835d175e2c549cac2eb0e2609740fa93ad272a0c3a9bfc00d2ef9356e2ee8c7b0bbe32040b4862731260edc97a4a578bba31ec2ef8c8126fe295c32781690c4e356a52bc34d30e6177463d8a5714aa19dc38086810e06178c2f0835d175e1c4c1758b15053609740fa8b65061e20c490c95c906fa0eec1df814705720af455b8331019253526adc5dd18f662847718baf1ab607d458a58a186ba0edcc49c7a9327d4dfec3985dd18f6177c6408db3a6fe0d740b486270c9e36cac39c39f16294dfe2ee8c7b1dc62ebc1ce937f162959ae086966ab0df1d5c0b486271bb5531e33b8681298e4aa2c35c5dd0bbe091c32858458cee1a0410e82baafbf17749d557bb9ed23d3c1478e6eaf1b41cc70f827521155e2634e968ea4fb49f40b393aaae93036c05256eba2ae43e413a8e58ad030b348ae54c98b8e5eea9d5c511299149f603b804527560f4c93e82452d0259dc1b354bf858a0b4c4c44777a97e1dda908c3a10ee94726c199210a37f19b4b754ef3a3923bcc25a91beadb73bbc25d91baad2b47348e184b51df157fe28895feac3f14649ec55ff8e6a1572ae9c72d0a3227f22bec4730af953de362846909d1521635c992ea8d710b45e8545f8d7e1cacc26541f8886664a9e7c7090d1e1ab438b93cf283e0f9c1f49786a83f4f3c384868f0d5a1c5c30c979b33d6245a9e7c68f0e126824b47535f859a4d7cc4353198d3a680a985c0432db54c267148e4b06563902009c11b002607ea965c259261127f602880550ab927ee4fe89fb00694a9639a82fb0e0d11962328584a4eb1ca447e5053810a611276ec489096e5412637c3f707e24642636c4690842655a633c20f2bfd316609e94ce9893244c8ff8c338782572260cc3b50f022fde33a976c8f7f476c98c978a85375a443df979480db01b43e2886f0fba5d2421842958536199414a419b877e169c0cd846304c2052cc50858507ee63cc44c4bd58e3e65d25a7c3d732952c0e34e994e945316549ea4857868606cc1a3483fad2a10ca3fcc463336a4f3c2614593830e3b722bec6c509d10dfe2d0850b32ea52141bf89130cca1e322bdc71f0b5e1e321b8c6e30ee50dae390927482d30dac62483710afa31b40b48bd50af6483c0a38b03282a316442b87f88af70dac2898c4886e30dac62485130afa31b40b48bd517ee1a6c2bd8ba12b3e240490c883f06d63124bef83708af715ec5148a2b06d631240ae8161253215f463693ed107d15ee1b58c490a260dac624857b08ee16422bdc36b189215ec2be8c6d107e164c3c88a2914561644551c76b0cfe11e4c3545938afa31b441f872f145228ac1b58c49254a144c3b5986f0b2515f61b58c4902d22f543b2857d174260a41db977916062fdcad4867304ba507c62c8c67154617540ac99050b7e163c6198c190b821abcbfe8c6f122e4a5a2bec85716065e242be8bf702d22f54ae483a3108a20844648c67169e5e3c62c4b4f82d22f5412e836b189211b435282d32bce0a040f980a12502129c31195d28afb215c2be869f1605215e1b58c4902d22f541df83c1077a2a8c63798e7169d15f6581836b189205a45ea825d2b920e8c422930d1192246c2be8c6f18ce674460c87bd88e616f4457457d86d631240b48bd531d64b2ca7b457b86d631240b48bd50af62a8c3de857d18da50145818c590d32215c38995c903ea21149b685ed18c310449ba48578afa31b4cd18ba08afb20fc1b58c4918c2306442b8b4f0af62a8c2be81470f7a4c2c422882b20a54c2e0b48bd504c2682a829c57b154605a45ea82610f7a4c2c58150458e3a1e3274ac6f70b0e1e6a630d9e50dee62ca42bc8f7107d15f642b857d1741215e0b48bd506d6312442b846d17ee1a6c2bd8aa30f7a20fc47b9481169d215e1b596f118911ef60b48bd5079a6854637466baf1a05ea2becb030d3a05a45ea83a704ba15ec551836b189219ac289857c8cd70dac624816917aa28ac51485192416493c9078591183216742dc8bf708ee11e46379723079a51aca4185d718c115f61b58c4925fa16342c884732b9e174a2bdc57b174215f4cd18c6c8afb20fc1b58857189115ee1b58c490af6215c637457b86d631240ac816917aa0f04c8285bf18662c0c60c95c9240265aa1b5cb0318ce05a45ea825d06d631bc2be8c6d0d261ebc1cf87bd2bb50dae2be8c6d0cd61a945fb84611d2a3064822836b0af5411674a8c192d9e0eec0b48bd50afa31b433586a118b2319c5819797174219bc28895ce9d2b15f4636866b0d4a2fdc23086a118b217540b48bd516060974633868b0eca1abc8f788db1d2a30cc822961f15454116c3d8b4f058e) (ReplayFast.packedGroup 6 0x19bc2f08825028610a425380f918a63422412cd931b9e1bd42ee85df1b961d6c39c8c251a9e307a05fc7010bba1784080842908fa02fca8281851a7902fe75d8ca3017e325441288e102760674ad948e19d76322a412cebb008a322c646808b047a03842268101009202cc028933102764ee40838c890f8e04c464b922f0496324c648828d03c202ecac087e1902e1f8205fcebb0166011441280bf191601444708c970262322205fcebb020202fc14394c719260a4c68948259d7610ac37a86770cfe1c0464f8d77033a068c0d084e919421e8c41240bf9d7602cc0228c8d1b5e022c05f87dd0fd2322c02893b9020e04646444daf8202064c689cc9b26ae322a64fc1011aad31e62158c7901ba03846898ebb1616325263cc5dd0bc210a423e842b193e1f443ee97131a26040475d8b0b192a31e405e81851aaf1c0469ec1dd1a67050c2934c79850e0a3463c8c929a2702cc6994c9f8bba1784214847d085602cc33b867f1a260614a828d3d193d344e3f485dd085602cc38085e31a260034042808b1a663aec64681730a4e3224329811d071a5942689c0b30856344c2ee85e1085211f405d87db267602946998d3d9d761fa42ee85df0ca24fdc1268c9719225cdc6444d338cee19fc64fc4e3193e1a0438185dd0bc605c46a58177071a0e5c1908dab19ce2b4c6aa4d138bba1784214828718f2344c6b4828d1afe094433f866f094e03e416e4d1d82024882689c1011d6a0772688c5dd0bbe178469b8ebb0852323c23e8039010a037405287d10f9a4d0405d82871a2231e4694828d273634aa688c0491a8211346688cf71a2234b4098823f0f8934461988d2905260cb46994149829234f40a488b90cfe10ac33b80b309d6138c99e86810e0617742f181711a9605dc1cb8daf19d253cc2ee85e304162b4c6ab41498cfe10ac33b80b309d6138c22488b90d021c0c2ee85e30292344499e81711a9605dc1cb8d1d199e53cc1058d1315a70c2c5b38b8b074e2b4a99ec67f0bba19bc2f084a7085134466889a0301c6323c04284892679680eca78cf6b3fb1e642e858b38a8617320a4c5dd0bc2052423e8428829310ac22480e309ea21ec9a0957526aa038c27a887d114221fc3f4867f0cee02cc27584e3028e19fc2ee866f0bc210a425385970292052cd018177316634cc6688119065a67f2d01c6810e060e5c5dd59fd826234b2aa7c6950e1e4ad299cc0e3016619dc33f85df24b24bec25684e509ea153c43d98b32a9d3aee2ee85e12671209641286f50e02177c92c855d1d7537366e684b51b895b8609d96e0b29f0144086994eb3d71d3432759e18e02149ace2c4b709763702ccad509014565d6b228168b2d71d5c2ba59578c062f42b22c5dd0bbe5912ca7c5e30bc20104d0d52a984860a8c95455258eb61ce40b45523810e039c051400f807609d405195231296003ca9287c0b29708f4aa65945854e5a7ac97c7e72d69644624480a88ca7094c3a98652b1eb06940ee58f383624ff2c75c0ed03ad62de02582330f8148362ee85df0c9d36860aa92989b1f48349594d8d9b1e36846c658b399ee061c65452938da64a4ca585445823e01342269444afab0974cae4b0b96165f52c50d8731b816116c228d34b12712b492c58739b9e180c6b458459a52180c6a04d6d9bb635b43018dc8ad77093cb4b566783564882458d48711625722b18c5dd0bbe5aea641cc8318e158be6478d2b04ea349ab07c0f32441346668b8d1907f23442a6ad487114e241c90254c784864aa2771c13b1dc5512e03e8075298d4d5e09d8c5284ab087412a5339893610a292ec5df0bc2151c2214ee381fe314a6a7c62702d1320e9ab8c4c98531aac3578c28962303c40404a5785d60e941874825904a2c443d7835d14ae17742ef8c829a9719bc0bb8780962320942ef85dd1622193c1ae8a57190731746328ba52fb62c1a588ca570bba177c62e963118c9209637a8703104a3ad45858b1130d60d0c1a38c532c6d31e612392a8975b1bd438087030df6069c0d093bc96231eb4337878114ae17742ef8b0718ba3194bed83b717492c2e2ee85df2a412b363559600904b295c37a8c790f5e1bd43ad8573162220945668b0b24aa350407986f50e0607740d5925c959b1bd43ad87030ada1bec2ef93bf162220945d685730cee19fc641850509d22b341738243068e4ce4b5885cf25d6141a566cd8324aa2b346a098451a960772641c103020231fe92a8d40975b331c6e386770cfe138c6e784b518392c462ee8c5c961734c416f482594ae2c2c63f85df0c4a2c44412841111731c0429548258d1a177c6418bad0e260ea40fa85ed1a9e22e4412978f1b0f0ed45e84c838e060c7a63fc7ad0dea31e62ef87571bb631e431a8625190531e62ee85df18f231fa6aec6cf1b0d2c2e2ee85e31616082a6adc7ad0ead2c2e2ee85e32eee2c2a698c6f50e060a9c1518342961717742f182070e062c2c1ad86f500fa09041a1834718a659b46988d2d07e634aa585ca570bba177cc378d591bb6361c1698b0a9ab317742f197769a9719dc34083dd2c5e069415e4b659a82599c6954a5794ae2f845b28baf1a9635646ad87ad0766512a6adc5dd0bbe535412686509ab3352c5b28baf14ae2f8438183b10635352e5b28baf14ae2f842ee8c7b0bbe3204337835d02d2189cc4987af2c1d))))) (q (q (q (ReplayFast.packedGroup 6 0x6140eb4aefa6fe0292412c825066258f2569c1090f8d29261298b72947719dc34085df0bc60914114922f0656040ca0d44f7830e13da470c45509ea4ca42b248ad830e55d2455c3f9192d21ee07580e5192921a60c68d0b065a36f2412c04d00963592401c18726c65cba37dc0ed2cd118a62ef85e30f8235246c688e72cd913de25a8802824b00ec01e8cd4817f35fc1fc8d92801f22e400780bf33c203cc0a1812503b90e5e685844d1a0d0826046809503010496027804501e648dc33f86810cde178c2f0819f09ee2b4c25380352746141205fc00f017e22e43148209024a01141cb805517062bbc75d887a8c531c046994397872e01446544397824a077402286f50e021c0c37d8aef072e05dcb3193bc872f32ac65e8cc3246e011433b867f0e021a043818cb9072e060475d80ad1982138c94c8117034e06a465d8cc506da15e42598bb884130494022867f0e02178c2f092fd1aee26cc03881dc824b17742f088aa801f003c05f88b90e0232b40928b0b0c8a18a410485268c8b1d3cb184629917202fc65685dd024a177c3288d2d1a56334409885e10bba10a402780450cfe19bc2f18247049a34a46938d9b094e023401a810702365a1c3f64125824a3aec434412590d2334402780450bba178c2f080f1011a00d40838125026204cc6968d3b337610a46958b650c89049602785e10bc601140468035020e334469b8d41115a349c38088e101de34ac9548d2903c204941438cf70c52046c3f288112b02209469a4629aeea366a092c04f0bc2178c022808d006a03c438087031ad603440928629022d049633b867f0bbe06fc092984691c335044568d27047234dc22b88e1009e17842f18045011a00d408387c719a12386380804d11c122b66a0804f008a19fc2ee866f0bbe178c2f08bad1a6e115c60f8d2d047e33446ac9237007604c46958b65094e03bc078808d006a041c6108d3b115a1cdc3e38a491a9e28ea456cd371a5603bc5b28d4108ae01142ef81690ada15cc97d80811a6a09040269845115930866968d410dea157ca924c1f8bba178ca784b11809e011433f85dd0cde17840a284291622129a5d6c04f008a1c0407b8bad049602040a28526975b177c5de8d35089a3aec64780390bba178c6968d590416490469583031a52039c6688131023e1f9cc5b400f817e003c6a24869808a013c67b966b02f5082675d8b0b10d2323c69580e70bba1784214847d0ca63344696813101521f443f4811f060608246cd48698bba178c1c6962e8c8b11f469b8d4108ae17742ef80ef047a13ec43f87e910d2047408c812d026233dc0408d2d24ba091412598451a4e31cc32281f5161122ae4558428971335746ed48ab8cfe19bc080961889ef178c2f0804f011a307a007c8b9008a1bd434087030bbe178c2f099e1028658e400784f702023aec610856d0eae4bec28281dd17120204577836303024e8c1dc8035073222ac5d64c2189ee04040a1943d03ba332437a87010bbe06b40d2855d177b133492c44f7801e48dc022867f0cde129c27b8bbc983f2b4c01a4bbd81f219dc33f87010e06178c2f0943d1992013c046803515a6034c0b8811724ba150c26f4ad38e021c0c0d2819f022d22ae02787010e06077457781a5022d13de33792370cfe129c07c81430cee177c2b688ab09ed003e91b81430cee19fc33785df001e483456984a70ada03e4455d2fb09c622ac26f400f8ca62c2c75d810102861c0c2ee85df0ca208ac126831f001e63d4686400f994e321c65a8cb3195e04c4b9b830901ce52bc0074b898bbe013c0298cbd198e32c43018a2089ef19bc91b867f094e1bd43ab8cc9028603e4022922f0cee1a04cdd84f695a719bc91b867f094e19dc34085dd0bbe4e6cc358cc909ef54046b581ab057102fe45c80bf15a613da576c68d2b852b4e45c8aed0e02149c2ef84ad24b267146e680450cfe177433785e10852129c0b887010e0612b433f859115a6045c33784a701f2178c2f09965006a5b4437a8703035e4d1a577c62903b92bb608084ad0a092b4e0d498b289ef177c25692591a6a12d425d8d371a7e3aec380852702f65ac467b40bf8e0202fc27b88e19a6a33dc412d25d0a4d13de45c85dd0bc213dc75d842908fa209464e9505030a0404683813b03b9209675d810101660114412887b80aa1bd438087030df6149c92e93bc904b01546ab862982a6368227bc0b3117219dc33f87010bbe238445c84f7016619fc33b84e30bba1a0438185e3267a338c1c6817102ee352c6a892231b4e0e5c56944f7904a02cc33b867f0e021a0438185dd0bbe2e0c2718dc719c64cf491b847d02e205dc6a585911a3e369c1cb862909ee309c5e883a715dd18a66108aed074e2ef227bc03b08ae038c02486250c5213dc993887b02664d046838dc329be06140ca98b31b892e163e980a2970719dc33f87010bbe238692c84e52c6a149a412c0b30cee19fc2ef8dc124b24bec272854f1a1105263e99712817f22e40a48d1118f202fc33f842b0cee02cc27186810bbe20946dd88e1170662846b482c105262ce25c1c3311a1123866dd867f085619dc05984e31b2623841f68d7e91c3364c6738dcf008a1bd438185dd0bbe35646aa831f06122e145c189a330e6189c1218b89266e1d6a412c67f0cee02cc2718825065a3422412c67f0bba) (q (ReplayFast.packedGroup 6 0xfe43e0844d1af51786cba849089f7018c00788ab1929124600799e100c607442ee85df09f61784cf584908bc313ec007806324a913ee00788b933c202fc75d806310f60494097923708fa1bd438081450ca6328c6c1887d09ee10ac69183970ffa075c1f888691bb636f46638751065a5d1c2ae8574872f4cec3f38aee817f018c45c92370cfe19bc25383970bc2191405f8dcf1b06220c11d8d96817f191403180bf09f608fc11e8d70817f191422b80be89f7286409288b9072e003c322866f246e19fc253812f00c611f40e886fb15a613ec43f8d188c8b19bc2f08397117248dc33f84a70fc62284322888390fa013422488829143018ccf088b90cee1a042ef85e30456358458898270451220e0078125025e2b4c691994f1a1519163f1864508920134cf081450cde018c2f08397117248dc33f84a7001e0494097847d008a02bc9178bb915a613ec68b887fb29e33f2322c6450bc265d443ed9e11b8e497468544fb8076115c36784fb10fe1fa4b5747e38c8a1784cba8dce8df7003c45c83970cde48dc33f84a7024a04bc5698d21329e3422322d9e10ea2374c2ef88b933c215b497d866f0ea2051403185e1246e19fc25380451712317c057922f1ad91786cf0800f03a217742ef864f0e9a58da05fc00f00c602fa1cbc063001e03b40758d7e824b018c45c99e1001e177c66c812525f615b42f09631072d178645c99e10bbe049497d856d02d2591467641259172678491b847d001e33a4671812519ce018c66c80eb0892178427d887d1142166c3b7866f0cfe129c02283f907e2336c6708cf1028a19143a887a9015e1e649178c228bc3018ccf08cd90bba177c3678cf133d633b2092c00f00c6678466c812519da194c1cbc3f919b5049645c99e100c6336402286770d02177c1cb8cdb028a28ec0928cd701ee180c15d8ca7051a2d2a1cbc06319b20fe4007412591723aec00781d1008a0494653804f02f659ac6664125917267840a28045245e335c3018c8900c6336491b847d0cee1a042ef80b32e260a3415d87d1130e205404095810496078466a40639172678491b80450cfe19bc03184a702062c2c0928ced0df6338c1cb823f0466336c91a8cd6872f003c09288b9072e336c09a80631912039401c866f246e19fc2538b0b19da040c23e954d0fa20fbcb8996f519c2329cca28cce872f018c45c99e1024a19bc91b867f094e040c022932100a23332092c8b933c219bc91b867f00c6129c585800f0e06177c09280e501be328c6438bbd255266ec64e8c931ab20c7c64b860319220c245ce4125801e04bc45c99e10cde48dc33f8063094e2c2c0818045072e1f443f4811f060653d4092962b1a1601449904125824a19bc45c92370cfe018caa584a6824b22e4cf083970fa21fa437d800f025e0464083933b0ffa075c33f806303a2011433b85e30bc2287cb22817b006a05a404a856d0ae613a4a67812519511bee45c99e11616177c97d925d0ada65d468543979172678403185df0fc61bec1cb8c9d0c534bec2b69974872f1f8c37d8629001e04bc45c99e10cde48dc33f8063094e2c2c23e804509ee5c4c0528083000a00343e3839700a2497494c810d1a3d0e5e2ef8397177a32a23f1c8b9246e018c585847d001e011465184f72e26348c663804f2cd6342a37dc04d001e04bc01d866f1172678491b867f00c6129c081847d008a113431487c10f8e1f9c006811f014a0c0c64594f500a232449909737192d18a633788b933c248dc33f8063094e040c022823f047208cc3148c97246a324a314c8b9246e2c2c23e97131ab235249548cae89ef0394b5a84f5a95e5bd2092c00f01be04bc01d88b9246e018c585847d0bbe178c0c68c8b072e342c682971311ce4cecc5b8cfa80c718a40ba80fb0bc61774bbb88b91d76678400780450e021c0c09280ed0df6339c6aa8d21009e023495499bb2d6a4a646b48d930fda045c184813f010209440318dce824b18a40ba88b91d7648dc23e800f03a213dc6738ccf024a329c0c388ad0fc64d0444187fb03ae01a427a9339096a338a456c00f030e22e42ef88ad29be624c67141258bc61774bbb88b933c213dc66a8ebb19ce18a40ba8125246e11f400780450e021c0c027808d255266ec94c8cd719b6045c025822d026a49746718449301913de07d88b933c2003c02284f7009e0234cdd9299020e59cc0c28d3101a113de314817501f6178c2ee977711723aeccf0800f008a13dc99089a3183e33d42f185dd2eee22e4cf080fb008a4c8431481752c7e3aec6908703063e19dc33f85df027e497404084e304a2090c68a8d1f1a4612d4b324c1f8212061cb3949a3801e04bccf08cb5195633046578ca9046e497465e804d08922b4a27bc00f025e014402a8d09117248dc23e800f1a0e32a467a844909ed18a607d85e30bba5ddc45c8ebb33c2011433b867f0e060c8460f862933764c84028805509c634246838ca919f2340c25a830b1345309622492e49843113497246299172003c75d862901da3082314c8b9183e003c09785e30bba5ddcb28811f0fce1fa475d85df1b1a239c610939b0c5130866c983f51b5518a600796611172049491b847d08ae62dc314957d2c99307e45c99e101f6003c0228cdf199a0144990937c977308ac2ee85e3040e35225d6c0f532891fd63fa87c09707) (ReplayFast.packedGroup 6 0x361461189b511b627c424091ee94b3280452c87171402294450186bb2f4a637c52189171192308e0218045310a17f434597a6977b12248a14a1d8f061eb2508c2eb29f10f2e50182590d7626744e293ad07961e1c40d4a0f904a26c2501c39512f9049618281248bf7010c02285fa940328645008045144659dc29585131846280c9448a109403278c0228a010b3a50bc6119677143128060228041094613ac511868f143259dc50799850c462802507ca2311b2478c501d9cf140528060228a192cee01d451180410946141423484a90cda12b40219207140201dc00d8a0f142e189450e861b245a133471290fb21da3accb90818502563f0a507ca230ede1e0c03a8a170c4a179c50e861b245a01143d691b8941b157c8f5436f874e0dba504c973332e25924dac043008a1a8c2ff49a5a6461e2a4abc6ad0da51e1631185558d5a4a7a1caca19072a0114629967712ae283c38f8785134a25cc50c9383137e01e403b80750aaa0e543c18043189207d44ee94a907a2055c0b1893f0b9e0f1c87449a592ae0e540228a192cee283c38f8785122e23240218a4314a217f42ff86ad0c461a2c36982d312e51e1603c807700ea15541ca87850d5a29424abc045143259dc4d2896b0d1e255c9c189b50ee61c444d549b587364d64a6549678e5255148ed82270ea60d1ca7783dd2b09255e03c807700ea15541ca890123c64c044b389b5339e255a4dac01f2f1601e403b80750aaa0e54506871f0f120eec1e08a3513ad269650c80452cee01e403b80750aaa0e544d289b5260228724dac045143259dc4d29383072a010c48b891311921ee490289b50d6628244d885fd0c464a7c4db4a098d3a28649c1870f2732683c5de49a58d3a28649c1807900ee01d42aa83952c86551431189a5122e244c3dc9205136e26c4356870f2f564e624d2ca0929aa26dcce789a4941328e4ce78a0898a7309c50c80452cee280c50c89870baa4e0c1ca89ab14221c4c62986ad1445314e2858a19270626ac1ca871f00f201dc03a85550ec21e1448a88eb05d662544e74c27b32e285a611ca030b4228424cbc3b5132d2ef69028773074e265a5dcc9b10c6a26da51ac26929520be496682270e665dc492f4395872a28d2495c92b0951268e2ea9344872b011403b8395134614445dc49a3872a268c03b80450a5215d4c3d8930977315d429643958d8e1c8c4c38bb907c65c34bf4987d0f4a28b4508859d008a59dc5de89cf072a309c61189aa984f09a403a807905e65ed417381b90579308e3888a0300ea1414020804527ca308a1cac39b07292ef603a8505008201145de8c238946278a5dec69b0b2a48444808893278a280a5dcc9a312612e263d288f6965b1a3c3ba4b11832a3ec2585d06906164232577c3b9030528ee382852a9347268c50c4a1f82de618a50cc077008a56f2500c04513eb1bdc29549a380ee061439189a3113a0f6400d80452cee04ac296852b0ea227ce38283449347273c47b87a5130e4e0c1df8a11145a288c4d598c902961a3c38882eb2821261e0229374925711a428248ad8766484a441c0cf2e7a5dc243dc9d5332e277237dc6950d3a2592329c69d2fa918a604280dd332a66f22aac62901021bec31480810ca61554441887b115924a606786c907ba0af415b8687044e507a456c0cf003e167445682270886507c27084690a0d239e2ea889b10364eb2456c0cf07ba007c021859d2ee20adc12b868704d20b0ca0f92d50c2e5514b9c86232706590c4d588ad10fa2572456d4e7141121ee06783dd003e1674cea8443044e21ea441c6290102011443fc5110a551556314808111ce21fc2ce86290102007c32983dd125204a4456855524d611042ef9545110621a4b69492991ce18a404089f70b56280a473c6290df6020243fc87f14211d069fd8740915b1cd41a283410e0a089c455c4410ab922860b997730f59220eaa282270ea60d0243fc5a513ed155639a81290aae1554382949e90fb521c1d1938690f70b9c15b46538c520204329893090d31cd417898368ca7194c31480810b3a602c9f18a350b6227da412c3b70fc5194e31480810ca628423f1c2f131dd194e31480810ca61bee2ce980b1469194e2d489308c531674c058629146d191602980510e0a1bdc1a5463b80a6013c343867b058118a62ce86290c7619141ee96150ca627cc2d0815913e9194e2d58a048c8b191449585ab125119162d785b113e518ee02a805300a2167439a855d0e0a14641a583dd0c6318c42d485b113e918c649485a5125918a602a8053009e01442ce86c9243611ccb9e82c107ba57fc31485af0b522802314c92b0b4224b20b2c16506025ed22f0c2a305c913ee01c80492c9113de1e383bf1659124634e9784824b0c247b040bf837a0a9c0684063880a10ba007c00f024a04bc01d8063117248dc23e80bf1d7621ec24885e109ee1ff43ff8397192a652c64e44f7801e22e405f8ebb00c621ec092923708fa13dc1cb8c9509f6322c1f8832d193513de0078125025e22e4cf080bf1d76018c43d85e10922188c01d80450bba177c27b81451476358441287c1089a37243a881690c7618c462a45e1892222e4cf085df0c5113de0078125025e22e4cf080bf1d76018c43d81d7030a124401d923708fa07442ef84fb0bc213dc2b68d1925f65a74b1e8cff047e))) (q (ReplayFast.packedGroup 6 0x4c343dd890d0b0619743ba4045870a04341a540438032020499082510ead010600c81032e524c843ab4037887e54b4221860d09c9007e00c805126c1007600c831d2b5e1c1497c401b807e121c22794068033280c00c801b003a254200cc01d0032007c9c1896e803f00dc00e891d003d00de4128043008a1a2c2ff86fa803f209438483bd0742098400e80190606010401b80432d1e67b44838901121a01d445a921910aa0b2c164837705d21ba417682ef34220d341fe873d0e7e116409b92e50f861f043f5880d2676046c0fb96571bdd007641283ad0036006400f801d077a27549cc93831212276c46494e513ad01d600c8901121a486442a837707f60ba41a69a10803f007c1de801c803f010c02285fd0c4626d412c82c5104a0eb434e801b0ebe275c4e286b11846580446d86df0f72207498c84830ee9007600c82c5104a0eb434e801d0ee6243417888552c66684200ec019104a1c249c1816880374e3400cc481072a01d400c801f008601e44d5807701aa0f2c14482e50516188c00d898f14a227fc4f885fb059a290c4b9862503ea0a6c5268ead13ba624405a843f299224fa00dc28913c625741ca897d0ebe0a2c31185fb0df626ac1d7801b2f06285a00dc2590516188c2fd839500ea01e417283cb003201dc06a89ab0036007400f804313f628e435e94bf03ea239c7568463016a2854c52893885170a244d5804305160b844f6896b2712481c51c42e185160a244d5848100860a444f889732712481c5214291b3d25522145c39500ee26ac240898f131225ec38886af2c02250a144c07713ee0a241ca89890d5e26ac240898f0e2213b4b60894285130a243688075072a01e4170807708fa140c00c80d51356010418682c7051609d41488de6861b1a7c12c8075072a01e417086bd08ba01dc23e8503135612040218d811e8e434c6be830d061647bcbfe88db12121b5c3b98a50851312044b5828912e51b462768a22852301040218df91c4638d4184828f051a4c22145c48114a21a6c4d587110ebe1af403a807708fa140c1e58019072a03540208043008a354c8758eaf1c4602d4245893927aa24244809853329a0a444eb83db21cd0a26276869100ea01dc23e85031356010c022875f0e220a243b987710516122c875830b1ed50a2e02080431bf20c2c711428989da1a4435e845d00ea01dc23e8503079600641ca80d51356007403c8909120221dc46486d70da2188c14584bf197e10acc959891051208a475c428b89da1a44021828f05160a34c958d671b7233946a9832b06123642498c2c72f2501de03b83cb879629542408a5d072a264c4d5954912122324b4686230086011449885fd148d24c61e583951326120452e954912122084bca897680ef24c452c8076926301dc1ca94bf12d522b60c68f9e80ef01dc412c481145901de36289ab072a007403c83ab00ee1c8c511868f2a92242448688c910aa24c41fd834d131a25f4a40968d139e188c41288ad312208a2498c0770e460eec586839512fa0f0c498407793560e5403a807905ca120403b836702d20d4c3d89120915b01dc00d83d52b420be42738344904b1cbc1ea93728fc757240fa921925b112061ca807500f20b941ca87e3297e12044128041008609e68998e3d04f2435a3f1c96b104a010c1ca894309020b348998f4f21ae0c2ccd189488903209424099970ede0e5403b807500f21e943f1865705ca0d9c456896f1412250c4a4896b06a60b3431a911e915b665c24087a5104a1f8c021839500ea01e417294bf115a28fc43389ba915b209403c84810f4a665c32b839500ea0b943f194bf115a01dc1b397f1177122b6020804321aa38ec13c9130904b28641da84810e461e9441283e110f71e743369312904b01dc03a81dd003600644c38a1e894b1c4ca384125824a45a41858f5689030f2cccb8a4712ee129424081f5104a270a252c3cb12ee665c523839513260edc1da89c305362782240c3cb072a264c4bb82c526e2010c86683a90fc6270a1e5c96527062574501848104c20da445682cd137e665c35d8693073e5764aed881b11b2116cbe3988708fe13ac25283cb13cd129602080450d4a1292240c9652706257424083a913551206456869314060964166839500ea01e417289bf0d761d840208043008a21ec8668e2d224a35cc4cb81f50bce5ebc22d8481133a1a942544997984e26fa43dc9bf1402265c4d883b510f5265e4cb89be936322b43498a0304b20b341ca807500f20b944df86bb0ec201040218045271207d44739a0d1c42434422d8779090212a44f148ad872a01d403c82e5137e665c50186bb0ec201040218045147226c44eb88ad136e25ac1d482590d324e240fa94bf341a388486890cd11ce1de4240845b095227b24d8c9bf332e28e450189b1136e0a6c4b549b1a70625964df816912ca26c44128a1c936325940b489bf140625acc6688ad136d25960b489bf332e280c50097a5141e21ec4b298cd115a26c2507ca0302d25e944df99972ede283a624c68d078a1aec97b92912565287638b8a0313ae26dc50883a312d526fe4df839500ea010c03c8c4905ca287486b4c499402294452cc2cd140526fe5008a5114060b345008a59270626fc4b98a1d1402294450186bb0ec20e5403a8041008a01e412c869303ea0b8452191491c7a) (q (ReplayFast.packedGroup 6 0x253c38982eb327214d22f6c25d05d600e401e803b18660f044228843104220d414183130dba5d8229ac03d007e1c4c2f6427f807200f413f44bd8e4210b435a859f08c6142c29a84bc803300649924cc1803236fa551c019154532fe00c9768997b00648e44cbb80324ba265cc0192861147600c851c996b0064ce34cb3803262ba658c019333d32be00c92a2995b0064c194cab80325e820b3c01902cd32a600c97e0994f0064bd14ca380324cc2650c0192e4505ae00c816a993f006489349b3803226ca64ec0192e51326e00c9606992f0064a194c95803256b2649c01925f1324600c93b486c300641b04c8f8032477a646c019256d11ae00c846a9917006495d4c8980324772643c019245d31e600c922a806b006401a4081803202025decc79177a45442439144977b122c5de4c799c6e38d42428e3098db392413a90e498c31da4c804c53a4f652c2613c6c70d7e08a2612c019261d308e745818d1f69005e01d801694731ac451c49dd809a27724c7c141131d0e5e0728396905f0e7c6d947f98b3e1fe21bfc71f06fd0f261e4882e97731c2ca004a698ec667fa511c699144525960268964872b13b41ca4a658eda510243ec25d10f9298e1d1939494af1c4452b4a5d81e6599a205c67b081529662f192a489af1b2426b467f8e1619fa47fc6c711fd247607b891c80c7111c031411b88ea046a52ac3ad2f1102fe07a80be946b0f4451a4a51845a5c42286c0df2e5d119628684648a37146c636457d8b7a15f2526c0dd3379291e2dc95d2948719a4cac4a3f8792612a51cc6932bc528b6386993a8a6f1c7c29b4a2b87f25fd2511c39d2f1d287e1759988943b1d84cc14a1b8e264e2a50cc70b2bdd285e3b19850942b1c34ae04a0f8d26579a504c70b2f3d280e38b979a8cff1c5cbce409d8cfe0272500c03f2d7d27fe34896fc93f70064128933693ef5aac9a189388037121cba087d1014a0014008801a93e318549df49edacfe589a4eec0ed184926de4db90a92192066475549b7936e46c40c68ef8936f06440c78ee09363427c1f7916a92fb1ee48ff82eb2b3e197c1bb49118e3e5d9a482c72f025215b42e392c291ff0bec1f08267044225f4160478d8032059c96081572bea0bfc95d46818d020e62248c34b06860444bd443cf944e26dc51b83cf00aa013c27085cf126a11cc27186c10d5219f4ba188ff140a2604510871f120a244c3dc878d14621a3c3b9839b1222274c24889608f1b2814482891726da1c7c4d88a1b13c256a44d7839b14221e324d8cc6125c524460b1891091ff26dc51b83cf00aa013c27085cf08e6138c33b867d2e86273c4c088ff14621c243888a2b136226ba47fc6e30dba1e041cd94f90f1b66844e945e9830e3a121e7c5e9136e28dc49a89e5144e482c509804f00aa273c270859d0d5a0f3c36497430c760eec47f8a210e3a1e348f08511146227744f3c7af262523fe398984c879f482c509805313020f3c9588a20879f0f3c34886ad08c21d842eb88ff122e234412c896093c70ed4ad445e9936e0154027846909c61b044e784a108225d0c51b84e10b3a24d4513898114420f3c47f891726da01c403780730a224b4c4ee932f0bd205a24edc7af13af14442b6852693ab015402887270ada4a3a4e7c66d0ce6138a4dbc9b7146d27160c68faa936f273c49a89f9136e174c28c89d513ca271450d89dd02d21c5cc8f8915116a275c2af89db146227848f589ae93c31a84bbc49db8abe1c5cc8f8915116a245c28c86b900aa014c38489db0e7e188cba68a210bae0d4c4d798f113a6651c4b049d78a32015402889d693bb0154028856d0e4e15624e2c5b1004e179421489c52841276e38b95f1323d275628c89f900aa01444ea89d78e6a15624eac07100e601bc23692d3265e24d42d889c58abe15b40b494d1144d26de49a85b1136e16c40378021009e2714775942f13ca12240588de8939f174451b863113f226fe4df89c580aa01444e1d00d096a40524dfc04f00a23a1a4ddc07100de07724dbc055009e3bca4daca6914c610b453249b185e249d24d5c3370e0d267626e84d90d1100de00c8055087e4adc01b4997838204aa4c9c0df0fce1ff449c498fac9607724c4c13703ad261e09e967f2a3d25f6c05872f037e0d2a4bdc01924b64b5a4bbc4a712e703dc282496b85e225aa4b7c2772a4525ae39a960c92cb113414547f580721fd24aec0df183d200e06f880292a33ddc7bf87391eb125267228e610e72396a435c7df10d602e4008842e92871014223841a927f113c01f80ed026a1f02308c1a90c2124e60c781d68f6f00e406e87b6923b133406948e786a6047a45fc0e501da3962412c35f29dd1dc6c9485ce8df71444393936e8da301f432a45fb8e361abc216862b0c0a22fc25e4583868251e41a244838e8e0452240c13f0a7a15d21e5c35d05f2619caa343af8d5e232443b84ed28490e5622e86af09790c3604a927685df1a4cc2e42ed8746097417581f50e261a64484890712024db44108835243247e413e9a0714ae0c4c1be8453047604c456942e18e260e8c12e887d27160fb445842cb84ba0e7cc5342c9859242a41f6909685930fe48b9428b807a52da144c173021a0674b709617012a03cc9ac80d3241605ba08dc26b019a027a03cc4ed177501de31186250eaa1c945e84075908e) (ReplayFast.packedGroup 6 0x25ac19e8af49de70c0c1f68ef29e4b1cbc17883429de70b4c1f482d922d205dc0b98e43209e59540848eeb8fa21fa408e4c9588d63252005c12f2d6a2b4c3f5800b10be105a6f4cde90fa134c66988ba49dd3151c75dc13f0ae93ae63b487670f593ad60458150890b1214a8d4567889e10142b34eb3a126421c1f9909a9d5f0fcc7924e9b8096012474d4e7d9cfa3abc11e822f220d3abe73e90ff0466447a73ec231047e08ec8814e5ba21208bc8904e3b846608fc83a4e31a0f208c484a4e2d834e582249fc0491c123ffc8029001010a08fcb7c933b127d162634485893001389e08f8e25aaba250a710c13f18f137a611f985e9ba744748bf86cf2311373e31a88b09b9b476cbc5941700665ee23a0c70907560d4c3a0968e9b971184c074dc99b92064c0c48e729b933e940c38e7c9b8f1d5c1a3952103ca17fa4d5c53d13552c466e28b1103163a1a6e2cf81162239ca6e1d22103ba050c3ac4dc182621f1a682cdc11a0a39742428e509a0b121c24491b699bf1e9439187671a0a337c0a09313280a1dfc336866f0ce619d40bb879d1b7e29740ee809f334601f40378325041a1c1c19581f1191537068da8e590916472a6dfc79b035e1e726dececd096a453a6ddd695096e12cc7744cdf99be1e9439187590286341498994050cda19cc35299870f361e74b7893a7035e07742e6810101e6273a682c7a51a09337e3d2872310f61e94391875902864c4ca02877f0cda1a943cd81af19be07740bb83b700fa04041068dbb236a396487c8f752dd6460c8e5830909162b426ddc7a5280a4c4c3918759028619b43cd81af03ba01f43bf83b7041a036c3b387570cde565c0bb8cdf1c223c547f98dbb046e08ec86b4dbb8262402c636c44f003509e613c8e2718d936e621080349b67193c92c97cc9b5f10942fe4dab81be3b521b8c3a704ba1a741b883769b4f052c449921928a647a26d0c5df0e6657321b7c25d06dd366e1f693ac9b27013c00c4d91b0161eba6c6c1e70409361611f803b026255326c1c6790d06138a6c0c029024603426bfc4b526aa56242184d7d812a026c15e401382620c240094d7b8076593a6bbc5f32e1e5ab26b8c2a32ce935b62f992409ad30434bd44af5ab165822022d35929520be413483df0e5e1b1c1a1834b05720b04022813d01ea2bd4ba84d678ebe5172488c2eb073a1c4448848ef877a0e744774947aaa21b3c4a34b11830e2c42462c5d505d61d9439088c50e753596900857a9ac309d43144d5d953e30542d38c449ab33a9c83b828d2105355e09881351dfd35560f686209a6b34d457d4d5381ea0202615cc2b154e30dc2d18c4c9aa315ccac9812a9a9719b43104d498be657726a2c05100a60d02690c6c11a41350690099f29a7f014c12380809a7b06dc2724d3b83d2082a69bc2eb0fc70e8c3f14b398d621abc3558b389a6b16845794d338ce619b4027805509d134c65ca85a1171930ae6988c2b153534c62d4991c9a5b2d342768b36917713b457548b7894a22dc8fc460591761812695cbd300f301e45d94d29a092418c36790649a4f3bbc5268e589a471a649f44d218e4a191ccd24d1fa69a4d2a68cc02504e1345e2d28aea87670ac49d9868885e70bcc1d997e69a2b0c247ad4d13aa8e49049c04d1188ee11e401a4d0d8e6e1eba685c2f5040d342664983209a0f0d743ab4d0582e61dfa681c5c12ac933fe175839d06ed33f63919a0099f747aca1f94ac85c30bac170473b8c4a521a298c71b24f222d494d86050a621cea18dc70b114e22d42f5873d03e60d3418d4cf98d5a097416983c1073e576461e94fd11b2601a51ac6c304d20f4411394a9146a5f3c04a82c099ef0934129831e8f1b0f4c3c64cf588a2106a678d41f07ba1a1c64682212ee133a617589a299b3089c66c4ce787824a1490094ac99cb15b40b44ce38632081200bc7350e664bea004c00b0012001c00280172a31338601c80e725c930fe34888c9300e234259fc0e92de921ce2eb842d10e525f61d2897c8aa714642db855295eb5b3c586812a86f70974cbe884506f52ad616982c516612a662ee8706852b1c7c38e8a9924fa0a54a1b8c3e852b1c7438f8a9924fa0f4c6708ab505f21c5436e8af528522424480890d1056478c42a8ce329522cfc35d92c7058a1e2c0e882953269338e0ab8a9899c30eb457a4ab58e3e1c7454c927d078a499c59f4a998e2e1c7c38e8ab50e3e1c744eb8a9899bf06bc9884cdb81ba4d8c5264cd98d82536c21c80cf07ba0b041358267195a00d4091949e99af142c4d14cd58dde0de2595cb2b177e4b345e24cd18d66411261ec25d0d5a0b4cc7f97c6956b2ad493e8c3c99930ef46644a2988c228a42ca9604999f14442a94ccd8dc652c2664c3a12b61331e9558340997304a450fc735338523be1ff937911dd154ea4492b1048e089421e87330d82613465c855332da049c09f8c8d003213a2417c71303ea20bc5318a1f07e26384418465b8a1a1f8410842978cb609843af868f0d620b343ba89091202243441588c911a2486442a8299052e621cbf2983b147e0ffc1fd80e3096208cca2d4cc5815e55ca14ac0b307f60a541a6820f068e06f41a14cc38ec6669a551cf3d0c063dba13fc69304fd09ee01c803d05a609ea4b1c51f1545253e1808c8c928f47ec94e92968a6b00f401d894712c6)))) (q (q (ReplayFast.packedGroup 6 0x2174a3e83b702ee05cc3d687b11c82413439180e70212021c08e87eb0fa6028cb63827522ea212c86c485d85661b3c000800b1eaa00ec8c1823d0606423c9e1812f023e1fac3f387fd083e45ec42e83b703ae06146cb8fea90bb393418e441f809a3082005c0010606002c080841f1eb200740bb81731c8a41440738109010e04743f587d3014a11f4283441f90ba002e00082b3047a0c0c6cc841f212e3d64075812f023e1fac3e982d300163914a3980a308fa021428380f71da5002ea9c80fd02ea45e4283905108a611f4005495f825e047c3f3803b01d608f422c87c105a6257a20fc0011b320edc3d689710f6215cc4eb800f0ed21c8c2cb817b022a0acc6698d3905a6107c11e8303313625845828afb0d8e37ac8488b850b2a1c147688ae09bd7257c01d812f023e1fac972862d2a8a2bfa69ccf2307e23d4caca8f04970b003c3d687690f621c8c08a8b8499a7003c3b48723022a144c47e816133ca13fc282806f19252e166898fa08b2f1da400795390a561c147e5831e800b04cc22c811f1af61fac0028b84883f03ac0738e18882f1b3c1618e59233625bc6944001883e105c0988303023e1fac40587d30fca4d0415986cf0586334c2cb814305a60b3416c83ed07e634e46f583b702e6000469496551cb1000600783031d721ec43d687231c2a02a4a9180a320c2000424590391096417a70ace4b1caa38543cc96d51cae15e457d4deb8302463c72381a10146077404294c49a7305dc0b880f9231e41540ee81ab030a59bc76a459799a6107c20b81310606047c3f587d305661b3c161852712e21c1418e817702e639642cb8d2899a7107c20b81310606047c3f587d30fca4d04080801d02ee334c69c81430a0e14140ee847d095a061416982cd05b20fb405480bd1c9e06ac6f54d39883e040415986cb0d9e149cab1852d0eb61c142088507063e14149b492412d6e33861698afd0c4a2bb45874cd3883e217600e83b7020225c43d887ad02861c8c28281dd0b9261f4c4d459781ce0b4cb2a441f882e04c4181811f0fd6202c3e983f905661b3c007841f244e42f469c89710b2e060c70e83b701ce1ec43d6872305a6028c0548001091641b4856884b8a4663e22cbc6cf217a489c0988303023e1fbc42587e50fe221741db87ad07da42843cc8597217d25c629395630eb61c143d883b70639107e20b81310606047c3f2886507f20acc6cc83b719a605ec16c83030262047c3f589710fa63c7438285170a46338470f90c7216a122c20f4ce1860604c408f87eb0fa608f468982d31c02028c0548005010a11f4670850708a603dc7524f1d82620c0c08f87eb0fa63e9470f82d3014602a4042847d1d563ad607b850692e308f4ab1875b0f62387c86284590e723384169897099a736641db800f2a7203f429586fd0e0a1bdc28a85110a0e141418f9369095a3f2c92087ad20f654b485a96a12175165e0ba9033021215e42cb847d018e3a9c0ca8eb490bb0fcc84c441f85a602a220bc2d919a6003c15986cf1ffe0edc0bb81731e3e3dc47ba8df91e3a1ec43d680870e461d6c4eb95cf0e0a1454291831f1ed6114c24596c70fa2217420b841f080a17947b692412a593c7e6698fff02e605dc1598101201637f478f8039010e403438286f70a220c7c3ab943d1eee141c09c845908fa4da40529241267662dc79f500d8202149c0a185070a0a077423e84ad030a541473781a51e29402e66981011ffe0edc3d887ad0e461d6c2b981dd131a14127ffccd305661b3c00e83f31eb93f0ec1495a92a69007618e87050a4e050c29586f9020254e40ee85070a0a06040d081a302aa5dcc586801d0f5a27f4cb54cd387f20acc79786cf1e4e36641db87ad19a6003c7e187050a2e0c7c7e5817b1dfe344e3d889d70f5a1c8c3ad85731b2e06d4aca987d10ae54ccc6c8d129f9703f4283850526d202b4362970903ce322c03982069f870fe41598f2f0d9e3c9c6cc83b71f4b1eb47b7c00f2b9d3b4617b852b001e1264b938c929b330c743828c7e9b2f003c3d887ad0e461d6c2b989d70ed25b926a1c7d7025533b63de816e98ff060ca9c852a856733b47b78c7f212a0b4c16682d707e245c47f88f57025e0c0c08f87eb0fa61f949a080eb1b32365c6a1904f2a4614347218ed101e2023406381bd01a25d5415982b1220e5fb41a4804b22ee46042278ad29a873d5c0978303023e1f9440881751c8600246bd9517067608448834c7f9ede0edc67682c318fe0fb41fc90a71f66350c86587b10f5a1c8c3ad85730ada1f5caca4f6f99da3dbc84a83f722d13dbe67698249e7b1ec43d791010f01393602a818302fa1c14047852b080e3282676c30319da3d5ca3e817702e6390c827918501ce042408e87eb0fa65bd423e84892e4a4602676cced06060bc418f831d048205dc0b98f6f0262047c1f687eb05a61f4c726833b1e793936726952320b53dbe007805319de3c4c4b5833f197e2bd279ece0f2a463e5a779d7070a4d33b67798f1319de33b41788f3d29de3c943d78f7e9eb754bc08e4ef3858639f41818ef31eb604c41f9811f05a60b3416c87e50fd61fb43f388110fa620ec1ab87371ede1da47928fa5001e3cf27d2c03b1f963fec025821102ee1f04a8b8e0e9edf0bc418e83b702ee05cc3d48e612caa41927adcd971b3245c47f88f3d834e) (q (ReplayFast.packedGroup 6 0x41818315101248a242ec85d0d9e0fdc8cd40a9808e02a491480010606149cab1852d0a2e1444404902912531b3c7ba895f238d202609e812b06620614b5c82b30d9e2022159c0eb1da63dfa054c0a905650c561ae87b0856705f40a9c3b7056502a6023830302ea023c29395630a5a145428b851101525ae40a986cf062a48a4404cf75125246ea18ac1530d9e149c2889563008e00044048314925300ec11e80eb025e51120a9c85d008e149c28895630a5a5ae4000830302a620261968c5906ba3cf218acfab07ee3fda0dcc1b933b5054e7d9815300760d6409787eb05ae0fdc8cc89dd2329054e1fb8f608153014c6ca40a79e5a0fc47b3404780020b0c1818153076e0c640238141020205dc0b9800f01523904643850708fa029c18a874b12d650f2053cd251abe4dac6528d6f010e029a18ac047020202a4282850708d200040a992210282321c0078177062a0b0cb06953b0aea12a41b18675197e65bc69c40a982a6011c0b98177020200040a08319076e0c0c29395630a5a14444258c872d724884283850508fa124c3d68f1506ca1fac3e982d91c2202a4b7a903a89272c342e48a5d29ed0d9608f813320390d6608f8133203502a613a80a8810718dc6bd404786ca00040a983b7010639040238f2f06320b0c1818359219608f475590731c3e5e34070808501461f443f488092cbe04721b2c00102a60edc0418e41008e0d947da40478002054c1db8493010605147208319060603ac494804712ee00ec097811f0fd62e1407b8d93099a2d8c115841f201d33ce2858dca970b25dc181812f023e1fac01d8047125203ac0008153076e124c0418e41062a0c64161800f205208f4729805d25ca114c31e862d0c6e33cc27e8d090e9634642fe8e51170a43c268cd53b330e19c42fc4d09828a15d4a44896b26d62c3a679c50726d2391a5b1c303025e047c3f587d30a0e11f473090fd04ea51ca4bbc9290002054c1db80831c823c52023c92901d600040a983b70926020c0a28e41095a0c6418180fd02ea54e4643852b1e661bdc28a85112a5a15d41b180811b26011c4bb812f023e1f943f5934116c608f470a4b6381d62d8a494c00102a60edc0418e4106320c0c1b28359125204bc08f87e70ffa03ac0bd832d2d620fc48d889391dc10d660a283591b2524a6494817a970b09d457e492985860cb4b588f3b1cde37f44db97bb1ac10d96028814501fa54e4040852b06c61202041c4930002054c18c83031cae0d9406d84fd1252020c77f8fb31a12047c3f58e4d0a5a33cc2f2998681072e14181892909260d9427e80db02a6395cad5800106320ec4293852d02f6145428b84290bca020a5c2c00102a60c6424989291cae0d9407b8f13047a2e1427e80db076e0c0c293852d0a2a10a42f282b31bfa3ddc79d805d0072116413a94d896c72d8c16680bd1df524a61b2807b1cae124c00082c30a4e05ec28a85111ad2533c494989a8997012474043658002124c0a98e57109656ac1d883b70a0e11a4293800f2ac614b40bd86fd09320d9478a8fb50a0e11a437e83650a22145423e83030996133470544cb860604bc08f87eb01d600ec28390291bd648b426594c12a5a600491d81cc86cb1eb43d886c506c60d9434498012e4e0204bf48d189caf54e42964e4b81c2039c6f14cf39a12047c3f5880b1f6608f47008f9b04ea07f2249c00102a60c5418c83b72aa6124c0a28d930a0a03f47208e4b19e63ed4720800f1cae39542a28d0f2c19395e181812f023e1fac72080db2052394e01d823d00ba107c97290f51ca618dcb5e4e4b85860cb419882b7313533ce0a2800f12ee1ec42ba8cf312d525de3a88f14892713fc23e800102a60edc18195ab0a4e14b428b85112a72124c24c94170a0a05ec4bb807b01b6395c7258001076e56ac29385170a2205ec03d8e571dfe00041db95ab0a4e145c288852d282e05ec03d8e5706323c4c06d806f0a223b542e685cb02aa322c47f989a9caf0c0c196812b299e0d743d899131a3e395c8e891d512be4322726cd09007608f47264083825e3b4c08f82d305ae06143f5816f0fa6202c04181fd0146380a76acb851e023c447848e6312ca200449c4ed3825e610408f4e579e5e0fc47b44e0b81d604bc705811f05a61fac73087d328e53956a0b843f1c9f10342954e4b8076392c11e8e0b1a12047c3f58e4d883e3ea2705c23d007604bc08f82d30fd61f4c20f94731c15392e7d9812f023e0b4c3f587d328e6383a06ad87d01a9391e1698afc9c831d443d84e15a5ca107c22991b29bd708f402e841f25ca11648de4d99831e40926cacca1006a07941904d0982663eb25c2c1371e190acec3287b082a7000415981410202334c0c08b85190e141c91081a1034605540a98d950a223664039824b1a11366663c882c9b2b5254a1e4b85820205045c285269a730b4c166894499a704040a08cd30a0e54e49b4852b0e0a0c84a79824b004a5c1a669c5270a5a1c14190824b18435b2ca8648a18202488461095390a0e14140c09829114206840d187b10d8a66fa610c52d0a561d44288943c856700040c180fd0566051463f8b858a0e1c149b4832129e6092c012808090bb432c1fb91a290970d6400f42b3830605f4047950d0a59002e3e9952902dd000600082b30d9e0c0c007800b22fa460c6ca8f5512e2) (ReplayFast.packedGroup 6 0x626c11188f723b6089c2e78036857314b400080092f3217bc12986552a4e0314c4d870504463672062c2f10a4e14acc4d800100125504212952729f61b0c0a2831705860c846f583b1037629246d091db044e1a143b582bb0572030c062978b0a7e0afec618dd8837701548ed4009862e000415f84ab0dfa1c1437b87010a2a145c28885130a460c7c18e8cf70c1e15cc0048177037634e404081011a0a128c55a41bb858606ec6e18af500de03cc65886c7161e0aec6779514996330ac2e79026837732fc082c2d312c1002615f860f0ae612ac382800119ee0c7c28886f7062e668c31181051a72020400486470402636464580ab02f60554b4e8346820b0afc307857309561c1418e800119ee0c7c29185130a22145c38086f70dfa66dc16181bb1aa204140bd8cb1192b34fc1a3410582ea05bc04a802b00425b2c082838d192a17c427f86c92e4d06ee30784ab0e0a0c7c15f86f700020b0c0dd817b1bb632c603780ab01e232c26edc57319ee34fc0408051068d06ee18b82bf0c1e12ac382831d0ae6000467b831f0a460b0c0ba8155037601bc0618cb19916079c10081e505761b0ca9041bb858634fc040804f004a0adc1c681bb0be224ac2518cb11bb524ae49585068c1f12ac28882bf287a183a6e8cd2d1a71183e2558705063e000467b82bf0cae08042f886550a221c0437b86fd1b3a34e46458dd102f65acc055860f266602026e8c1552d3a5c9c30783469b3b1c0437b86fd0d8634b46458d95ad665c9c0bd44ab857e00046e88749062e4e9ca3e8d9d0a56050c0bb84ab1b8601f408082f10ce135de17a82f7192611acab9809e8ce30c7c6ca8d77094f19c434184a689570afc0008dd1062e4e9c6ce852b0286076c17884aa9c1b4e643879364895734fc18f8cf71b2a17cc98586790955382e16982cd159137ae67b92250ca909ce139852a956b2ad41668abe9bbb05540bd4ddb85a6257c45d8ae09b3b000415f8dd1062e36726e8c2f1000225dc18f4d9d8ae64e9c6ce82f11b2b1d2467b953d153219426bdc06f19412bc657284ed15e135860fe80c69a330b0c68c4d2d8d86613268cd3b707e70fdc1f9909692ef549c29542bf862e25dc15f852692ef00044bb8705063e549c2964d0991ee626a4bbc00104e614a24afd18307f2430a139d52704e50c5e00083170e9e02a4000831712ee00044af831692ef5504ad48e4092bf1d3c1ac4317b13651f4139831712be1da400080a90e86217428b85150e020edc31182c30d8e2c3c169896112ee33be2f8820112de00d25c2c04f012e079c6454b0f8d8e1da402981e5248200d42f8826b056a0f7c15e497795fa4ab4582496f84d6444415d495fb0de51f2308cd2d165d105e0708ea686b3149c29687052a4e0c82139c2f1063d07f617b8705015a324a023c65528be0202004cacb255a391a002c74d0f61000616183030002011c00281fd1a52002413986cf1eea396408480e7023a1fac3e984172caa0c64b754273860639847bf80e7021204743f587d32caa25bc13a90fd0632468a004c04703fa0d64367901906060d6436781fd008e3dd400282c31a52042408e87eb101600240bb919b01f20004028861104e6092c1968e211de6518c8d691bb0dee0cc41b6910f0c3e655a139d19b1eea09cc87c46119baa003c0a095ab0a4e558c29687050a2e14443089609066255ac8e681a52d72138468f435983fa40a41ac8303008e07f47bf8005058634a4084811d0fd6202c0048177000201444af824b2e0d257e8d18f7f21fa09ce139965d0662443a1acc1fd2052000400481770a4e1c14190824b01f2007a108c1df042107f61ac8009000205dc07c81fd001200040bb80f90a4e1c14190824b062a24a6c1495a92e9d2176007870686b30004002895f030109de720852683fb1d443d898292b5202c401594f30e0a3f0c29540058012011c007800503fa1b3c6ea800b203107f60078ddd001640a2002c00902e205cc0008047010607f400287511c821ebcc1495a90d9e0b4c57e86350c4a2b945878e0d2026122cc489987201100161ac81fd0d9e0024041817102e6011c16c823d060609dc80880051c1909de70682771fed0d660fe86cf0012020c0238f0a83fb0024000808302e205cc023885d03fa3904c148ffb2042383c244827715c107f6023800910ba07f4041817102e60c0c1ac87eb0fa603bc7fd8e0f04ee24a2041d6e10106275c3b387b090bb3744041901683fb33bc7898083801e002e4b596e08013011c00580092452000404186cf20320fc419691ac81070b0c694922901d60c0c7bf8ddb1da606140c58ddd2052261c8ea4009808e002c91480eb00020b0c1818b8510ba1b3c11e8f751cb204bc08f87eb1016060c18c90f92dd607f4004808290bb48a4181885d063225da5c2c047001605d442e497781d639847bf812f05a60b5c0048d7b2e7643f242ec85d245102a61db87b0801702a4005800112ee05f25b1c7692b2a1e4cac540a98152002c000818312ef0edc72049299c1e6444810480992d615d2159c24b064102a6007808f001600043a887b11d7260a4058896b2ad1002e05495ab008e0c0c293818302f6145c1d8880912ee48a449480eb1cc23dfc1598359030a1fac169800a92ef0004054818312bf0edc18a48098152060c1db85270a22145c2969563008e))) (q (ReplayFast.packedGroup 6 0x367468289491b2a374469e4d95860620163cc8d951009341600482f502f6060c1db81491c8202a400787ad0ed21d1408a8d1305be3414c054e0f809200ec7008fb31f5e3e84b8c81311bd137ae76783ef1db537760c690031c125c648004ddb9eaa0fbc7b24d9d80120bd40bd8183076e052472080a90ae6003c3d687690e8a0454689800106065a5c7818d950f32367406d8dd19f3e370e097811f0fce1ff473b89391fbd36762838c7929ee14126cac9771f3d35ee88f83ef227d35be7e783ef1fa525de4bb8b0f1d7a0fbc7604d1385e2344a6b0c16f12c7144c4b1858a9aa34fb40b74d3d9e923d1c6f98f211cd23d2c67bc4892df533be7008faf1dba3ec263fc1351e091f5e1f181cc8c9b422c7669161031e25da17ac00905ea00040a487d7119e33bc09f8fe285eb000400481490fae233c67b814905ea051400080090fae233c181817d0c9a25248458f4f1fc65ac419689b71da5193663f80fd0e0a193404042f5800200240a487d7119e0bd467bc17505711f5e467800f19ee0edc05481750f5a275c2b98cef0fae1d263a48f849a0b1e64ad147d78ed215cc02887d716c6573c04085150156551c9c081e5006933de00782f50ea2390475c982912d633c6ab48c9099df013c078808099632c447c24c219e323d247a38e690b6a3d2a4a8c76902562d8c397925a85eb05f404782f492935384a6e8ec48db318acc8b4659809e358217ac323063a1c1417a852b040e4da42128d7b19210526004986502910e366f08e832dee3a120a4c5270e0a00240008303029206ec1db82b30f62422c7a79163025e047c0b487eb162618d44058319048a0d9632c90d685670924127831e83770acc18e41498012000418181bb18420e340a4908b1e9e458c097811f02d21fac589863510160c6436c90d6829306ec0048c21071a0ec429385110dfa558c29695ab001e0b7cb4b82e701ea01bc06d80fb02f60524363970d0f361e74c0085cd05425ae44e7414982d21444ad58cef196214543828303030a05546458267044207c418c82011292254421483651da611f43f581491d5533be28885170a2a56ac09594cf2a8a05546788c8b1a3e4c7418c9314871b149c382852d030605f4190864d011e0e32610c1bb0012000418191d7025a45647a791631fc6116408f813d0fde2c4cb2341bb801202a40dd4977825e047c929897692cb047c4b287ea961f22b47e9497783ae257607280df1bc920167a097bf1e891d267818f9f12ba39da36dd0891e9a3b2c4ae90468ce337247c241bb8a4e1c14296818302fa0c8404781bb071a1936012806f29e618369b48c90871b14540408c8b015e080421441bb830614b403d8fc30f610026004835d05e206ea0efc2511fc506ee0dd81df02e605dc004860d0e9215cc3a6800f00020c0c67b99df1b1244847a7915d1c7a4124a9d8131010e452408f848b2a361fac8a787d32e9231e20efc1df05e233da0efc64d001218343a680010606194430086710a561c1418f838d2482077c36d82df2242422c7a79105026a047c118950a8db70024306864d0ce214ac382851712ce1942338c60d001215cc4eb800f0002148c178874d2b220c7c6c4977b2d2e19c2326c0090c1a1d243a689d70002191c32682df0bca0c0c6c491211e9e04c408f87eb10be1b6c29591490e0a250c9df914e8db73624291977e8cb359ec882464d8012193432385e50c1a1d242b9874d13ae000418186db0a561bf438285150a2e144c9df831f040223dc32c8c2b0b9e462c7be91c3237204c47134659900a00d432c8080900b014403782e71fc51b6e00485f3270119660558ddc8c1b00244eb800f0a4e14b4ab186fd0e0a33dc18f85f3071a4904012860d197e2bd41a3460d8a4e1c1418f852d0be60e340f3802b19ee194492085152d5a145c37e956300121d64ad581bb076e66dc4eb800f0f5a1afc31097ed282e48fca60817b093205bcc4485c91a790d661de8f4521022574760427387de40f20ddc323063a1c1417a852b0be60e32004c001060600240dd825305be09cc288860d028219647a7915d0aea14b41ac91592a4e55c40bb813321ae3b3471e811f0fd61fb43e994eb2e3244148ab8101190d196618a80a92b5255041ac460d80120b7c0dd80010606183418c865904a65c548458f4f21ae04bc08f87eb10161b66b3d910506623f8a32cc0a90c19183e36d86590db11836139851103764fe41ac427380120b7c0dd800f0002149caa094fb13c2573c6d087a91b1106ee004800f00020c0c0dd83b705be09cc37e87050a2a145c2888cf7063e549c29686570caa17942f88201287a1c043d491211e9e4524098811f0fd6217c4a1914f00aa18343074701a8be1afc307cd95006912ae347870925250c5e890908b07de4502004c009062e1c142888cf70cae195425593f9063d12ae28885f1040250f46ce4317850e003c181852b2a4e09ccbcc93f30bca278430095cf1b42089c3d48d6f100a357a15ccecd0447422c7a7895d209106ee18e83230e0a25da004c00f0a4e14b437e87050a2a1444a938cf70cae19540dd85ef04461b0c64596b32e4e046cbc5400180120d7400040c581fa308201bc407330e191c22040018012031428893f9018a144c28885170a2a1bdc38280010012094c18b852d2a4e195415c81412ae2374465f8b730202) (q (ReplayFast.packedGroup 6 0xc0c0a182b3030a076c63c87b3040e19340288080840f05cc00083031a523d3c0848f5b040d19361db8001060639043268f471e9239a424481fe8f67384c6f28df31c6a38cc084808b1eb65a92159c173076e0024000830303760acc20482f79c82365a159c3b7001200041818409060639043d68f6f0a462ef473b81ffae261f443f484ef1e0506ee71e8e411b2e381208ec01d018601cc03e807f03fe04740c081bb0e0a0bdc0ee850702aa324a08ec0c302e600740ff82b300fe01f4004800103ba141caa9818508fa12b408e83630dff3b34a828e3c823b12b403f807d03ba061418186ff2a0a3a3c7348ec70212021c08e87e50fe205442bc8ec9035239da37fc1850606384c6f28df31c6e0424045811d0fca1fc40a885791c7206a42e281af2b4615d2159c07d00e60b7c15986ff0e0a0bdc0b995530a0e046c64941ff83fe0bc40dd46ff8492093c191464d89de39dc1c6c38d1fb113be08f81311f9d0e363f287eb26821f4cb6b84ed2e2507fe00e80c302e607fc1c644099a523d3c084811d0fd61f4c1b2438d8a4e1c14159822b001200041b18d291e9e38f402e915922ae0424b51436381520d8c4b843659d9a455c13bd71922b907fe0618173003a0024000830303fe33b46948f4f22ae3b3471e915d02123bacb8c41ff818605cc1db801d000202a43d68e4113ae1d140ff88251e06003c1818f85021204743f587d31c0a09dc5de85232b9d0bd672a989084ef5c4c59f8ec483ff01fc03e80c303ba0614039801d00120c0c16f824904860acc143987d2fd21b1c1f198110e0a06a4b298e551aee09ac650840303fe3bf413b82f51cc63c2cb3795092e265c642768f791546305217ac20301ba39b213bcdf91bbe37c46fd8df51bee180c22b8d7e83ff07fc13b8109023a1f943f593410fa659bc6f08087071909de7cb8f871f063e3c098896483ff00ec0308057023e1f940ff810904063a0c04580dd0f66388c0f08e28840713cc2778be483ff37fc06e80e91d2500760618177001207fc669801c83ff030c07c817703fa07fcc14892901620c8401087051de507fe06181fd33be03e40b881770012000418181ff1a523d3c084811d0fca4d0410385270e0a0c740a0922122ae3b3463c81850405081e0a18c7903ba06148ab8ecd040755d48a741ff81f205dc3d887ad0e4607fc293875b0e0a050404096cb004a02c49b494f283ff03e40a18e412d320c8cb65802501624da410341fd818603e40b8817700120004181807303761c140fe852b2a6a3f0c2f282030646091412782771a523d3c084811d0fd6202c1b24149829203940768e348293385c07490828187002406182f503060edc0ff817b012a0a2c0a48ca500023f8c00782f11a0d0a2e039800f05be092415986ff0e0a0bdc6498ca10a5636bc20486a72b0507fe17a814903fe030c67b818302f6000418188250c9907fe17a80c30292000414581ff19ee3f8a32ccc8d243507fe0c183b702f601f40398009001e0004181850701521eb4720955313ae1d143b486c50cb20acc18f8707048207fcc088c8b100a0c323d4c95d1d3a037470b46598e0a3b42145c2f50306030c0a48009000225dc14545978b2e1ea432c428b80fe01f4039800f1fc60acc37c80430aea3c547da88bf051525de17a8183076e052400083030f5a390468289491e063e7c4bb87991b85341617a81830152030c12493808f5303a40718de28cb3387406e8ea68b2f039407680df1bcd0bd6061807d00e6341404686590b2e0bd4a86852b1916212c0ff831e85eb165c0618d050cb20acc063847d05ea05d4004800106061ea46948f4f021204743f4908b22c6455c09784572af91ea641282f48d0b44641f791368b2f030c68286590566031c04682f502ea0edc03e8073029200240078001022e07fc18f8363048a07c433a86850cfa1a1c133928d0f52165c7f147a985660edc0078001094254ec7f187a90f261e440e44117991614ac08b8db89a0f0edc03980a91c823ae43a2831f0e0e07fc6454d0581860bd40ba8cf71a0a000415c8825876e01fc00780a90f5a275cae78b630e0a4e0412088248b2f1eb472085969a0b000467b80c305ea05d43a44cf7818633b617882b299973c9c7328f291e5616d478b431996223bf217ac07d00e606ec0fe8c908187052400082f5030605ec18c80c3194a5ef47f14ca5812a013c1d8810d2dbe5ac40d885491ac1030e0278183076e05ec00080a90f5a275c2b996df010203d47cf8303000205ec4eb96df0ae6013c04080db01ea3c0c00787690e8a045404a81830762030c769818519da4f9a061c00f0ed205ec08a809503060ec40618d5092c7455420f914a86330bd40c18149001200046828d9512c632940078fe305ce036cab48f151f6a0a2e01d805d060604bc08f87eb203240a422b92e5051608fc7f983191abe25aa4b1cd951a0a0bd40bd814900120004181864d05be258c652c7291a0d258e0bd96b1027e0144774857509c215249eb8963194a430c8648e1f218e3aacc658edc994b5ac4007830319ee04bc08f87eb0fa625ac6eb8ca51baa5c646654cf79efa39bc6fe8f7b19ee3dd26cacd0505ea0524b4b8303000205ec32680011fc5344e25684fe8c9b5ac43268f4e9a0b0bd40c183b702f60524004800f00020c0c0548e410f5a1d143b481151a26) (ReplayFast.packedGroup 6 0xc5645080a90f4a15cc3a287510ada1d343b48001001e18340c1817b022a25dc29585fd0e0a14542898a2f062a3efa517c103125613cc33a81f12d2e0ee4039815f00690c56251817b03061da400082df0d4e0ee41c58157070a51bc2e6899d0b2e376c1848ed3062a37aa4bbc745001e1da4306817b03061e9400089dc90131e5c1a0460d8f4a15cc00080fb09e620240be808f119e01cc306852b0e0a257664581f104ce0b7a306c74d01f600043d288090c1a15cc00784f30ea254d4494c497093e0b7c36388be9013202440247b78f6e4d04a8348a1800202a4450818302f6003c3d285730e8a1d44494852b0e0a0d1c0298243184a3eaa494c76913b922fe3b48689053a0d02450c57301f613cc3a88745101614ac3828346901754e47d547ed8fda18941d58c628fdb0eac62d44f380a6090c04042b38bce29fa054c7a50ae61d143a8856d0e9a1cdc00080a902a6090c1598eff09e620240bd8bad068113ce0be8bad10163d441f58f528567054c12182490456000418f84f305661fb4404817b175a22842278457089222fc87796b921e52286450830907de3ef2450c0ed00763fc47038fc91fda62dc24483968fdb22847dc830b1fc90ace076803b01ea047c15987ea89e725c427987ed1f420c247cd47ed863e00ec08f87ed0fce20ec4ae80e9125125761ab8e1889e70c7cc08800110122574279497189d642cc22b84492d7242e24aecb0b127f0c1c184906a89e700ec08f87e709e624a67d998b71f3913ce00084f3173a2ddc9b48b9b318a189484e4809801e1da40ba82df018e0ee4363829f294e5fb451d40a9801e1e943a287510e9a1da400080a9101224a40c1817b104a3bfc63f895d12e224fc01e89771bbe006c73589ddaa760e241dc497780921f143e88f0f2e3237b24b8c9711eae08e47984971846e08fc79c495d88ae3c4a49fcf371cce37bc024803926a65c62494c001100a3bfc782880b87ea3c1a404c0e301da3992054c4eb0f4a1d443a68001063e02a4404818302f6165c26388251016115c7e288bf86123fc2405c80b10963fc411c8fb8909708dc11f8fc4901700ec40583091fda39e4703971900924d4a412c249040a0b7c1dc96a704ce1b1c1c282c0901700ec7018e751f82122402483970f81202618f87a52ef62014404880b119e08ac4128457024a437418390e2904b228401d88250f8a1ffc0eb884b0f323f941f58fe691430c1c1848fba90975fecbf94825809228bc1d58e7a90173e6c7d083051f4520260718e9f01da0c1c75040a98ea20c7c27587a50ae615b43a680010152060c0bd8597098e0e6c08f87eb0fa600ec27589ad17463b4c347880925ca5bbc27884571c1a2ddc9b48b9a901318146ee8e7907de08fc76f4605870a0ee2263c4eb0b2e383c73940a9863e047c3f5803b000203ec402880901520ace16189af135a2e8c5c680810d1e08ac12192e513ba604422b8b9d0d561c8430240a9863e000405484c708ae631484e40a9845602a415948098002038c07698c51d41201616f88cf07721b1c121826907b20b023d9c0f3027663d2338cf8503263f4a326d6d729be384a277cc23200d131e1c68499809239ca249c0491d0510263628b0d30010e3601d8cea86db02540db816e86cb411c898836d227d0d8e36c8168863f04c40978fa0862b063449f8fe6856738ec718428b8ce21e646584207889e106a0fec63f0c7218bc63a419f87ea3d0a0a9c04f1aa5032e01d8457316e3f1a061c22b1cfa02a60298080803337247c5818d1ce1002e845913307ea4482004c52b2e5a0202000c0190012030c00580f30152032c293852d0e0a1bf400780010a0e141424c84c7170a0c7cb5d884b1fc5032e4b885070a0a22841b18152803302a4061800b01e6013c0048001028600640ee85070a0a06ac0d2982901960a2c7f1811d8f5a1ec43918b0c8153030c0058009000204740cf956301521d540798169162648840d28fe28153067cab180c3001603cc0048971244229740d698650151067e061800b01e6013c0a1819f010102a60548f3c833f07f40618143023a002c079800103ba067c0d581a503023f8cad180a8823b030c00580f319da0b9a041c083239e11348dd408388ae11248e2401d856600e427787eb0fa639dc0ff847d330e007488c813112c50076b8c8fdc80170074061811d33be002c65180010106081c080800900020c0c283850508fa054c7668f4f2e2652bc32642078202002400085070a0a38f40a9d8292ac625c43d68141244231e424940838202050c283850503ba11f425681851c0a541473b400b81860474cef801d0002054c0c0800b0a4e1c14288831d2dc2381478183030002149c28896e10c9a1fac3e983650002149c28896e11cee0c0c000864d0fd61f4c29385150a5a5c4c23e842913c20c52005c0c3003a054c0c0811d33be003c00082070106362400542b381ba03a476242078002030c08e99df1fc6030c0a1800f1d72081c0a9947c840f1d444044153818605cc1db811d33be007400480010606081cad585270a22054c0c281d903b631e43d982b303521384c3299131a3e02a48b042b380023c0c00083031cee0e3432641538186007408e99df040e149c28886fd2ac605cc004800f00020c0c57a82b302a61022326c11f02663f6a159c0011c09081e0b980090002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e64210849f092e02b424d80af084e02a400087b12ee60ed413888bf162705144b84b0d9b923e0245fc00f0f2a22fc03f91d70cae202a50ccb0d1e4d22fe2ba853f2e62202c27988be936b532c56b497186ce321c397834b00e632b249fd58305bd1d260558421015a003c2918749127b1cb4630892393fa32b23a4c0ab084e148c054857500fe051432b84210e91032e06589488f1f05a454b871b02d2286454e4749825a01c403f80ad0f62475cbb983b50e9254cc8ec878f0d8e160a405c3151f3d1d26921800f0ed21e5c3c997ed0e0e07bc13882ad006a0ac44058e9b020e2c344b894dd0f8d15767c2818b1fbd0a2e49e89232ede24820e6c4e1039a067c1fc82d307e226d48b6419f929224fa061d6cf0e5a54cc3a440ab801e148c054819f2ad23184055806f00fa0a2c06180012c96157432b8425001e148c6568c60961f0fe4bfc455d8f620004a0e872d2a724a04cc3855d0f32105e16183f907e22c2c8b7419f8a4602a40008417033d277674186cf1d111d2692c855c8517031c29180a90516105c03e80fb0cae1d240ba95a9000925de73b818f1fbd105e00787692a6a17bc20b971c8517031c29180a90002067c07d9569051625dc05495690e5a01f400087b12c963cf43c095a90a7e1544a07858292ef1cb43cc855d330e56a43d8428b81520004061819f01f6036c06395390f0605d4145893f0f3203ecb258d6e927f30847c28809821259ca0cfc19f0f6118361f0816e8bcf1da43c983810e0d105e3c786bf0d8a1e54ab78db30ab9030e054800101865c0c05480c30f62003c291841700fa01bc05595690cae31842128cac882f549c007876901623244a9a802d005600a43bc87012d665f0c40440c3aa720c54061419faafe3244a9a819f0ef24a04b3c8ce2871b50749404315862a3eaa0cfc00f0ed202c464892572a6a02443bc92810d125a9c40440cb81de105a061c0a91f3e03ecc0f87b12ef64a04a9a40a980021d343a880a90186179c065819f05c618341c683f91fd224fc2298ff0927f11f47038fed145e0aca1c6cfa108fa067c7d3893f1c023ebc6ab82b3ae820e34159460d80021d343a880a90bce032c17180c3033e25dc30642e3847a08d411d82e321b925de3a8874d12ee277422983f91fe12a8e102803303ca54b24eec3f91fd125de4bb850709fe03dc25689dd07f239e402480a3145f04bc63f49dd87f2381a4bbc3f91fe21b3c7f5495d8d9e45da306c5e70e9a3e9c306893f88a63eca306c74d0ea2030c065819f0152490c7008fa11f661b3c7d5850709fe03dc25684991ce6355c05142b3807e1f143e8848b2d8e0044a0340a3810a00e43e287b70fa20b1c051419f81d6039c70040cb8bce030c05487a50ea21d34000819f08fa060c0bd82b31f9e032c7cf81351e0600ec7028fe11faa0e5c22997410f820e363e8957a8567128c06d87a90a0a134c2688605337d067e05487511f9e02a4061860d0bce1e943a287510e9a0004065817b1f3e04d400d8fd90a0e03dc1598f9f033e04d47f08fd51cee3f442298049060e0e32159c3b907120e141a2401b8566006c702482587020ee2306c0db0a0e0522065c2e30195006e00d8fd48bcf030c3d287450ed200044ae45e39a76082c2f18706890b35d489487072a6e4da469d42e38456589473e42b3889e115c8a340cb846e08fc86a40c381521e942b987450ea21d3455180cb104a030c2428f048187030c7e78feb01fa14143628507015a1da4295800f2e1218341fb8fe4818700041fc831f0ed214ac0078fd901fa141c282847d26d202b424e86c51f965c244bb82b302fa030c51783f5127e433489280490bcd0ace1dc82b3192e0e0c1718b0f126925de36280fd0ed2037c159817d127f0fbc1fa91231d7e06dc1d9969e856705d41dc8c9705c6013c756828b1d963b0c18482b2904b1d447d080cb154602a43d2874d0ed214ac00788251e423c9c07e85070a0a02b436297090c1a3aba412cf9f0ed214ac00788251f963eaa412c76900023eac07e85070a0a02b436297090c1a24fc412460d8e0a00040ba83b9294e34e464b40cb954602a43d287450ea215b43a68b0b0c1a032c242c3f91e05032e09a80010a562774382851502ea25dcb5383b92a5a529cc4d80cb208e456c8a68485228d032e07680cb0fce5ad47c24b0d9e421b3c7964aa381521e943a287510e9a1da4a9c800f2a762a8c7f58b0b9f9e1b3c7f84aa3aa7200045518b0b1f562c341dc838107de0fe489b4b0b8c1a27740f4800102ea082c9b480c707f21b6c3678748954754e40008aa31f562c2c1fc90d296172c2c0ba8b0d87ea0fe48944b0b96160fe47a34b0b86120fbc1fc913722a2410c3cc96d522a615e45ca4aa392ee05d430689dd93ba28bec1283f52261277636783f51fa125de000897713ba3f143678fb693bb27741fc8fe093bb08dc09a80ed0d9e115c7818f85061226b4569497792ee419c367907092ef00047cf86cf1e5a0c24412c2d315a918367cf83158d9e3eca054c7a50ae600040548825062a18343a285730f4a20943a8876912ee3fac0bd852b001e04543828515145e060a4bbc76912bb003c0c189dd02f518362b9875101f61832450c0fb09e614ac0be8705011e233c039895c904b5dec1248153030620940bd460d89e60b7c1ef83408bcf00f42f384532b19) (ReplayFast.packedGroup 6 0x400480b81fd062a3d1a249caad001e5b0c344858306820abc6ed901703fb07f431e84931fd61f9c56246079016003c0a381150c0e61dcab981b9057a0d8cc4d8d7a8c0f003c38382e92d860d8c03c86890682095c107837d108a23040b48607167d2c2e3b487bd081124ae2e385b902dd06de0db892b000202a458581452c961cbc6438a3b069524ae0538183015206dc0538b0b07aa602c000814525e6592c720877912562c3a585c1450ed2148c007832f018615d24aec3f912ba31b47214499893204d458542b389160aca562d7371f7d052607581489247052407780e71c39131e77f84c71f5506de56280a9014e248c0c18779036e2d92551c3f115452d9629596c5125506de05481b71246148c06195690a0a1b148ec4aad807600f401c8dee9247248c0db80a915592cfe57f82d31af52c4e3678faa955b1834a99864f155918368eb860c955300b4c01460d85be1b1c3d1872d0ae906de49180a701522b14589860d0cae193cb98807d00fe09442ef85750a2265b421d8505167e1da4053879316261e5c0c1852b0ef210a4586980108fa06140db987d155228bcc4d8b64970b0fe47f54b659552165c69e81d71c0a0e5c3fe4b3f814e05ea589c3b503052c3ec4d84a3177a2ddc5d998d502d125c6c0883352449212e7cb818b20491f5e36789708c1b2b143c987971246029c05487690306003c0bd8779022a5c9c3eb860d0a56144cb62816f036e61f449585971016626c00dca2f1fb2006c4258fce8c1b05ec00787692e4e0454291860d161b571c2c547d7801e1da45d682df053a1f5c34498010a2650bcb61852a955b2ab4586831587e20c52586cd6f1f3d2ab65568fd2957b00041dc4923924654cc0548abd0a46030c562956f25012b1605487b0957b54cc2fe85ff2ade19b4a244aada00a1b3c80049238152248c78d85fe92471e4c3cb85dd014e02a43b484252a7605ec3d886a12e4e248c0388cac92471e5c2ee80a702f61da405487b10d425c9c3c9953b084a148c491857495533eac6778e7295470b4c1668abb158a2b2455e871919f522fe45f8aad0c562aa231ec6370c7a18b463a449389261f02516c5f70bfa2a8c4e7449f9526127c54d49f3acb617246b5401980322c3245fc63533ed13c6017816e893f16545524499826a3faa0cfc72f0b0502ae2788a92814f02a4053819f01561e643c880a713e614aa055c0a7015202ac0cfc1452b7502ae05480ab033e05d4bb987b0833f067c02780ab015a029c05487690f621a944fa852b001e03543828c8b0d8a11a495c8688833f067cc4c80ab015a02bc05380a900021ec4352852b001e126424f85110a2a1da400c89710f2e14141a4857529ee01fc03884431b1a322c90381eb2e56604224fc52b0a220004a1789c50391126628889c50a2a27d43b480010aea126403f92432ade195c35f92072d4e3634a608620893314444e2870513ea02b405787690f0615d40388c8b0932141436292b90691126624c84a10196332c91f90ab093d07260b48a9b14fa1e3c494419fb132029c0548783039214ac28889c5117e13ac0cf878f85a6299a0e4c0a701521e0c0e4449f863e127a0e4c4eb0392113c24c8ccb0a560c7c28889c501961e3a4e2d1d70ae902ae06380aa81ab03c404680d52a0125c67c8818b202925764ae911692931afcc4f493d831e39c2494c3532c211e3e24f82d70e9340ac74e90850b6a421a24fc7c702123e02055c0a7015202ac0ba852b2d8a3242055c0a90f62029c3b480ab039a1afc24f41cd8caa193c126988c815754dc05580a70e921e3c00c95330ed21e0c29587050dee14449df81cc8f1f02a43d880a70ed21e5c24fc00f093d1d2605487b1014e4ffcc4c953701561da40008dc50f1e1b143a48faa8f1f54dc5b287b1093f21fc24f4749953a640c0b48a1514cd127eab4971d0ef205f2055c0ab055911062798340883f3a0c4e29000882f1b1427284e108e2110a156c8cf05be5ffc12186c701220b02055c0a9015507be06f82ad07ea3b3a0e4d0b11d4a42bc85685b5206102ae3c9879701f6141c46791d72ffe65e41288243005a6044220969b0ae9029e0e487990156108405680af0152000458980ab015a003c3b481c90f2a5fb429187910e0e07bc05484270f321d24210849f092e126c2af841f009e24fc01a8107014e0614a8084db2e62503c1b184171af5029e208878f0b92171ca0b9731281e0d8c4949673014e3d32494c0eb01da45523c7d5012d9e1e3a20fc0ab015a003c3b481c90f2a5fb429187910e0e07bc05487b12ee60ed4138817507361e643a498990032000421387690822003c291870705d21084056849b083e14fca078929056e0ac40298035020e05a454f8a7d153a299cb398a2c9253109c208800f083e15bc05784f31251107e2af878e856303ac4a441c98156108405680af0a4602a400081c9028a25c400787690f265b72156c0ed1b5507263a480ab084202b424d80af084e148c05487830abe1ec4bb98175076a24f403f80710ade475c32b82ad2a66072497d96592a0200640e49501082e067a156ca2f0822003c3b487970f265fb438381ef04e200d4c3e82b1055a041cb5c8e7d0f1e2c44658831901d600ec08c87eb1f1e107c7cb493d801e24f42ba48bf961e32c23a4c769001e148c3a487910e0e02ac3ca97ed03de)) (q (ReplayFast.packedGroup 6 0x160c6a181dd2622512a2c1c01b05ee150ca1e4485b33218d45d341258d9e049217bc24100360bdc3a68cdf1b2d0bde00d81430482077403e87691dd255a4b628549090a602c17b95330ca9121619b800f2a7614aa17bc1dd020203cc270989116721ec407c807d262201440e88769000244ac3d18f3d0cfa19ec33b956102e60ed404f8c610a5632f4a0e8411084a06e417b8aed1c8e13c48aa9999174d090600d814303b606a40d382410e9a15d469f8ee910590bde705915109e2410c8a98579172d0a2e88e903d1d7a16d488d4241803606a40d39533033a01443b4828b0ada1d1466f99bf197e5a4cc3e878d2aa619dc33d866d0abe163c16f8abd0302090405684c72a76108465642418302000406b82ef04820d0c38280013136121489b83e722310bbe18584cb299645948c783ed22510ab616688ee8517006c094943c8373640c695806d8c22626c477401b80da006c145875103710a2e3b4852303df003ca8f41e9827e04a42ba41cd806a322c20740d7b20634ac30882cd073a6062036c01b027e01b42a180d7023b1d342ba40d7803601b406b87a505ee01443c696b102390726a6584ca823b000405340d7803601b42a18eba80db006c08e806c814f0ee40be406d814e54cc054806c816f57ec05b868481531d34466406daa66029c000806d2d4e02a43a299bf0cda17dc69d8342816f0fe41f8916e81531ec40e6828a80db54cc05381f3003604fc02887690f06157c0008523001e179c6cb89510f4a151c2a496cf22563184b53941d0c1a3cf4ac585e305d207a403e822b2aa60e6c1da980b084e109401a80d7015201b436d80b70392626c0f740b7a9ba0bbc22b86cf18420ab43a4406d828e023c177806d016e160cc4d9152816f01b42cb8aa3016e34f2177d9030c2234ac130837d108a2084177976f15e1179e00d85e7084e1094303800f0be902de097803b2ce6075c00687fb0ffe20049a08963016e3bb47678d851dc902de05b828d051e4432036c0a9143243046ac908f216e3a9c2ff80cb20ee00ec098844d0c0601b22fac0510ed205543978cad2a75179e05380010a461da439785e289035f5c8af430b8bea0c2c7ae830921c10d668c090f706123dca0dcc4810a55029e053801b027e157c000811d2a66179c30685750a925b3c3d18f3d0d8e0e6c1da87010c461b443278505240e1e4c0bd80d50372640cc4d880a8373626c311800109e206e469583590c211e4e1cd8001028e1e4cc81880b154657e2405c68521051e4ec4d81b989e264c40dc4701827e15d42a487a30d8e1834a9992810e011b6ec4d86da8e030d8cc4d8d7b211118f60948aa88c0f05ec06381ca8bff42fc75384bb216d17d61858307060a3cd2092c12521c5179e05387b08b0706440c78eda89e33d1c88c830921a5124e34795f7063d07be89b90830312410a08ec00f027e1da43c989ab16c5029e00d813f0e9a15b43a287a5023a124ccdf867712a25a4ccdf866d0cf6131c09f8051014e07ba263c4a9094202bc28241ef8f1a15b4a999693088a07bc26344cb97162eac5cc84bd1725131e0008aee89332cec5a18b61097a2d1a0f7d69309fe03540e58175114207ba053d9bf0cf619b427584a100a21e340008aef2d2601e4cdf86c70c220004c8180d5039605d40534493823a15b400d813f11722d8a156c12f15a504763d287450ada1d3400d813f00a21da40008523001e0bdc3838b63023a57d41568aee863f1c44a58431597a22f245e084bd17990ab6a99925930fa0004a9c80d5039605d40478cad08420ab418a81ef83de57ea18ac1753206184403c80a7859a029a185d0d91eaa0c2c8b241ef83de0c5486c8f5522f646048b2812f06162592054c04d0096012475b40a7ae6a0e741de8d1521bd006e00080a90036029c0a2824b06cd029e000801b014e1e6418f4409805613c2053c01b0002029c18fd6a706810a2e106852b00fe56e20e6c1cd27fd06de35097b8814f006c0538793000228ecb538346814f006c05480010a46029c06181b70aea01fc10641b78036029c39785f52a66003c3b487a32a761b1c0f48cc6814f003c00d876900021e4ca9d8d3b003602a4a938001014e060c0db817b001e1da43c981150a46179ca9d83e1301607a43cb8427084a17d4b939801006a6794027806f13a60a2c28184c72ff20fe44bb41b7801e1da4bad824901ea5a9c10282df283a099c363953b0f260b0200dc0a9036e006c0a280a72b7605143ca87910ed2148c007818302f61c1c2ba83890b8e16e47208779300105260a48922862b0fbc1fa918e8037006c053818285eb013426542e3863e3bfa0dcd90300f2184417586b104c21b4ccd6837c80370e6c0db87950f221e6405380a90f621de41da81b90bfe0b8c5b2801a85c7195cb98807f2795006e05380a9036e1e643c887b10ef20ed400d87bd0ed2003c204817a8037029c18a81b701521e643c8879507361ec43bc83b5037217fc05381b71016052405487690002003c51d924500360b8c17a8b85093205241b1895c862b06dc05487b10ef2029c3cc87910f2a0e6c1da81b90ed2475c0078a3b248a15d20dcc7690a46003c0bd8707022a5c9c49595690aea01fc09691d71616505c28281b90cae55bc2128d550e0106e63b4800f022a5c9c4959417155a4a04c48880b0292181c24998770372) (q (ReplayFast.packedGroup 6 0x2a745338a7d1b9e2a1a2cbd70d0386626c15c458f9efe1b3c7ba4323800200141914583830e3b8228fc2e312bd13c68e5915d0d9e474a265c4ff059a2ef45f28be717e610b48a744bd9f4e3e340c38e7e893309bc69481871ddd121669481871d99102e7da840b1f3111c6d06916288df472cb40861086b30014ab38358882f0934a0e440b830e3a2a1eccf851f3e061c73b435986b20f6406396ed02f50f6600283d9000a342415c43d98002337c191439781ea010a1c8c3871fc50e361b08cad192a1d5a1c3cfb507f23fca1bdcf930bd23eba1acc3e1000a0004391879d0cda4c4c191d4b3077109be914908a84db063473d409d94b602742724117870e09bc1368116863b11a496943159b323a22185c1b32d390c1e237809e860b481c96996a708150bde1cb970a85df0bbc18e41a3801e068a177cd0b06450b8e54984ed15290ab615082e48483212c3eb855c83cf04fc0f3422984a2054a0ffc5130a3e50bccc041fd982613b45f841ed953e2a7454b8a95177205a20f3c76902561cbcac5410f9916043a0e4c6350c562ff20ddca2f05c5068ea9d84a2833f52ac2ba411dafda27d2036c1e704150076be1861303da1c1a00dc6ad18510016000801b000a1d444c781e9287a0f8428885c7018614aa002c01d0ada00140d1801b028601b2087da250069026eb6696cb02dd01b6007851103ba1ec407c95a92ee663a40c0852b08524eac554401d8002006c0a1811d003a6044b5398910d7e177c0d182f703ba03e4080806f19be1d14002810f0ed2060472a87bd00da128c2fe86a7300207241ec814303ba040407c84a32622026c120822915a20eb45be409bb136050c0ee80f902024c445de819e80db007400d8143023a624417b8e5508721ef43a285df0ed200140d181dd01f2060408a800130225a9c35f80f3020201bc9888cdf021e54ec17481ed191a00d4272809b02be1e6415e8143262201b423e93690376532c5658ad729960e745ee886715b906eec4d819f8286077407c80f3262206ec0fe81ff1d7d01b6c62989b03fa01b200ec01b0286068c17b81dd01f203cc080806f00fa337c3a2811d000a043c3b48001003a128c0cf86c50f7a105c51687990d4e0722120d89b177908a61d583a915cd07262958181001e28ecc008c970721067e0a181dd01f201f429581811476145c28985cd01820d1cc05816f005608a200ec1a30036050c17b87690e8a003c0ee8001021e001407c8181022a1da43a28523001e1c1c97d814303ba03cc080806f19be57d417d801d0d8a049664684e2803b0bec0a181dd00fa507429180f901e604040379311023a07442af819f07761e641ef8335195639f4092847d26d2050c0ee80f901e6040498881c905de06ec00e83068393626c12087ed03f90496092830b039209520cfc341033e309c15e9573024a0c2c4da8ff6824b640c03c839d024a07f6866911306123d0a002c1a3021e006c0a1800103ba003c03e810101e6001436281fd0a2215b42e1996d0f6213949cf86d108e23184295838d085107f600d81a3021e00040a181dd2ad21d1466f83b901830f54a5d406d96ee2e545c68b6b14fa2e8c2d18595243d001600d814303460774080807d2622043c0e8800103fa1d3400285750caa195cb6283b50d7e56fc2958d49084a01b4037800f0ed232f406082ad1fb20bbe16982cd15750ab627882d3059a3fac1a98ac880db1d3403e86572d8a14ac212865500f2640c35f806f001e1da465e806d01830f7c060428b82960dea0fec2ad0036050c0d181dd01e6040406d807d001e4c440bb810f00021cbc14585110ada1ec41da8c610a5650742089281155a0c1492c969b0f320bbc18a8f6522de46ac09881fc862b0c54242918107da455218aca83077e2dc2177c35905de13c2182d89112e214fca9942ef8d963382145c07d02e60a2a156c0010036050c0d181dd00fa0ab4288800f0ada3184a0e872d01e60404988810f05de1afcc4889710a7e1e8a177c7b125021444295872d00fa000492c969b0f321e540cf82bd198a05a41b1990306a63fc2156c01b0286068c0ee807d02e6043c000828baad2337c72a83b9312252a41ea819e84ab0954265868f26be2c9458f8b1b097a2c7212ac25526be0ab4347831484ab12643888b37168a2cf4cd58b2e8347006c0a1828b0b8e04740d1945f3022087c65f41a38036050c14585c7023a17042e487950f221e640d1810f05de337c182858303b614143b4855f000258b41a083451a8a4af417d96a70e0a32fc12a858f0616132ca658ff68b1f00042c7936901ad163e000858f3206060429580ad04e25fb22c7d89b04821fb47e845838036043c14587990286076c220430580020c141dc430783fe39a2182cd450f190bbe00d828b0b8e50f2145c98d1292006c18281db0a0a160c3a2987d19be15b408787830002163c177817101aa073c1ed828b31363f62145d89b18420a2c2cb94cb060e2e8a2cbd12d225e40fc2da8ebe85df0bbc0d0818085df1e8c33e97cb03b614143d195610cee61f43b4855f0002496c1a083451a8a07b4b5387051956000406b82ee8b1f006c1828cdf000205cca4783b88b070c143a2987d05bd0c1617b8511021e14ac1f080c285ef50f400d4241a1aa44c4182911e821f006c0a1876900a2090417b87990f22150cb44810f0686) (ReplayFast.packedGroup 6 0x6b445082bd3135068e0c2807d01b6195c2788d290bc6163c04380a502121f443e687e90fe2543c0a881a3026215e40d48dd292a3202c9e4892b255e00044a886ff034a13f237fd3c9255e00044a884ad08fa0614c4d86fe92a349fc1dc49498b8e4b7a26fd405262614acb61866d330e137a3a2cef522ba397423782870e8924ae45c817a924707142a181ca917305640b988b8919f1444cc3852a9173202c45c940527921444295842902ae18f41c848b982ae2af2450d1571b7a1bfa425c1b3062f0b2418b48258b8a1382405c56d0fe700143d747ed8eda51b21acd121211604d41ac8e3d1d9a414c84547d7a0923d3c8a7951b22911ea68ab904921163d3c08480ed2ce5032e1378d290196163c60f96288f47461c8ae83ed235d1e862c78d290bc6068ca87848909eb03a427a46f5a39a55548b04117822e0e62342c5cf0ba611ccb7843938b1e34a408486848707014c15b8392823b003c3b6838307020474a9d97eb0c411b6e69a8b06855f0abc91c468d825e336a2a8c3dd0aa107b6007817b2fda031a0e4c1c903d919de943929112ad184e16682d31581182e2bc8be917962becc988cf91899140e3ed87f30fba1fa4084811902a204c42bc917c898f3f7c80a86cf20490476305811c871b09241c644bd9a225bc2051c44d014512665e5859517ad1216ace86d687e71a343498afc871b0bbc1064315862a3ed218cc0f727f90c567cc818b204d07b66038c0081af09248d48c2481ab09bc6948499090a1b3c263404381aa3aec02140d5808604fc00280d70ed21c8ca3393db2b2a19dcac540438086271406a409f831e3a2a021c00501ae027c39193dd01aa52ac02140d58dea0fcc00280d7013e03543d0956903da184ca1584452a02140c265847d071a126c18a8fb5047a03ac18c43f3800a035c06a86da83db1bd406a861307e6001406b942b071a157c9b481ec87e70354ab485010c2600143654319863205d47fc8fb486330c645888dc5097a04bc5008f8e81ab035400280d7266a54c404f40d581ae001499a809f0e4603543d087a3081617a40ba875307e51e8e00280d7266a027c39180d52856111430993350e922a523d0c613013e1e4e07c96d08cfb0bd478a867d02123e623a4cdbb2db65a52353c1750015067e07280a4813f001406b809f033e55a43a487a10d4e4f240bd8183000218123a4c6c532b51d161698628862b0c547d941e79d9a45840cc9140833f079c04f819e87670ecc946470190963eca0f3c1e70deb001406b955e83cf13fc0f346dba85655bc2f441e78c26001406b86db0e5e1e6c33b81e68db7001406b942b013e55bc00285e88d970b8c80c46a7813e50f2342c5e30b1e020c33e80e781ce03a48ab467d9b823fca2aec68f2dc652c2265c9771f3d0d661ac87a8898f062c0c38ef6861704bc09a8f5885634e14a69425580fa656a04fc00501ae50ac3919467266a4f6c04f876904aa19ec33684c732b6109c19295210ead095633b953b0561027e000825501ae00149ed866d013e519c98986050305095606b800527b6027ca33830b02e619b498998c51ff906e62ae8f9e813f00042b980d7000a519c342852b0a2e565428a8a3b27b619b498996d5266a13fc33d867d285611149ee8723037205ecb6896ed01fe01bc04f80351b8e1d4c27884cb0bcd06e606b800528ce4f6c33693132daa0eec9ee93352856157c1ed817b030207441cd81b904a91a16000872301ae00149ed86770ed254ec336931328ce20940c0461381ae0014ab54611b1360d8c8b1460d9b1a1a220efc1df205117de2fb88be8c0f387c86384892185179e5a88b450b2a2cba06bc00511ee001406b96b105be13f6c4d8fe287e74edc1f98fe289432ddc5f888b117650e4e69c8fe2871b1954126971686cb11b4a2b41a382623fca0bfc4a122c5035e00280d7279205fc00081a3015e5b44a5980a68347068ca1e817a8347000406b92eb02fe173400293c90ed21c8cc93817b03025b4427e882503450d660758e4a82ff0f8400080d702fe00149e4943d0aea05f40bd813f038a179c4f9411d8dea04720efc6cf203105fe2e480d7000a00041ac817f0a0a1c8cb86857302fa39540c08dbf035206bc05680430cda19ec35f8393098e4b4c21083650ca2626c0ef43658eae321c1c689d31a7228841b284a1a20a180c8a7417f815e076c0bf43598e46172430385052792003c1ac87690f3a19b433d9561094265940bb953b0842654c6564607815e076c0bd42b18cda65fa065c2b101950fa67c88e8303264002191d96102d1035e191817d287a0c8c0be832301ae0fa22ffc9e51462165450943e9ada203e40c040d78ae61c8c191800533a65c3406b81af07b605fc1f4804381f649c4039804287d3000427f800507d2430c8cd83f722ad0fa603c861132060b341ce913281af1c8c00299d306460e4cb86817d0ae600040ed80d7008601cc17240d789fe035c8cd91ad07d2455a2fec2a7263d002e68c800a8beb03ec02145e9a0323f8c36790288bcf52d41dc45e39c7a39843678e58833f001447b819e8b2f0d8c814458f8b1e3d3a1acc3db07710c8e1ac8323287a55b4467817a86470d640028323280a50f4ab4859713ea54d40bd45b5b036273a2cbc00506460d64989866d287a1e742cb83bb0aea04fca02800102f60ed4063840b02d2)))) (q (q (ReplayFast.packedGroup 6 0x32a06ac0a70ada00742a1813f01463ba42a4853d1016002406a8001034605cc086823d023a202c004826f0cae193c03e91db136a4f7c237858f093d09bebef83b8847b1d9ca0293132c4e352c32741a38ada00742a180a301aa029c774853d101600242c6817b2dda5b44270807d0da2195ca15940523b65f7c1f2846f31361bfc24f40d5814e15b400e8543014614f44058009073613c437a80cb02e609bc0b481a301aa4f3426f8c83093e1ab438b93a903221a3c384976a834700043bd811d82c60ee206ac4f10a861bd40b480010a92630c3cd942b0f3e19b46ae832d262618ac26391ce8197202c051801d0a861bd4278856d1dd214f4004858d1a5215e406596ed09c21d2460740cb9a5215e44bb8a9a814f15b400e813f01463ba440580092792032c0bb80d5034654040008175015e029cadf82b91a7e193cc4d811d056d068e18e89b481ab150cb0f880b001205d405780ad01aa596406940cba792152425184a72a760be44b583b8814715b400e8ee9027e150c2a4853d001211d427f850701ee068c05186d112e24ac2051c56d003a3ba42a1847509fe141c07b80db10164f34256953705ea032c00495b500a20004b258391021a028c4db838507ca102432c40a380ba127c1ac90c71cba474c77a91c1061608f405144758ada202c00e85431dd204fc17a80092b6a000423a8175092a54c424e95bf014e271453294890c2117a64d589b68b1f0ee41c289b688eb15b400e80091dd2202c2a182f50722152429e800114310e46ada817a85eb4f2427f897b0a0d00762b6880b00120e44517858f02ee5bb4b6881730a22000403e806f2c9617a417a86d10cae14aca9385ef20321b3421e86c1256265b46c184e3003a491423a810f06020ee2366c169119e3fca303c49f2045163e51783910ada202c00485e9145a0004450858f02ea181c063840a8c0f408c24f87a92416147a2c7c0011142202cc5e855f101622843119019098e181c366908a898f157c0b48741119e482c9e6858f07f2131a467c35332051d06722912109121b36366816917f21d045bb45e9945e0e442b6880b280a17a432b864f048e1cc4989866d119e1882517c3910ada202c0048a2f02ee050cb688173000201f4b2595bf0cae0bd617a84f0945f0e442b6880b001228b49e4856f000228bc0ba80af015a56fc4da80d308161e3c15c4a2f8a22128c21383b902f6193c39887ec945b0e442f4c80b0bd128663f683b893e7146490743918ada202c00495b513e6141c03e800124d20e424f9c56d13e62714500c511282527ce2b6880b0a22504c4f994890b2d27de45f902893e700042b6880b0a0a592c1c849b58cae26d432749c58c9e195caa989b5848e4ac24bdd31301ee46fa4bbc26f1a5217a40c585430de925c6ac596269273037c49c496581d231b24b1c0ed13ed257e3568c5289231c14248495d84ce3302156c0e93221090e12182ac92a3051c58849498ec651ea495c69119f117b61d485ec92470f1497848b983626772157c097055d22b628a9a2481831cbc06048a18ea65c0a116c22d2e951fd66a2897a8faf1ac4c0a47a38cc6290a3d0c0e50fe91dde38887768e8b30742768bfa8dff4504824819722c1182e6a38d250316376227ecfd3115a39da27bd24d1c11077e1e681de8707063c74242bf8ba20afa164c9cf0a7e139206ac4f10dea34a406a96f28187030c89e41e9878613da0efcd4106f1030ec02908080130024061856d03be05140f480010c1507a62b68973099a17140f495fe8187003c2b685110f5e14ac2e38c61064a07a406141df801205142b682c90fe605cc00081e92da60e0c0ef921509f9077e2ce81df1fc50e0e164856d0fe605dc37f9724859315b400482c9070600042b681450c1707a4b6985e8870715b41c1953102ea17140f481c6870700042b682c9070605ec1c3c15707710e0e28893c9280a4c4c27f852b0cda19cc2e2998709d10b26c3c87ae8197482cb0f84fe801300240bb80ca83bf1bd42a181de819722e4405860b030a032c3d482c9037a0e1a065c8b91016182c0c2892301961ea400083828197182c2b685111016002445c93c9280a14aca9a807d0cae032a305c00902ee0024a9b880b117254c423e95390e8a1334067860a8e8b0024a9b880b117254e4a9885c508fa12540e385473326182ec4d908b06161f5a2c7cce519064f3c5fc439385a62b820d6c129038d068e33c868309d10026495880b0ade22e4c7e81a32e4a076c00481ad072606ac0d298b12032409c7f186cf0f460b346728c830bce4f3c06793a4872704a41c944c7891238f21c9c8b90ade202c49581a303b600240d680011142073a1c1c3b907ae626a17ac7a1203106b6b9281850b8a150c0d781ad0e8a3f8c1c190190102626cbdb87a0801324ac45c880b03465c942b6851131fa501498983b50a5619b4cc38949001204a4b4d87310c9e13c4694860b098d002640588b91256068c0ed94050ade1444004822b0a56661cb928543035e06b417a83411a7e0e4a0d1c92b101615b42b78511117211f4a0989512ae6068c2c7804f0356069404090191fc61b3c814864f048e561cc4d458f901624ac28889511172163c2518421094e55cc007830712ba585465e495d901624ac9e48001034e228627e85e387ae0ee22c7d5612ae611f40c2853f035e) (q (ReplayFast.packedGroup 6 0x208a1acd1ff0f720dc2191c5130d0a1632185d51f33950bd6a23877285db1c3cb0542e380022c02164c7bb0b090afec7694a4855763045e542a185422112154c3dd06810a9e48b82a1a6da65dc8fc429f8e2e0f04175997b23d50a7624c8bb284ab061420584d10ba1090e5e983c118d505160a292f2847b403c81486031f99080e7d79003031a3a120f8ce8b051a3f320f6c3532ba2572413a8843106a60b20e7c21d06810736986953e838b013c02a84e08387089401a41ad87be568a0d5c3c1078a29ba0a9c3bd3321050e44a8c4681af1a5457e40d58d3234da067c90905da214a00dc6b90d3e0974ae49483261a1b949e34009803619bc00480cf01aa035c3f9931281af2e2416f40d58036033c337856d13cd033e00d85dd0bbe15b43d88363327d020ecce93128037006c00483b705be15b497a8083054e62e406a801b019e15b43f993c90a22035c26f40cf8036002416f856d0fe65014bac8083317265a49e483b725ea035c06740d58a860d02067c0090ada5d642b68ce506c6473c467918c8107006c2b687f3262619cc33680d70592006c2b687f300125014bac93c90a220b7c29599872bca020c2a185968107002400d856d0fe64f24a0285110a5610a401697ff2eb20b7ccc395e5076e4bd414391d7076a035c5868083019e4c440b999df030a04a40d5822b040619f2067c17b0c7a165a053ca33139a256c2f689a88147013c1cb401b8012029c0a1801b019e03542a0853f0ade0004051804f01ea137426c815309e6092416f829f019a0ee43b681ad02b60e240f8953b039906b63b6829f009e23d417f830103da0732051c01b01aa16dc29f8543019e5b3c3d68009014e050c06b84ef035a028c30341ad80020b7cba186870c760ee417f894f0731035600d80cf2d9e1eb400480a70286035c2b78001035a013c07a815309e609240e180952e7e0a7c1dc815b071207c406a84370069070e00481432d9e1eb40d6800105520b7c00441ad8ada002427089b70a8e10f49a481ac819f002405381430036033c2a185410a7e170c3d682df054e090c2b680012692181420581ad864640a2067c009014e050c00d80d70ada00043d882df0d920a9c15084e109ca4ac42a385450ce61a0c9a483b9013e0e04814953b0bed029e00d8009019e006c2e280d7104a151c0d680a702e6073a0d6c009000206b200dc56d0f62035c004801b0a82070c0e2804f0bfa4bfc9f082ab0f3a00ac01484bd0ba1071600480d70036070c0a185410a8615b400087b10a2207140ba82df07720a1c1c28163113a13bc14e40a382ea14fc2a085430ada15bc06b823d2b7e028c30d8596838b050c00087b108161b2c0a1920f0ba220140bd41c38a8615b42b7800900024bcc0e280f5038611020e2c001070e14fc2a085430ada15bc004800125e61ec40e286cd2031071600087b1038a03fc0bb84f32b7e028c814861f06c507160d681c4803700042b687b10012006c15f825527ae0b7a15fd3e1263e0aa61dc82f911e90956004801b028615b42b7800125e61ec406b82550552339430289b705c6045c8c142a9801215b42b7800125e6035cb6a8ce531864734467918a84ab002400d81430ada15bc00092f30f6214449ec82bf19ca630c8c58117136e0aa416f411786a629f200dc56d3226000406b801b070e15b400480010f620b0c1cd855f022e074412a81a520321d14c818169119e1c5c20091ea84ab00240008129039e06b62f182de835747347778f7520c6349c0458502822f00240d6817b011a5ffa00dc001070e6414000856f0a2215b406b80090736006c07f817709e6656c25195bf08425d6412a804f034a06ac17a86f9022e0ee217ac61d115509562b680090ade56fcbac87b104aa1524398859684ab035cab9830709461084253851113fa32f200dc56d0f6215bc1618ce5035a03d4114815309e64da400d873132d218746b582548037006c36c91d320ca12ac8ea857918950aae155931e85530a9c04f85491355050e0a19310853b1744c6190c91df2397c3468f7c84870aa41508620847b19ec336934e81af0024aa5930508d2035c352823d2d9e4f242b687ae847b1d9c16f829d05521a2206bc2f52b6a0024aa582432d9e1eb411e93050206035c00e84ef0ada15bc27992b106b1035e004954b260a0bd4ada82432d9e1eb411e846902060c2c02784cd09a60e0c1c8934926d215bc000851b2d3613cc06b86f30df25c0433a82df077207c4066839902b600d21c8c7270ae201021c1c7312562588c2f0430bad9e1eb4234800909de0c2c2b68359a6924da44fb430b887a1b0427442f58012552c121823d0b8a0bd4067c0cf05bd0bd6c6d81ce8487090c00287ac85733ebc1c1901e84870024aa593050206090c958823d0ada4d249b4859684df1a3cb718b2c847b0024982954b08d2150c2a3823d0ece1a9416f893f243508f6004954b0a8e150c2a4853d260a11a416f921b00020ee417c87ed11e9068e0ca8ea2823b19c473b40d5991a608a065c9511b8a24f47ca40a7a6ba1382004c009101615b4cba993e813f027c7da40a3aac256fc32b864f048e188204fc09f204d00762688972801315b400e85431dd2028c05380d50012031c2704009803a00242a180d51016028c0538177019615240ba80011142540415c851f0c1617a2065c0d502ea) (ReplayFast.packedGroup 6 0x2ffc5719795312a2cc2587cbb30d1a0edca4a868d076e65ca3d0c6ad0d260e7c12e847b05a6510c50783fb0dae0ffc11b8457026a1e82346cb7714e22fd45f3871f250e244c8ff95c915c1140e14f855f05d60e74386868d0cc1092628196a70492635a538c3c1078a0f1c5d983b525a262545384b0d8e121c5cc674b0b9856173c16f912e95ef47fc3dc8ccd02a50f6e1ed8af5b2922bc61da9578813350d404c80d895df1c9c576c51110b92b9e28585a31b4d2b7698b81c128552b5e56b8e2f07f2386a56bce2b1c7e0fc470c4ad38d3a1dca44dc6af11352b26c278bd0958f2a04b208a6a958b283c0f99a1e802f1154224844f22b2453c8a4801712392b061d6942905a64b223cfc79f1a9e2d7431a8b5e8f3f2d643cf8b56957710fc8cb4aa98e5228bcad14aa3966a2dfc601979515d12a6622c933e80370e8c00d4a83825e5b62537c59f10e5026604c86888f9719f46e646b78bae1adc3e54a65828e528a18cc2570d11027e18c809e915703dc9ef400f801e22aa52dc00f31011836007860c8dff003c37f4597801e165a2c6c00f0b1916de00785b689bb003c26e4a43801e5732519c00f2c3528be00796e48767003c1d94589801e16224b7c00f12dd28b60078af49447003c6b84a19801e5c724f6c00f13d9261e007898692d7003c4b54483801e120a4cec00f133927f60078a648feb003c3fa49f7801e3182434c00f10d127ce0079274938b003c65e49b5801e60da4d8c00f300126ae00799329353003cb93497b801e60ba15ac00f056925de007943a92e7003cb594971801e560a08ac00f02290cbe007832e8a9b003c2a6495b801e562a4a8c00f2c4d253e007948a927f003cafa493d801e564a48ec00f2a750d26007834891fb003c47e4903801e496a344c00f0d1123d600793aa91e303b4be948c5805a00cc23b8c888e0306347f3459385e20d1a185c7110e1e2de2120c701019653340dc82411625068e007830a832f068c2c981970322066474645938346164c81a81931d51068e46288f1034640ba478c18b031e3a42462c5932149210600796e68b1f0eec2c7479b873a1e6a237c5a108dd10e635d843880eb0e8403a45ed8bda240a248c3a110810a7e1ce829e88f70e7c61e431d8dee1242049c09308f50c1618e83048fc71a643f147138e26231214bc3a1052d221e390888691cf04bc473436f8d3a0dba009c2370025238e6c882de8ca70e9c32948cb80de140245dc06f0a0d22ae39a95cd0a964922450d43d2b5517e6c3b85f90851227655383c1150d214e17898671e49180e3018e5a8b1f163c0c681891d31210e2e889f30ba5208e7d081891f0d138e1b284e2900b3fd44028fa2901759e4934480583123e223fcc00900851cfe38b95e10e7d15667a291150612433a292c7510289125e2ac99870a4911ee24b847a8fe72cdc5a285a516a51fb609c81311ebd1ede1a98b328f5334ac1e083888f3f18ac31a8b548c1b577412686a30c190a0e0fa86990505182e2e5860a8f371c5c1a982eb078257b4aab474580e601c41b38d448e870f1438191e524a114e6284842d0e42221429c47418ec21aec12c88ca88df142c237427384e640b2392c2c515ed10e61e2925124c24dda0e1c73330da5adc21c81c28e0f1ad4261c42d10ee23042618c6706d519c62cf87630d6a19c2381c3c525dd1bfe64595f48df303a4be946f58d260b1c12c82808d9709741308ac68c97576c36b80a108b6666a10fc7250c96087a33ec7331a5a3362338c42d0bae142c9bd87f90cfa22640598257118219c41604075b2c60f0403a91f724ca1b2a379c84502a51b9611395468db31c34aef46cd875e2262365ccd5306117f635185fc8d1b14242934297877a0a5a341c6c12fc51a063dd890b293919f6231926f336919e628a944e8bfb109cbdc416787a60be40b385fd0e524d1a31dc47908ee18ea339c3d302ce57d43228c9e8c7718ec01a43af8d220eba1bfc2eb06fd19c6107836a8cdf4e643b9869d15f919663b585131b41195e3888d668c9f1c443878b9a85bb09a416e463d8e3e2f0a30fc3c12a3a1e2a30dc59f182d18464d8919087eb0fd4759460b9a3e4682303c5fd0e061a02024c0490f6d087e10f96b689cb19e434184e486c705a41b1935a8887110c97d8e4e87eb0fd48b383f9225d18160c395048c0708c411d910481c308ec0708dc08bfb57d42f7c2f90bdd17de64585268bdf325c1cc45ed993616422f4d9a90a4d178e12582048bc301ec28245718ae23eaa2efc64506c109ce2ef83f104e5177e82083f920951776643952c860f09ac18344a7ad4e129a2dbc7292b990fde48e802d2e090fd61fb83f52239165e010802504e20d222c9c5970312164a2cbd059031a3a5a2c7d0371d56064c854458d8e8e04f4b7243eb98de44cc1f591408ae33e440c490008a8b46841fb91608a83322ca2780348a3f3bc461b8aa70b5a307228dcae111762c02281d6a71b1a5dc2279c6f70a4913c6cc596f089bf1a94c3b44dd8e861c1a269c2fb0e522a62263c62b17a112ae1138340894f363415d40d78d3a035a24cc71711e21cf223ac8e3144511be35692170b0911063b28ce8887b05642c8443785e20d74a3a8729327910061e08a8a872f0ea41cf8b6887231a3c356882287131d1463543878e2250421c1c71112bd0e0635983718d3a))) (q (ReplayFast.packedGroup 6 0x39c0d393572b66036c07c832d22ae38f4890813122ba0cec19b97190c061f4400b87c481cf1ecc76691411e9e02cc073819d03524584aac818f22660f9c8908331056e4af4c5d418fa092022c084818503b605dc71e915d01ba3b742bc915702a21fdc3ef87d30c9a5c4c256973281cf02cc8a08f4f02760774ad980db01f2455c71e818f209204240c9915d09123b74073950522c215dc6de854f0ee1063e04280b3228204ec086817322ba44ccb8c83e70f9a44849a08331220a0a4cb5480bb03ce139c6de417f85264414198831681cf039c04384892a060292019cfe31e9e04340e8817f259e063c7668033040a38f4b2d950102ea4fbc9f1990e840b00ac8ae9159031e3b3409b80e505ee11f42448eb522ad063e296915922c204dc01580df127259cc3fd800d268202e425684bb229e5144a0b417fa2b204dc0158f4f02fe3b3406f9673031e3f8c0069157036a258c8b0418f82ae063c7a78175226605540158ed3060648c43be98d0831f456409b802b1c7a03940eb87fb0ffa4d0499d818f02fe3b34b6b9713095a11f427f418fa2b204dc015915d01ca075c3fe933b22ae5c64766817f83623f8a090c0ed01be455c6c98ecc80573f8c20a802b22c2063c0c581911d9a41248a08033821a0cb40e8800b070a56ac1b6402b882a4564015852f0a9e453c7a7803b0242112c02689c3006615a2090c0ed01ca037c8ab8e3d2c763b32019c1850056152c19e8d890066180c0908950806706146c48986805700ac8ab801d082a4564015915701a2061419e812b027a3d3c02e8ecd01be06348a0833b0c0600ca068c451089645248a78407099100ce890803b138600b697287eb11ce4caa015c185067a04ac09e841522b2270c0e88455005600b401980d100ba3b340c3818d2092450419d860304090346076813d1e9e00ec03d89c303a2034406984db02fe0cec18b417fa29e01348ed828722b2115403f91050c061f0c40b821714a205fc86b89bd0caa17cc2f894772f7100ae0c2833d025601ec028802b228206240c690491d9a0254ba993fd33ce00d2015c41522b211540768185067a04ac09e91211e9e00ec03d807f00a2270c0e8833b220a180c02587c325ca205c3f5802b1d9a061c82482058d4e03b47a7803b0f8a1f4413b8e3c80573d3c4e1821100560254824968b3086435c18182048423034401a828704210cf608690490312450419e8d8912b510560c28ae5161e10548a091212d625a242a190490052041c19d81871e9e44143018ecd00962c4458980d911ee174a589c4d109b6455c8a784491b812c4606d80ed01a613448ab441595ca4504587813f030a45840c7818b1d9a4124086949b2b0a14f420a95012cb6482c1e899da882b453c2979161031e3b340c59049012a06140e88e3d00160e140b7858b22ba4ecc20a9156961f2b94196914095cb06240c890492d6245824e1c12f1e9d09461298c7884470744128814704451f5e4e18e86858f096416387d686f70dec101838f01352b4e0b184bc958b15b4cf14abf8d8a5fbc74a99e48dab236c36a4a99a74228ba51fc3a129622424480890d1056486442a8a3e94e31a74569978104f927de28889f685630ef415881528f3b0eec1de879d0d8e29ca3d0c92b0f4114ee29d80429087210cbb24a1d8e4e26d250bd21902960efc66a8da68de70e841308cc90dbe1b8c50b86f29437000456a49ef8e1e52c2474c69305a616ee41088c915890d6e1ad89d702d1105e0fa90e086b7171c1ad84170ece25ac5838ba506a60e74288873510ba0ba439b989716a616ec62e87318f5e50122ddd5b71436613c632435b882e171c2dd85c513de061438b873106b62e043c6c3c10a050d6e39885110ece167439a885d05d2521448991ff06b60f04d0c8ad486b71674a42891323fe0d6c6198afa86b7118c297859d07820d6a398c73727750d6ea428915116a245c43b86b90e2e0d4c3cd835b0f19105e4f785c514e22a6438b841718362e0417583a52ecd105e54c8a7113de17142dd85c70b3a1444c6284170d721c5ca428917122a244c45a87b9157e1cc45828c6304ba175c50e942317f11cc6a4289130f72245445a871723da2b4ca118ae0882f14443988369318a1ae438b87370eca1eac1dc94851b6a36dc48b891311921ee455f885d05d223a420b936909fe466ccb19908882f188c20b92070d722b94a34960a95cb2fe4634869130392afe3b2866f18962c1462d846304ba1754cfc4a9994e2171c6388ba5074a1cdc1b487ab02520ee47fe4a718e6e171c53849ef8e6e171c384870d13de2e8c538c12912d61eac68749ef8e161c3436f85c50b8e16743b3851113de2e045d28b9b0d72296456a85fd16ee657ca4249ef8ece25aa3dbd5a915f91e3639f8a990e790d6e06f80ed098107265f3871f0f0629c458783b513de4a1c48b891b10aa0724578835b16ee27945f4878d312a168457082df0b9e634c58841c98f061edc1da989503911ede1da87af2439072646480010f022afc5bb866d05a615541d481c907f61ccca3087b6838761b402a81c2957f2b9457e97a5157d2c461d4912e86b72c3cc4a8b2f286e1ca417c8be70e3e0ed43b3835b06ba28bc1a3820f08722b82578caf1334127be5878a7117ce0ed438f878313de32cc5f785a10f12245c4108b1116f6525cc6e4b1193c6) (q (ReplayFast.packedGroup 6 0x5dbcae881f3153a29cc1dd895d25021a8436386230d12116caf586ab0d5e2a7c54a822709ae476a0a7c0ab02d2039c543878307821c5cc6e83b70a0629f20a6c3df0dc90486216888681e30d3495640ab954a039c5438aa1000229f4aa48901243202acae48a66815702ac5508aa50d1e039c543800114fa0e94aa4890910ee232448091e3243203c4090969114e6241c41a89350776227439788f730161ec4002814d069a0fb43ad86230da660f430786ab152a13ac54f96cf060a299c43e8a9c829b295c0f9931d13ae17dc2e680cd01a302b418340ab95422a9434780e7150e000453e83a52a92242443b88c91202478c90c80f102422a6cb488a7301a22a4c24f80ab113a61fc0a740ab952655244868855120248644838835121221c40738a87074a0bac068868f126624bccae865306f219941328263029a02ac0c783fb07fe09bc1a7835133f5063e16c82d7031e0c4418983510f824cec40387b52a46104c0fc418face637041fe40ab81561234249414f94e62a9455095491212232443b887127a2053cb09980a829f118435784ed33a21304314848e8243039c543851325d61644b6a8a9308e6167454a9a05072a6074553842b0c4616e4c488a97085a2a7a078caa1000229f40738a87154a0e9417580d10d1e051c487825d14cd039e5338aa1029e24fc284893501e2057c37f82f90eda2bbc0908a7d0752058c54d8147031e2a940738711240a28a418e8909152608840f2882114e6481c4988a9c831f0be43b68aef152e24d449f8c9701e2058c54d8147076a5dccbb68a93154e05fe230846e829f048453e81691542285454e89e3024229f40b48aa1142a2a74bef8a9701e2058c54d8147154a1ec40738a55325224049c98aa68243000455040f181e22a941da91f30f0103c60788a670ede24d414382c515420b7c07380170bde24fc3d840f1a95229ca073caa501a2000453e83bb0756039c1ea8aa681cf633c38f88f5152d0346388800114f902e62a6855a811b06144dd407f9596005a01fc5e51c4a046201ec06f0a0e0f3a019c1af137500ae22a81390f85005e03f803f002e00ac01e9049006645640e881831fc65a740048aa0807f00f4824803322b2005c01f9501011a482cb4e8fe2811b00f48248017007e3d3c0ba965b011e00ac046915701da59cc083935902dd023601e9049002e362401f915d02ea03c4baa802b07d61dfc1d9849d093d00fe766808d095a00fc8b084b72a62455a046cf4f1d9a037c4e1802b0fb101f63fd934101720034b39403f807a412401991592d623f8a01ec0171386039c07680e501be455c71e8ecd2a0254e426691491e9e031c8a7847d2a3500ce01e803307d500f60f0803303a2002a019cf4f007a05a47f1803f1c7a039401c8033002e270c01589332ce60bdc769810920924574244915701a24cfcb6c852f06aa35a4890403f806601f40158175007d01f600b80df1d9a0234588403f80fa412201ec55f002e36247f1956313ae2a62019d161138600ac01f852f0a66453c09081d70ffa1f9c7a7855f006600f2090c01701da037c8ab83f71d9900fe2af802b002e00fc54b40e7805601f64048f4e807f4584015801722ba00cc92796f32091005e00b8fe2807b5ad482440179e9e039c845803d01da03948ab8e3d2a7214b4073908b002e04fc090403d807a039c845812f170500f6073908b007a3b340d89049325e1ff201ec03d2092079c7a7803f0ff64d0401e90491fc6039c845818507d605d471e807d149900fe073908b025e00f48248fe3036a24e48b0403d807a022c073908b030a3d3c09781091fc600fc3f289930fe245840a781c1311501f6073817f228100fe073807d211500f6073908b0a1a1f743f4807c802f3f8c00b82172091005e7f18017007e151c7748e55043e110a00bc03d069a45647f18017031e1ff200bc017211606141028988831f1f9caad8f4e80fb5ad47a7403f80fe00fc71e80e5007209dc01e8135209208448a7822b00fa06140c78ecd062e455c28084ad29be1f74aa6822322c5063e7f1803d03a20d340c7403f83a200f41a68fe3037a00f409a82772092453c0c280df062e455ca9c803f22910c5ec7593432ae900fe01e81350456061401f42779fc6085e01e834d002e212a108d14f007a0d347f180170422212c8244211802e422c01e813508fa0d341158205002e422c0c287cf03ae38f43fd88012682220401f91492a72455caba96c91d9a06fc8b0403f809a00fc22396d8840b005c84580df037b3b340c7c1bd062d01fe073908a807b061489080e72116063c10b915701da094c102824b21ae00f403e807f190e4414025822b0421085e0c795312242092c129818f2a7211c48a4820522c601f403f8c87220a12b4283847d042e453c20284192d41085e8908253031e092c03e818501ce422c10290d7007a01fc6439105009608ac2668ecd01be08464e196d8840b458c22b845322ae54e48a441e783663f8a0c7d121031e07861968fe2831f039c8458e3d01ca092c86b803d00fa01fc643910503c2012c1299163045606148a0818f1d9a3f8c0f391590422270c102421188ae114c22691572292453c26684070a8e10fa102c0e5220a012cb6c41e7826e1164b6c418f81ca441404296a90fba2054ac740e79fc6005e7a7803b027636243d9805d1d9a) (ReplayFast.packedGroup 6 0x1814760425584aa0c4c1ce89de86db014c02780732d2e0ada189c3ab04a9009e3948026847b013c028894113220c4c4ba4105946e517c3b4801d00de01cc08282650d8a141c9e48a4f047a294a132c01d00de1412082c01d00de1414a2f8a210ed2015402780730d8a15f4509810526a2289c11ec2650ca208f2082c0512045007600e8a2700de01cc1738105002d0c9e0378053009e01cc1738017056e0c9c1dd83ab0705059e0ab8166847b0154029805104790d5639783d5008d0c1e4ca83c112f102c61e089d2804f014c0288306803b00743b780270f59011e17c9346804f011c038806f00aa013c028807328be1e6401385c10afa16e40ee8a2713f202ac5028a21003210b40b189d3077e0b9c4b082d32269009e02387950f32007401380b100e201bc0ee876f009e01444ea83550bfe080c055435580aa013c27185cc8163009c023801d0f32171c6a287911426517c5108a050bae01bc02887210a16289c34795a30bbe253c4d7865713a5009e02387910f321da46a2807100e60d9c3228a42803b0db45188737008e01bc0298021004e013c039801d070a3434a2f8799067a0d5417380b108520adc69c8bbd12aa268450a89ea870b1cdc3d79829008e1cdc3cc8744803b3434a2f8a4b0e6e0cf41aa896d1372007451e436d9462289c1b68a37076627e41c284ed13ca1a9494589d3042225821d9c055009e273c3c0804f00aa273c51b83b7076a0f3c4e98961104a24ac108868c870b01bc039896105ce01441698fd886db1e940b443178d825192154d5d911b21552023c04f00aa13844fc80470552517c02a804f142628845238a05085a340c05585ad1dce02d4c0589808553011c02a8051137e167c502872d2d35011e3d682a9009e015427089f9008e1e9451b404780e201bc03987af28be011c18b43558d420094039833d2f810c5e0378055009e01cc5138a2102d218ac173896105a61202154c2a9062d0cf60128027076e27840f68a3b29e50c9e4a682d313710aa602a80512bfe0aa402a804f0f06014419385ab0fad0c9e02889a7076e278421b98dc8553015435c8783079e014419382a90e2a1c7cb4d8a04864f1e0c1e7943713a50aa6029804f00a20f041ce82eb1422339c94295ed028e244c42681c723fe074461983fd128a0d341544317809e015427089f886270b141ec430786ba164a182c5d12562173a17bc6b906e10b6e239858a8347058cb6a40378b7250bc28c876b0ada287c37d81a3006e14b2164c77b0a260014293429f822e1c8c3d2875885331c8c3d2875484ef631c8d042738e4a2d02078c62701e24fd2059c2cd07421a3c3b286b104c20ef413987730dbe1b8c15881530166211446488d1310e116c94a427384c21ac43b28909120220ac46492190532621cc3480b309d66022132c46900020992137c0b304dd07160278055038a53dc45d426f89d64e7a132d3690c1a481a131c69133ae57a4c0e425593820e844cc4223b16a16543404217876a1ec2102c46304090846356869305a60974aec839f08f6236432542058742052c50b83bf12025234a5888470dc20b220f6d7732b5210a2041c5110ece1cb40418005281a620c2ab88412a665b3c92c41e7847608fc3694177a152160c82e411b92e6046a00ec3532b6d0026a28801d0ada279c00e81e70ba205dc2b6853f03da00241db81690a86157c47a86a50ef216d412a8a81156e0a7c54541edadda1ebc9e493132e4a273a0bbc1f9003b514400e856f013305f40c080f903b900764fb872d003a1e649e49405013215b429f940f2e6215b43fc94050a221d9c4b588f7065e0b7c0b48177231a2c243cf82c5002d05dec47816881330cdc102401d803a1fe4a28401d8e5a21ec3d2876712d61d144fb82fd0a2229643ca87790b8623d40b494510a8614fc1088217015600740bb92af2dda5f147f388cf07d100761a081690e8a0064a80801d0132288c15a97c50ae20a1c8ed80d3320634ac368835315ae09cc8b8911503da021c16d421782d21d9cb25898f24d214941939679044600645458ac715550846a2885430ece25ac396887b0f2a1e943bc89f70b8623d410b964b131e14941938223056e00641084223813225bc0694217a8a2150c396887b0f4a1d9c4b5874513ee0bf42888a590ef2170c47a822302ee4abcb7697c50156085c1f44223a8a2150c1a0853f0e5a21ec3d281690ece25ac3bc839b13ee0ba447a887f0822088c5458a81077a0d4c53b96a714d622dc8ed97c31555088e41183bf06a62dba10bc3bf1a55084653b83bd15150816288849683f3275cc6e41e78a22164423b876708f2482497596d50b72271446583ce83c312249e041c18e2e1e320dec25911d106d63d29466831f1c5c281414f8a263dba08bc56d0085039e90081ae81572a84055811701ce2a1c0c78aa70e461e94000814f280a299c53e80d51539063e0c780e7150e24cc1e086ad250a245c489891b104223248ff885514ce06be35683c10f424a7a0c7c18f154e02ac55086ad01ce2a1c533878f04ba0e7c495847b0d265764aed8a930142236422d86a524e5063e38a814f0dd202ac08b80e7150e1e94cd1940514ce29f43f18a9c829f045c05580e7150e22743d2879c822f02ac3b380e7150e1d9449a816914ce09740a78aa7154200043c7869314fa045c9c7870d142a))))) (q (q (q (ReplayFast.packedGroup 6 0x10548f5896b16d5105638493d5121221c434d96030a1e1bbc5e1876f33665a0c4b58b6b31a20d4c3bb440b882a05a41738bcb08164f4c2cf898d1775105620a80ab17a610641738bca88331dbc111800131a110565e987230d361dbc363847d07c633f44c6987d17960a745dd859d0ce266d43668bd082fb643c08a817c882700045b5440b8e1266e405544058e1205a21cac69111920ebc263981c85cf11f4c0583950f7a34ac27f85b90a2623dc3cc852711424fe4ab6956905ce02da1cacb8917ae144c7b787bd080a0e545dd44059a0602aa1cac395320e2f0a1cac45d072a1a6c3af876f0d8e16b40b48b6b0e360f7cc6891ed1212241c45a99d70c4655145e884018d6a60e412b84c2872b1a6c3b787bd1a061b1c01b8723178602ac5dd85ad080263445b587110ee6242443b8bd3075e51ac1ca44018a261da42db433d85a60cf21fac5111082287a1f5c3c707822a321f3c59d199e30aa1ecc1c917f50f3e1df83fc876755143a784aa874f16945f2438f878e10021c2c2f12dfe28ba1c1c73514850e060e48c0886f704ecad941bd873606f2154c6ad05510db61d3825d14e10b16094949e816b117405a86bd04c21d94162869f29320d9e15888290dda47ba1b0c7a50efd0d561d08af6867b0b7c00b43278e1a1c5c5814317859a005a00ec01d15a50c4e00e88c4824b00740924307803a1bfa182c01d0bdd0bde00e860685cb00742fb42dd803a17b215cc01d0a8109c600e84bc84cb00742fa410f803a043a12ac01d149108f600e8c2483e300744fd4041803a01020eec01d12b9071e00e8cbe838b00744e241a1803a32ea0b5c01d0a3902c600e8cb481370074657408d803a32b2040c01d195501d600e8ca680e700740b54071803a26ca037c01d1939015600e8c9680a700745b94051803a0d82027c01d191d011e00e8c8c807b00742354035803a322a013c01d0069009600e808080471ab424240218d4a084200ec071003a0084ad98027004a008c3c1804f00a202ac065803380121a12010c01d007a2884013833d00461c74013943713a626bc1ce802107ba28444c04021804e50dc012801d2c2a099426284cf004222ea013ca31004e26bc38880330e5201541d5805313a60f4c0234053804600cc394801d007a0154510871d0d66009402983c7317e2582029c02300a6014449282f929520d1c490834d23ce247a02ac01d007a009c1b48255004626bc38882eb14421c74bb3403d80de015402994db0d821412019c02700461e0c03880730f560d9c4d7805102d20d4c7f940279462007401280230f06009c3d5803300e2013c02881852b66102a019c08d00ea008c0278783004e1eac178803300a6014401e8347069a274c0b480ab07420f74427898103e20fea01ec0330e6600f4011408d80ea008c3c180270f5601448034075804600cc058403d93a625841c08a20806700949f886872de200949f8826900e601bc16e946307620154027803d2e7a00cc03a92d1047901d601293f104d2260401293f100e601bc16e83b100a225841d682c51fa100f601293f104d2008c3c1804f00a200f42ce93a50c621fcc0e381d11246345c4ac403d804601bc00e802527e201cc16e83b10f0601c496895b30ba20fd401e835d0f5500f62a290c8804b0684012803d011a0cf404d80230f06007403780730a0a1eb41738469002e01d44fe89d905a6254a0d0c08d067a008c3c1801d00a6013c039866d0cea1eb4b4b8017057601d2046c03d13a6023400e806f25161a94283409b8bfe058c4e9408d804600f43c1801d00de0154029804f00e6141c28287ad08d25a5c00b8075056e1b2490d93b10b3a0e3c4ef832713b101d669c896d058a262a01ec07500460f040a38783003a01bc02a8053007a0c4c986891b011a1a9428293c90f5e4acc18b8a4b042225a2046c8bb003901d600e803d305222ea01ec023078200940a38055009e28c4248859d12c20bdc1b789f90d524f8c27484690bfd009601e815702b2051c01180251426274c50283c10389009603a803d003a01bc2e2850480431d9c00e8021004a1a94344836d04e100f601e80750b3a051c011878300e201bc0298073011a026c4968305126e4c0448992c5254e25042c083b508c25dcc493408d8b3a051c0118163124a0f04046930d123667cc49d408da886247a01ec07100de06140ee818500ea16740a380230f0601540278051007a058c10183bb07ca476c01189d31442334448991ff2886258201ec18500ea01c40378073013601cc037818500a201c4027837b0eda008c3c1801d0ba2133c26290230d1200f435287ac80eb01d40468051009e0ae2046c08d00eb01c4037807505ca0c1c0d081dc860f014480142e580ea05cc01182e502b2055c1dd878300aa014c1e283c1060e272c441882d138e50244e442e5878a0f044909359124901d6055815713a605640a397d1077601d40118a13261a246c42387bb00a62f54bb18a0513f24ac49598a2080eb5f441dd802300a20b9403a901f004616944fc8d33295a5de44d74313a95a26ba03ac07514610b96a218958838b1c7c2bf4023804628da082d92d11b5008e1aa81050ed20074038806f00aa008c010804f00a201cc2838505038a11f4256857d0d8a1e642e4816f06da077400c892105ca165c49d8925059a0ef48208f9f1c5e) (q (ReplayFast.packedGroup 6 0x45ac7b1919d0896427c09b852f00a5049e2a1919d0a9e465c225909f0a5e03ec08f8185267d047e6db8986821b634c00b40ff866e464207dc0ed01ca037c8cd8e492c763b5a035c45500d613248cd40f5a2d608c411f910b1ada468a069c04d00ba59c48cb40c5895a12d49258ed6811f0cc4885406b889611448cb84072325019e27a950e80c31a8c213961d26d211a425492ed01fa195401285730a59017e22a968480b308fcb8d401380263402029c03b0aca5a0c445888f000e1f9c972834f023d004e02c80131ac6019c09e832d1b3e01846d1805f045608bc6b9805301fe03d407d8d2f196e32640c6829319b5017e66e803b00ce04f40098d630096017c6d680590bb617642eb82151032204440b886f00d6092c0478d73003e36a422a95770f86326406d80ed01c631e46978cb71b4a0694a8084ad0861007e081801e811f019c035824b0bb6175c0098d63042a204466e803b065a367c025805f1b5a0164bab8da919460fc4697406b8bb6175c0098d63042a204c40380611b46019c09e805f1b5a17546a6822d00d6115422c8da91b6201bc1298d73018a09d464c406b8bb6175c0098d63042a204c40385d51a9a08b4033832906422064463881719ba00ec0308da3027a012c02c87c301b609546d886430c821cdc16a98751ae5018666e805f1b5a1144033832d1b3e004c6b180590bb6175c030886110c6205c3f78215043208bc14382931ae632dc07a98f3024d019e0098d6300be36b42ed85d71b1608c410a881310b6019c0358da280cf362c0098d630462176c2eb82151026201c66e808f1a9a51f402f8dad1032231c0338d491b61023e2ed85d5061207ea035c5d90baa33d2009c33b1b3e0cc46c5833f0672017c6d680131186019c6d8824707da0fbc6b98d2f027603fc01240678bae175439c823f08b2190a009ccdd1b1632142ea87e7100e004c6a681e510ba00d42888cdd1b5a556c68d96e1011e060a030c5d90baa106a02fcc8500ce34bc030852303de210402f8d8a80c3019c6978cdd0bb6175c2ea8da301a60184198812d1ac6043410a88130fce216cbbe8943020e56146d240619b16368c03580671a5e3214030406b80ce34bc09f80590bb21754088853d2fb206140968d8b033a08ac035823b083635cc42d823d0ffa63ac6d4419d8a7a0444bec812d0a2a1bdc38280671a5e337401d813f00b217642ea819d0836216c43187ef2d6a5df468d800703621f0406f8cb6833b176c2278453088e36a46d88da500de110cb828d730c2a32dc6b18857051a196c68d412d81a606140338d2f19ba176c2ec85d70baa0cb41988d9f1ac6043410a8813102a1f9c42d87dd2d6a5df420d8d1b001a01940d896a9196d04361178d730a4a36d2069ccdd00b2176c2ec85d70baa0c0ca3e83311ac6047c3f287eb1022217c10a806b0835019e6428067292a25aca1e4067990a034c6d881f11ae6043443180671b46148c0f788411b160fb46cf410d81a636c466e8c850baa1fbc40782071a365b8429e810d1b4635240f78d4d0026362a086c10d033a56146d296e10a5e17642eb8067088e20fa069c12d19ba069c6d1806710b2218c3f7820710ca346c06996e0840f0164a8741a7990a176c2eb852303de362c11f82151ac60ce419f885c825b337402c8c850baa204c40c87e7100e216c43780671b46148c0f78d8b002635346a48db101a65b84093d50f1a35034e2ec85d70a5e151c6d2844d0865019e2ec85d5083a081c23e97251b510186420805f87de367a02cc0591a5e04bc66e405980b236b40998cdc80b3340403080670bb6175c02c8185033a069c0d28d1b1b3e32dc04581271ac608543f096a880b3017c02c80670bb617642eb80d3196e04b4083810d1a36337404581310f6a362c4098331042a358a096c06900ce176c2ec85d72c1256142978da5086621b440b82150259034e03480670bb2175c07980d32c1256142978da5086621b440b84c1025b358c093c3311b1604c466e40d380d2019c09685db0bb2175c0188029024e3604069828719ba12b40988d8b06620ccc6b18213103221bc2188da504a21772260c5db0bae085225ec0312cf9003e1ae800e80ab0f5402a92028957501457e443ba81a496494742c18d86089c8ed82c5058210ec064808c893f1c9c6ad44979b42476c162867d081a10fa249c6ab2f0d123e07684b3000512362a487290ae9121638683c106a6280a240c3c104ba0e7cc7d4471826a1f52237c3c3210111aeaa28733305612ac966867d3042240c09544378ec6118c44d442987da09f220cc5a311ad0aee98e8221273a0aea20ac51706022172205d1230f3244ba1cac3b52ee50b9e621829d8b5202aa0e6d937079a07320f0c469247a1a22004c29d11ee1b1c3b48bd70f4a05a45e9980b0b3a1e441ca800105ce2b645b58bcb05a60ea43868353142a2f3c35089b100122f0c38d850b03c2188c31599a517a10786348873d2f0e23e4479866510422324953828103c2183a1cac8f708fa0a745eb980b0f2216743d2816917a61b1cc3d85c917862eec69580010e3611741ca8ad916d617ec47c99d7142a2f4431199a5179d0a76c05840b17861dbc3b4847d0b3a170c2dc8bbb17960a74288841519ca2f4c20c8711082510669ea890910e227fc2088528882b2f0c34d870927aa580c48386e7116a) (ReplayFast.packedGroup 6 0x14488591a301b6016c0258233232e3d8c226803b1505002e3948029213e45ac09a83f9226604fc014909f007e468402080a304ca466c76b8e49010a258a003c0030052427c01f91a1030a062cb4e90568007002c2968029213e002c8ce852f005e000c23e80072336126c0c14007826e03b447040038052427c005919d026e14bc001919b08aa1594445888d0fce1ffc22a8029213e03b409b803f23423d8cbbe98eb000e0644096802c8007000c8cb9513007e00a413b81290155000e014909f0016467409b803f0a5e00bc215844b0aca222444588652676018c2179193002200c48cd801f00061bec0b4401fa13e11f424d819f1c91000e018919b0a5e002c8ce844b005e00a484f81370aca2224432842f0806018c8c98435111e007c00180e501be39240638ed6803f08ac31980f5003e468c00b96ad046a4392018c52f005e002c8ce844b0052427c09b803f234215944448865086a180444788810856491c6db80ed091e13e4115862f23462bbc32a400b8052427c0938029213e00fc8d0800b233603b402e8547232e14f42a4852f1b6e00c442e80570156064407f40578052427c0c281b131d6415c3fe87e72d6a3d8a018c02f0052427c01f91a11dae09dc43588011271002e2b6813f0052427c01f8057001603ac07280df006244cc7248ed7199e01bc06391a300c20d8a02bc029024e427a005c547232e14bc005813f00ae467a02ec547232e152409f852f005200fc6db806500d21124223919b232624748cf805705f20bec03a817c801700a484f803f234202ac00598c680af06140178029213e00fc8d081d70ff620049a088a90b6615e482b81b30362464476b886b017a113414791a300de44ca029c029007e4684055851f318e23dc469402f805e12b401f81292ad6559430540319b6e03ac07280df2266392476b80c71ad6125424e8970805f12b4014803f005e466c0188277015500c6014909f007e46844559057031602aa017c029213e00fc8d084b71dae02ac005c1910316464482b832d175a002a014c029233a3d8c099803123361154017852f0aca222c99d805320ae05c41448e491dae5c648cf4053a33a3d8c297805f233500c61bd8129005f00bcb709057007e468405581950f663b5a017d6e120ae00a401f91a1034a3b5c7b18109233a04cc045818502321f943f88056805300a409487931c920604014812901563d8c0148547232e152401f91a11b6e0a2476b84bb03324644196833706763b8c8b5910b002e180c098828d0092111c48e9192805304ec01f96e1005204ac71681a523223d8c76b956b20ae4684084802f01f200c4058956d0b7e5254394835f1a621d5c1269262806355ac82b860b062610fc8cb80f9011606148d098a300ae14043fb919b0fbe4d52017d05702123b5c045956b030a468472480dd03b600bc9a6860b02a2628c18987f70a0210fc3ef87492dad00be0848ed7095a02c4a6f956d0fba0d7c3f48119026245aa014d6e120ae04ec01f91a11b6e00a40888f6300ba048c1c2802f01e63604c8588f705b630aa017ce4900623b5c0ca802f2dae12b425d8aba805f392476b80dd005e1f743ed8053267645acb2a94ed0bc609e202ec1230f25015e0a88579233d014e3f481070262046201fcdb700a606a409d80bf007e5a242a18575091a24f43ab403f80a606a405f916b018a00fc82b8f630212467402b91332ab61fbc448813b00ba466c071856b1dae08a48d1405d83520dea02bcf6300ae019407080ef1dae466c10484d1321500fe8ce80671c92031482b8f63021202fc8b5813900ba465c026844b0f8e08ec11b80f5226643948c9803f0719017606290570212014c07c80bf22d604e409d96e900d601743e3822b18f1019e05f916b233a04e4062905700a604ec0d48087232e153c03584e70062041c7b184c92336019c243919301a603d43e34087817e45ac8ce8139089600e4026808725ca1fac06290572a1e3d8a043c0c520ae021c05f916b00a604ec11d823f01ea44cc8d1808f00de466a062c0bf22d6014c0d496e12d6214bc2a787ed232e05c472482891dae03741bd919f233a466c24480c511c102fe02981a9023d023e2b3919280b71d4c3a5833103de1034a96405380a6427c05f919700b631641969057232203ec0c48ed7011e049e0978f62811f200c149808e81f7427c029805b18b2415c0ce832d232202fc8cb80fb233a04dc0eb87fb2682049c76b808b2d52023a093c4db037e54040bc405b817e465c029909f01f645ac09a8187233a01ac0d384db037e59c41fb95012326466c724812700b625920d3c0bf232e061c8ce806b213e03ec02e8126830f427c8b58135017e465c02980fb027e5ac482b818703ae1fec9a081891dae200ca6f8287095a111421f80312b0a265c95e8add317646420c4c1bf2cfa00c4b444187ad62415c029909f030a061cb4484bd1dad02fe84f81f12d62415c0d3916b03f606140c381892d123b5c8c88029017e0fe400b41fb83e25ac482b8f630212427c07d9672834f07c4b5890571ec6042484f80fb034d07c68ce844b213e013402980fb1ec6049c62c90570212069eb39819d831204b61969190824f3d8c016919c81eb45ac11b80f4805b427c01d916b026e00b48b5823122160cec30840f581ea4392029c1270a86153c8cb909f01f6))) (q (ReplayFast.packedGroup 6 0x23c5f3802f1545023e661848b0d521874b53906f21b6076c0ec8c86810f1cdc00c81550056317463285d506a61c6431393f52b6e002c47c8ae90a164db434b8af92806104443f40838e2a0d4c25288b71072104447d8a0d09e501d61758bd880df1d8c1a9870d0e36142c3788839094a3172015c7370d4a279a00cc00d0e1a1cdc973990532a20564ce48513087a0f64b6a845b0d0e19ec23c84770b3a0d4c00c802b317601bc3b282eb07822c1c61b978b0d3e097463285d7306a1ad4adb87c9106214c462e99af305901be1dd8bd91786521448b87072f162f42015c3530e6e0034c6e839b25ce0614386802b13a22f644e68ad917861c5c35c948501fe1cfc48d82d1059e158c2b088552db20ff2015c7670eca063c583808d0d3e0974ae4885d108a1cccc1c8c64803330740e08bba801b1cdc015851300de0064019852702ea05cc578857701560c0c3b7835300ea020cb58808703763fb47d08e071e0a16640ea88a3113e22943f493410fa6046400680a508fa12247f5951101be39e41f282871a2602ea043c5130a4e5ac4295817502e6058457885770ede1d9cb25832f27f2051493481c52416091412584212e8a140410182b7083e13f42cc98bb114a1f4c27b82ad1c11020e289852702ba1dec0ff87790106202c7f7408382565f6203ac5130ece16749f1807514b2147a015c02b0e6e00643d7402b80de0e6c00c80ab0e6e0c0c973940502aa00ac62e8b07142a04ea015c0ab112a0f1c5e7802b17a501becc780199832006458083a90606623c055876717a60bac1df96410596315c90c86a1109a0ff41fd81d10586634c363872f30160f7c0ee85890d120af40bd84d92a01006618180ad00de020c00280872b565144293956300321e6404740198b9a1b1428b83b501561d9cc938779136205ec0638a19063a006403d89ec810700140568082810f5c7ccef80ab0ece56aca2885270a5a173404a85170a2a1b142f4808f03da1a843cc817301f6296c043899c81f70474c6982bd010f099c0434083ab5217a2037c737060602b4037971f33be602cc4d8767010602544c783531f9d02563978a2c80df020c0558767012a602cc4d82df0372005c0bd80fb0e5e28bc06386a100f601bc3cb8a1881f700142f44095800a025435085e8812b0b2400280ab0ece1e0498983b50812558c17289b1012a1b1c3cb989b05be030a056c737000a02ac18187670d4a56acbb993c9076a025c05681730812558c17289b132ca025436386c50f2e552cc4d80c2815b02b439b8303012e020c9e480ab0ece1cbcc0588e3313606e4517813d06a641f2056c7370606025c00295ab2e3e263ccef852d084e0554c05989b1251025e00293c90ece062c3c887950f32025c4c78a2d02f9025e3b386a506ca1a24ad59773076a26c433c80ab015a006404b82af011a0d2a056c679130e4b3c0bd80fb068602b491c418b8a22001429341898a7a2102002c7f9000a1dfa0c3c39d079d05f6967834482671c6409940878ece1a840db8425010e009a0bcc73725cd05de1e095d082e32bc45944155988605a457d8a15188d05461c98016827f2dec5da8bff01aa2b8a09dc16917c20efc5d78b1518f659045f0411b87820352015c11b141200aa09cc2df062d04de1dd8106826718ac2494131b3a204bec7b88da825b0b4c35689171236232442a92830aaa0ffc1fd845701da08fcc2d412b8102038a093c3c10d5a53fc3c395db07fe0fec46c846303ce04d436986d70c6e23c2091c92b00420722089c3c1022500ae57e83f30e1618d429a8123078e1864ad395992be619fc48b891305b20b5c1a9936d23fe2b3c4a585eb0056203446f81f703c60dda091ca5f090a2982068c1550192034205cc2f1005a36848ed822701720c7208fc3c714e9046e1698a150c6a569c1548113878e29ea088c02f0f950426349839b0b75041e23587be81ff4c8c3c440fb810a240c3fa826b004d03e60a5837e81eb67bc459873a81e7097414586eb109103be1df979681031c1417d8113010100c6018801681c71cd44da400980122ca2070c14b0742168c57389012d1e197c32e88488187030c070819903223a72070cec9031a421a06fc7011cf103764a489172601036e8fc95c5050500a6364802881a72b9c48040c58e46010c3aa40bf828e124205ec00116d902d63d89316816328cc39484dd0eb5028e2c78176805f00bc16291db04ce09ac17e8ca8806700ccb6a408fa80a4f242f4408b896e12cc76c408784d625bc15a82bc810b0becc91407f83d229e4547407d88a60aca037c1cb032e02aa035cbe70b5e16845484069826e4cb2033c4270d464b4ca9884a880cb1a641764063ad4e014202ac055127d017ea16806080bb11a49b492070c1a1b04030405b84c20d9ca69405785be01fa029c3b931a2000a028c43f0c4101061cf80b4807f0f9cc61403b8b4e0812018c61304e500be1ee82c0805b0bc424b40299352046a00fc3c7035500463b6841480171d9436c40078ae60092001cffd00163d8c014909f000e467409b802f007e46840018ed704ee01f449c4003807e4684014909f1ec6002c00f9057000606c400893e300a5007e0c58808802322e40d897911855002e0038029213e03b407280df2336392476b80c7093614b2003c0031d76001c0018029213e36dc00583310ea6) (q (ReplayFast.packedGroup 6 0x61b410f9241050a0894a3a88671a62026c0b6847300e5024e143833d0f061ebc02c808718920f1434986ad11ba236c46c88a7103a478c41395d92f2a4a1ccf988d50dba1c7c2ce820f012602a4667952b0c4617ac0f994751a622bc45b440a98e3e1c543568bd105f20a54bd88c45136a30ba049c71f012a024c60a40958f06347c5db86731de1024e3c18bbb011349f44d5803e810f09641e285d50d261ab43b08087310e236c46c91ef23c6209ccf984b933e1021e12c83c50baa1a4c3568761010e245ccf984af096e47bc41492ca810f0964415931b096267c202cc03900b20b4c34986ad01120aa44ab88db0f7202a4043960101261b749ac92d1023e19da044c0390f06188c04a8088815300e4052c783012b0a1c054408980721e0c054803900b21e0caa28089010e0eb43d680028127552405e408980721ab41b883c104ba57641cf94ff148a31dc959881b11b2039a043cbdd26b22d6a01cc05905a61a4c35680870782097423d82a92bb224ac1cf94ff2bb60ffc1fd88d90112039409a928300725dcc05289e91bd1021e0008059179e625457892d105be021c1d48b9a810f0b9c02c82d30f0644bc47a85ce80b3021c02c408f934a245c1a688c90f0a2b12037c2d3055205dc0918623069a2b1202cc7830152024c1dc806f148a2904047805907360b4c34986ad04d252a495f8163155e28d4628809518ee16a433b862f0c5a363c8f880dd004626940ea813508c25f4a047c09300de0f1c1e2808f07722abc9338b5a811f0f040474093876e02ec037805907360b4c3568783012602e45ee80ad055253fc30c862307f631f41a6849e817701bc1e083b117b9024e049927d017301bc35680ad250a1c7c1db8c38815b246c42a891323fe245c464882100de0edc1d88a45035e2f72049c2f100de01641cd86ad010e2abc52283b117ba2254aec94ff18a2206c46c80e3035e359461c406f80b20e6c16986930d5a0e44049806f060602b42ae960114e2115c11c80b9161a572c95a8ac10c8604d4463883d06ad02e61dd83c7078a2a2453a876d01720f2c45f40ad87360164037830301260e4438480ad07760f1c54483cb02d102b638486df0dba0b4c34986ad0ec24a1433b89171236208446488d110aa5f1c5079283011211fc1fd83ff01d208e4238406f873602b41e3876f07720be43b686930d5a02ec03780df0e3e193cbb540df87360f1c586805905a61a4c3568b8f140e282c18f871106a20d3c484855d2c024e5c41099432e3502ee1e382d30d5a572c4d287110b5e23d45c740ad812602aa054c7ad0679024e3b780010772055c96083d329520bfc19e83070f6101660498abd04b2095c05680a9257e016453a40ad8126095c95f8059155d02a612b92bf07620e6c02c8a7f063e2404a548a3523c6058c14a82e725c101660498abd078e024c12d825f04b219a41cd82d30d261ab41d880a916b658845918983130a2b04193855d2c02572c9cb81d303aa0162054c6ad078e0254942891711921a4c169891b10aa0fec0f383ff03aa074c33b928308ae208413d89130f724a9c46094a9146a051c0b180a90c125fdc3e087c310760d5c18f8c510b521614232850f0f6902a663b9549174d025636e871d295228d40b18c77189e16a44af409384ba023e1da8bce810f0ed457e8021979e24ac0108bf08107097416996910d620424422407591ee0cf2031c2eb079a0de2028c7670066144c0b0815d09a6043a006c019001a0f6c1a9800b00320c0c006870d17a6263456c8bbb05a61a4c50a86af02662f3c5e886bf0e56669431197870e3662745e1400b86a60064006800b131a0144396987b31a66394b9a83bb169a5d7c09480050875014600687370032340c1a9800b07460bac3b2870d00a24f24031807502aa0d8c04182e105a61a4c0998c5480eb481c9b48427015214b2031c0510606003400c898d0d7e1cac015807480a30c0c00687370032340c1a9800b131a0e8c12e82eb0e1a1d9c03186bf0e5601d435099a50c92188c0e39897010e1c6cceb88f323fe20cc1be830f028e07cc0bd88ad311a25cc50c809300a255a434481eb05c9021e0888b3c80eb003439b80191a060d4c00583a305d61d940aa807501071c346188c570e36142ca2c407586a6002cc4b873700321d9c1698a15000a639409b8b4880c7003439b801900162634031836305c2315c6168c1317e21c6c131406380320034005898d06061cdc681835304ba1d94350989700c62d1459b8b4d167a2cbc5378b4a80c70f84363980b11fe0774be09679043a117c0e7400b80320c0c0068d03131a2bec575846316025dbc561987b15e6167c47f800b0d4217f4088851b0bf62bfa005c00d00321cdc6818afb16025dbc561987b15e6142c38d83e3000a1d9c57e810706c61754005402ba40e108c0314019801a0614386802b0e2e0d4c00c82eb073a1e6c1e095ed0cc220c4426831107f6042c0759672803300640bc8ad88033003400c802b286e6334594807506a61c34041849929d21acc35c8bd10cfa2efa041c02b001a50dcc668b290c4655145e8862b17a501d630b816b055500ae01587370e6101be39a8aec80571cdc97380750e6e4b9c5ec8b07010e31742ea873731ba0e6c0158019060605541a9800d010620bc17081f50d32129445b806f04ba188c41b88210506) (ReplayFast.packedGroup 6 0xb4c04a8093094102565c080d51825024e3b286af08ba63dc36a408b96d62ecc5e78ad927120022020c7a5280a1c8c09f8bd30f4a501458087a500f22e1c02088f7164d01e639187a501aa315a00dcaf100c6007c00c99031a56146c03c800d05d657240b4921900361e9439194051a4607f462b401b8032146c00f806332062bc4695800d02d20e244eb801a80e311e423b81c480375724986891b0a3e0724cf9801b29423032031c063076e6632031c01900e2018a03ccd2b073e146a038c0710f4a668a038c07113c20edcb8f82ef028202642c38f6e80e316e41db982919e256aa019c1052505007e00c80790066007c2e9807113ae024a019c3bb00661e94391887a806700cc1db80ab00f20efc03ec07f16d501e61da803380f200cc1b0807080f300cc0a793ba80e3007c00c806390d2174a019d5a90776006401980ab077e0f1c031807f06c21e04bb983890cda19d427f97dd15e22b7c5ef83a9082d018e5788b6a806702ac1df83c302e1007ecc68513077600cc03183b5003d018e8ec867b0b1500ce019980b076a01e41db808a80670eec00c8767036a0ed400f8729115e1a1c33d847908ee6484046863b0a42217200cc7bd00322bc4019805116d500663de8051003200cc56a40198f7a482c0198019024600045d24019803200cc031806d175d018e019920b32a2018c03885af186101c603699510e5200cc9058063077e09745c8871f0f12244c8ff9a1705d223f2036c3b72929018e5408051876e52549dd4033b2a200cc05540498e3e509a019c07f012a6544028807f15e265440388bd300662c04181971f041a07441df82eb073a12b412e9a17108a48649b68821109a315c0c383ff03ea22c414d91f905060d341a7835105a2188c229804900fa672cb768eb0806701fc04a920b00e211cc1ce82eb077e00cc1c086a500c60974d0b884526da208406d8c5680c701c4580403380fe0254578995100e20c0c23e806d01521b2401980c70576082c58083bf05d60974d0b884526da20840318c5681530efc175839d07ca1b2c1bb884526da208462b8b01105e47e4141848b214500ce019897b0ef2060a036c3bf05d60e74181825700da0ddc422936d1042315c5808063873a20bc8fc828303ea122c837403380fe0254578995100e250143bf839b0066051c5e980ab18d62c0462b80a500c61bdc150403380fe0254ca88032814b31ac580811b18ad01fe0068168803f007c03f40718f7a65449058071014a00340548169160e03bc0288c5c81530294536825d001a05a4175839d006601440a3847515610296091809b85d60e740558af30b5e077c0a38032812b1e9455f407195e26544038809b001a02545788b29059a0b7c00b87a517b1026e59486b1059a0b7c1818783078a0f9400b87af15b20ea40259123037a348448b94c280e3026c3c1807081372bc4006816917b21e942de93dc812b1ef45f140718d92482cca88af1001a11cc3b386ad00e20ea4169816901562f0c1e3857b0b5e1ca404a89a50136245c311834d17a24db43ab873b00721a84ad4831911d101c6905995115e2003456d8a61078e026c5e880710c4a014457e40718e5223b4215807111f9026eaa2862315b2025616986930c7a19da038c70523b611cc2c882fb00e2103c208858b0b3a051c5788095122647fc04d94ad15b1026e38299e508e6162c2ce85910032025448991ff122e4db40a3995115e20ea48fc93eb013601445ed409b8e0a679400c995100a200e204accd133e6317a049c0790117044c54283bf16e901e60068078803365449dd8af102d200cc9f18019028e16745d28b6b15aa044c15f408982d200645c08ba516d62ddc2408ad4810f469c0458edb0976469203cc3eb15720f1c1df8be280b327cc17e82fb04e1012e03980790096029402c8287067a31243bc8bf30422361a025c05900e60e6c03c804b0e3e1ba40438287067a096462483c5014a1de40498845122e685ccf9859d0111024e0258715010e09641e286930d5a1d8441088c910a20b1c37a928308b61b0405084eb3231012e1e286ad250a10e448b804b104209fc04383c505a61a4c35692850cee1d0c8f389170c7218dc09a882111921bd437c928280f30a1c19e878300b23124043807312560e6c3b086ad05a6175403c8917078a4a1c38f99f30b3a1eb4044c3b517a22eec6678bc280f309644108c3f0de901ce05280590126155431b86ad25060a1c19e87830f5e0964624876100e601e448b808910422144bca809503e651d45ce40958f465dcc0e4407984b20f1416986ad250e67cc3748079015102263568c49078a0b4c48b89131236208441591ff10aa61640d788f517a101ce143833d0f061ebc39480590126155431b86230d5a4a0c04383c50d2601cca4480950f0609641e282d30d5a4a1ccf986e901122eec03cc47b12560e7ca7f82b123ea1c0a039c287067a1e0c3d78729012615543118059010e0b7c12c83c505a601cc03c92870dd21c7c60586830d824904a30947510ce21145b4839706ed01e63569283010e0f141698693122e244c48d882110560b1c8ff88552f2a616436081af00f260a45b34073850e0cf43c187af0e520f143498073012b245c163866d0f0101ce1b480930aaa188c143833d0f061ebc02c808705be0f14169928733e61c7c2ce80950d06)))) (q (q (ReplayFast.packedGroup 6 0x3403781688073278c47a804b312a2cf2010c00101561ab4005804900fa2f2c5e197b100721444ad482a7004100be0058001005e1674a1b8049001a05a40378cb90c2d01263c180a705a61a4c005876716d62e544d6825d073e24acaed8463024e2ddc5c0805d173500be00081850f0600bc028804907360ea4ad4804b164101461dd8af53175012616986ad33e6245c410882b04f604b4c2c897e805f000416981850d5a1e0c00d8b4f014e00bc1cf892b08f657641e0884d33e626941ff8913025a04d48ff89ad0f9e4faa017c07d17861ca4094816b0ada00bc21d403981560e6c14e83c7112a2f4c5e186ad05a6023ccf9403185be00c2014c39f04ba4c0a011c3b706c205a200fc3b713c23244ab485e88037006c036801b0a5e002c028805b003e008c5838ad915f62c043b0871f076a4a2c1ca850b32821edc33a83d9122a05fc53289a28047007c00d805b00a214bc00583a90046311c5e98c6b0b420ed494583950e3e004c34583d908c21d049ac8b4c8047006c02883a9003e016c39b852f00160b4c349802300521c7c35692870cee245c48a891b26da2084464888510aa09ec94183fb07fe115c1a8834f01da00e45e589d10a1604b4995853680730b4c1d489e3072a00e41ec81f5338247e2014c3a90a5e2f641da928b0cea002c93693591615008e02d80510776008c5ec83b5251619d490140238a5e0eec34982d300161c7c1e380ab15ea2f2cc5d86173282008c48b88c90aaa188caa28bd12fb62f3c9b4928104921ea200fc01b00b60144005836900520eec12198bb077e0f040558c4d160e142c024940518ba007c38980628093016c583825d00a20e743b2852f00923174bed801f00c7319433e8c1c80932c1c34982d300163134b218c650bae1aac02481f30492283c60e843710350126ad49a1f240e236caa183d88053006c02d8051001600a45808c4718d657242d080488053006c394805100b6018c175839d0a5e002c03986db160e2beccf9871f142257b4333850b01f2244c561884d088202ac8ff807107ba33fcb21866915fe00a41a6874f07f64a044a3824915d500a6b2186a107ba002c3b3808512065ee42fe92fb084a009c06480290b962bac27f808680e70e74ae4825d2f2e048c42280712b52020c4748b530d56590c632407198ba048c57e40638e525014175839d0eca14bc00580a500c61c7c09186670956335c57d4063960e035462e405b80a21c8c3d293c9262621ec33693db0b3a001402d83e10155016e39187a510f60eec1b0839b280a23dc02d400586c20ed43d2940527922f4c0458bcf000a01da02dc00b00b62b845618afb04c233ca02dc00b04ba03546218cf317e101460058ad5172a142c02887230f4a0d849e4931310f60e6c1da8b770cda0eec5b593db315609742ce8dcb015501465cf8ad50a5e2e940918b6b076a278c03998951641006e0b4800d0a5e002c3b3805100022b545ca82d30d26018c1cd83b500fa09740918ba5000a01d43bc801b07be022445e927923fe237498197f700e202aa00dc051000205a40068ad50a5e018c1da807d02462e94002825d0736002c5ca87630d260b4c3b782df16420ef43588093015626341f08b81227244ec6bc8463003615842b1859b297a28e402d88a50c7e13ea049c6b1077a1cbc12e839b0a16066c2d1930311ca372c5c08845253e2ddccd886c528c20d8a044c169001a2b5412e800b172a142cc05859d011202ac04b83bf1b962dda044c3df02d200342978767131a2e04cb88071973a0444083406382d20034005805100022e543b18ad505a65dcc3c095a931ba2ddc33a8b9b08c2175431a976d00fa0e7c12e97ad297a2114357930300e22e02028c1690e3600340058b9f188e0edcc14977913c21d8c28598dd17ea1a2c62b846100a2207c44b8063028e16142cf85a3182e01c64c680aa80c7002c623982917ea1184bbc868b076e2c04179818117a60284063839f04ba106414080ab05861544c69405182d21c2c2ea88eb05d20c8418d92410c4660441b1404180122eca019c15900b100665b4800d178d002e57880330f06002c00c8159339213c41db8059011100ce0058d03001605640288ba5001a01640b4401f85c20a6c07a862316a65514632401b8eca1abc12e81308017002c00d99152bfa1a9403195ab0f021a9400c956d2ad2144c9e4852b084e4bac210972b0a0a08340ba85f88037002c00c88430d4a1e040ba84df09d62bc4031801f00362e946358bd9160e307435780328037002c00c88430d4a1e040ba84df09d62bc403180ab32aa006c0208bd31602305c2d881cc80372dac56a8211173d002e57880630016006c5cf8b6b16ee2b544958ba48037002c578801900362c045fa8c6b17a6120460b401b8032007c578801b001601045ec8bfb160e3074ae499ad33a1010657880ab003e00643568041250623648f195d933b22eea020c6ad15e202ac00c876715b22bac175839d013616c430f8519028e01c49b3400b80c601040058169001a2e7a005c04115e2018c03e804100c6007c00c876501260e7c12e82d30d2605a40058b8116ee1abc96d845d025d024e020806302d2002c56a40418036006457880630156007c1b087a50e460e6c98998ad280a1a2c02080430532188c045809515c22bac684809304c223dc561409584ba) (q (ReplayFast.packedGroup 6 0x1a6c06e8baf0e220bac05f941081bb2adc1df8073010e144c3b585b7080a2c5401589012432510c05fc147064502be03985130ed61c7c1c780af1516244454086590b6e2acc20286b3317e29aa057c073010e16bc96e89130f724e6405f80af25d6001c0a3849117b502fe03980870a261dac34d91ed0ee605a438885b700b202fc5b740af80e60e3c5da8359004902460b1832280cf2dec0038ba880c302ac0228bd300e6021c1df803d0a263dbc5cf82eb00e61c44c869411169a051c47b805900f900f6039869528d2001c62b402b80e61dcc337800728d100960138072800f4da401e8025240e0934213802b00c219ec29688cd0e9a001c05784a32a9603dc253805480c300f4033402b807a2804012802b0cf6019a015c42713ea00aa01ec025240e4da412684270d4611a403092d30952504c3608d8d0dfa0d22012d20704024da412684270d46504c29686fd0a2e00d401e92d3095203f40488007004a233491985e081b7021c3ba400d8e5e003200ec3d705fe059400e40d9a94a05a206bc70f03ea0db2051c4ef2d62028a06ac08700e50326080832509c213949df40238046120cced40c780fa005a061c087000503061fa807c817b021c3b940bb810e52c205cc8f7044e5d741d9402f805e169c5e58b45147e01c204dc3b100050206a5483d102be0c7411082e4804f009c05580b9160e021c04080bd01360ec456c8869017502f628887270ada25dcad58ad90177225457d4081960e0f1c0438ad511ea2b6400c8895009a01e457d859d143a020402c40b98156009c583808715e64b7448987b901762c02013c0ab004e2bcc05c804515b102ee18f8a1a81730084043822315c2142c1df8ae701c224040b494932732211c57e87bb00be019c22d8418804f1da4055802715de0ba447a8021010e2c0456c868f00020efc0a5838715a9009e022807d0ed225ac00c402195f602e4010816307aa009a010c0bb00422b0c56c83bb0a263dbc56a801929021e6434d942f15c102ee397802131c602ac56c8aeb15860984c698b0130920d544144021b20e02ac05d80bd15c211b45798087301623dc2ce85bd004601145808aeb15b21a3c1df802115aa1c44acf82eb2822241c0a3859109aa14e457f402196021abc1ef8020817b02ec57980ab010e11f4c0588f707be16f4aeb8023008a2c0428d8aeb15b21abc1df918f009600867b7814d1e4a142457f820f004102ee05580bd15c20f7c05d40bd82d21c2428980872b3650549078ad901ae051c1df941105d63dbc56a40bb95e602ac3de8aeb0b5a05a436380870ebe1a6c8f6845d121210040028afe8173340c57d4087810e0eb417140b796ee16545ca40a9b2ce0ae2045c001011d01ee1e18b2880d3481448489071202208441a921901525722026c97d12260e94a71930723f9011602688f726b252a4022821702be0884183404d809a01f402ac2df021901361ea804d2ab223d405c404db1a601a43ca804d07aa0be416f872f0ed202ec0af815702c65ac447a8055060e17342c6925f29365b841c583b102ea089410d81e5339601ec0f093fd0a0e02ac04580bd2109022e04580b70786156456b848916ed02f689d818d1d8d02ee1ea82f680d30f5416f872f2f925a4ca47817302be055c06c98d3018602aa026c3d505be1cbc02697c92d26523c0b9815f02ae0364c6984fd0155013647a80c101721d440b380c101721d3c01183d52b461cbc1af873705ee173417c834b2d4e0b7c0af815b0386646c0b981750a5a4bec055806931a62ab427e974702922d34026846e80d32ab416f80bb2e8e0524c4d8f9f009b3f847ed8fb71fae08e402680688177626c27e40b987aa52ccc54815702c6649204fc09f062900c603e8030816b232441082d30cd2198c23184672f8e4a0cc30929e815b4e4447b8b288153097434e83ab0852295a053c0770031029613492bf146902860fa83ab04ba57246cd8a56813701e400140998342023a04bcc470c3630c204ac3e9023a1b3c04a89dd03263e5a04ac11d07d21b3c8024005800a02d2049c0053211023e00298d0811700142f34089800a644a043c0053189020e0028aca80ff00149d7407d800a1ec203cc0050f4d01de00287ac80e700146344071800a312a037c005174501b60028c6280c700145eb405d800a30d202dc00517f1015e0028c1a80a700145a84051800a2c5a027c0051821012e00283b8809300145d84039800a2c12017c005166e2eec60d8a3f182d009e02782ff05ba0e6423b84790602009a011c7512b5500862d68120803f1ae4cfa97b08037000400cc00500a500364ad97d8801700143d68056800b002c0028b0080170064006816913ae002a00cc0051435002e00d8af3000b006c0058005003e000400c8c40803f006c0058005186e275c03f8ba48033276ccd1400580361d9c00f801912d6006c00f8019000a23d403e4019804200140108c190031008600083b72ef22fdc5e2401f80360084011802f3052278400f943d0bd100be03f8b8c80471d9c4b5801b004205a4006818b173d008639b802313ae1c8c3d2887b0776501401082d3053e0d345c68a631859008603c8b90801700843c1801b00160edc0fc8c308017002c5e988f51861002e1cf800b01562e7c006816918620d6c65c400b8016050a010c01b005e000401c80490042) (ReplayFast.packedGroup 6 0x3c055800d077e1da40148f6f12d614240708c0a805300240b48023010e02ac00685a7142e240452a80268047003c00a800d0ed202ac03880571ede25ac28485cd0336602c029400f801a00241b4800e802b00341b4800900fa053c00c400f80fa0062006c009000e0114031816900fa0114209868f001a241c45a8709008a0d4cc1f8bd1262e0eec0564009804600c40078087000e00540558027001200a418f930700bd00a65ca803b170100260138045015600bc594800930162ecc2e6802916d62f4402c97db0c464da45e7402f85a601140258019010e0a1c1e18b6b05be1c44017840a80bf0efcae44059810e0c7c48488c90e221a3c1698acd307a3052018c001000d003e0078023800e1c8c08b88fd05f601640b082e4801f001c022801500c6008cc05800f0b3a011405583bf00ae1abc038808f08c6025c01c40238156015c0388083008a018c029804501160f22007c5cd0ed23dbc007853b33fa51da00ac007002a008cb67862300021ef4022808f00622dac0318711063e24249b68ad9159a521c5e88647179d00c604780ab006202ac1df8067171a2e541118ae716ee240405d805f0c9d019e34780ab077e0bacacf8901243268640134031811e01bc038805d2baa211442387bb0832118405a80388047188c00087bd008a1b1405583bb07be008c0338799011e01cc018805300de026435882cd11ca0bac348860f056209bc02d40318d1e02cc018407396522dac148806280470f7c0008045065a1d3c16f804b004500c65908b4502961c44a0c40238186014c16680a2802b0114000804b002a170c0218723004600c4c2b80890eb900c6011801500021ef402286c50e461da41af80730f3202ac047803133be5ef403a4031806201e408a8d7d02dd01e605588051a3a583c04a4031815600c489183bf00f501ce00a85c30189008e00a8769130e00542e180430e461d6a00ac0010f7a011439187692d26602c04f952b00460b7c018808f014a0cb4889801503121d6a00ac0150d8a02acb04907f14560c340b74023808a1fe404f872310ea5a4c362876900460cb419b8084804754ac05580af00e60d7c011809d01964884a2880c8804702ac0118a5d00f20902057d857068d029602282df0062028e0478fd0813f1c8cb4983350ed2217439196930656045cad2409980de014ca2a8062812f052c07940898f320d12042d5a501610206043895e80e701e40398d1c80f301e40558073800e01cc0404079800e01cc0c28079013d02061e9801a80f30f4400d4073800e01cc03b83df313501d67fa826d1f4501ce03b898d1a3a02ac022876900fa1d1cb4980730996008c0dc407382060f7ca6b40678e46045c3ac401780320b4c19e8045002e475c1e882f92952499c0ad816302e602ac033824f2f7a26dc27780a32cfe149a033c0ab23ae019ca058343010a087415282a32d2e26dc27381250ba1019e1a082a309dd019603b801a80c34a843c5404780fa01d201ec39b013100de3848711174100ce022800700ee0cf45614031800e020c1698026805b0a1c09c402b810e4e5a014c3df01710096043954e803f021c4f74011810e2cb2006c0872d1d001e0088c6b000e01145e94007802200345cf800718d5003601e82eb00e61c44019802d02960354a1c40078e5e1da40168185006615dc52182f112d6145c01e801f27020d740f9802507be602c0d6808510a60c7455485cd001a00d4003986513e2513402380cd2e8500960168185004a09740198029005a061401280d5108a2084c69827c803f03543b4896b0e5e00b40c280330aee01cc03e8405324e23dc01583bb01a600c2008c02d006616a403983c700224a243c486e700c100460168011078e00cc2d4807301aa22545d9800717b6007c9cc954f12022f448f1947f25ba2caa008c01112261ee40398033005a16a4944808700ca01cc043939900ce01e435d802d006616a40c28027005600dca4b840480cf01cc043802d006616a40c280a507a2019ca5c86b3006e009a03ccb31000e2d5a033cc05000e31ca032c6dd0055004617c802d006616a40c2807328fe4c041e397b325ba036438a88f5127e00445a08c3b12ce0202030c59512321eec9e0403780e61a74b0580650e22019a016c02d015600dc02ac5c7120a022201bc02d015600dc02a927d00f2006202ac02d0a2200dc03c80ab0252343c1c14037805a00dc1ae8077274d00de055802d24fa029a016c0ab006601cc618803d0a1600b45fa8595006e31ac2d093c10f76242c06d403780e600cc0168bf50b2a30c42858577131a025c9e087bb121601cc0198595007a036a016c0331862142c01e8a250aee01cc0038c570baa1c3c01b8769131a025c60b8463008a2f4c02a8909120e24045348893169a16141ba8c5f005a2e7c0678b0080ab00f405e8072806f30c401b815700ee52a402a403780e6001c62b870f006631ac2d0803d00e6090c04382f4806700cc62399050e6a0184c5685b90ed601f40609693006d018605588f510d2482c0398c6b173e305c5e983cd0b620132019cc47186201840ac80332de2144cad5852b114219aa030c061012202bc5f08073010e144c3b580dd18f64e6448388b5017e2ebc17886590b6e32040788168817f01cc04393991202486455b83bf017e52b206ecab7077e01cc04380071812))) (q (ReplayFast.packedGroup 5 0x46000800f00221abc02280870ebe012c010801305a62e545e58711240a01a406b825d2c0224240f98c432ffa188cc2a802280231abc00080450ebe118c00e95490022007c05d85950dbe008c5b58b9b26d22b543119870803b118c3578001008a021c347875f121224044498019009601f4009872311a200a4143987b30fa0074020859d004609749e28af2805300a4379825d158500a6594825915b1007634784630d5e1d7c46882570e4623244c680450d8e0f8cc3d987d0086167433c801d15b22f0c94f87071591007612b846304ba2bcc383978b15fd003e000801d0032003c03b401d82b2011403b802d003a00ca012d87b00861b1c3b488ff3156023401a80b100f90036004872f001a008c4c683e1012600a42ce85c100fe00ac031805d004a014c130887300da1afc1d7884500025a44037402580e201742858023004a13fc049872f00861b1c01788990b0a1efc02e806d088a21cc2168373234900be3488401075e01b2015c98d00ad00a61f0898d23b2602c35480572a661174348806300ba014c036876504c2175c21686b7306a47bc43c88d9117a12fc96d828d06d5003602a800c804b1174230804e8047016c012802317f500960038009131a2f946818025005602ec4809219008a2ecc00080292d222cba015c04517661c440008029963202dc4cf899b052d0096012871100022dda012d87b00862f9c1f186c731ce2634347875f017624245f484630b3e10043df8bf28047001c011802f0156009402d802900620f1c02d80870d1e00ac4af85af0b622fcc5f3855317c90096055802900b61e0c04383c7006e2fac387802512be00fc5f64037878e016c04380290b52257c018c001061500a60148031078e02aa018c0290776008c0ab830524ce24fc55a82df018d00a601480ab004600be017926705bd00be3c1807702a100a6000802300b61e0c0c280290346167401e895f005e00dc2b68090805f016ccf989130f7200bc35680310e222b44043839300c267344d240318102016a017c02f00b500a601499f312261ee4000805b2a922dda017c037017500a60c280232fbe01aa011cbb3078200c45d9805b004601345bb402380522f9c5d9859d00462fcc6678be5074e16c45f499050155008e02d86b3004500a6014802f0b3a16845f293e317d100be5d9805b0e3e1e24489835915c100a65d9805b0d72008e1b78ae0802b021c02483a900a1003e6818009801200340138047000d0036004807d001a1b14a488063001223dc003816900a65dbc000806e801b003c00a800d00121da40b480230e1200a44b585cd301602ac5a28a3f000d00a6011800902d2) (q (ReplayFast.packedGroup 3 0x14022800d010e01dc0018026801b011403b8051002a000e00b8002800b0014006807724ce006a002c005001e014a006c00f00aa010c0028045001a19e402980d10049003e0088055001d00460078005008a010c0318005008a003439783e10002001403783bd04c20b343588001073a5a44477981303a20bec17e804b0151003e143800b000b000400780050022004c9338005014d004e0198b28802301dc016400f8002001403b83690031001600780870ebe01144c680010022004c5c08bbb0e220c7c1758909120e240441088352432054c59b83e330f6302c2859817182a0014b218c1301422baa009c98d181d) (ReplayFast.packedGroup 1 0x1c00180010071000e000800d00121e0c03b800b341e026c0014001800a002401380870f06000403b8002801b00243c18064801300040028009014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39973 : (runProg 6 (evenMask 217) (s39973,get4 s39973 0) p39973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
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
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h78 h86 h91 h96 h100 h106 h110 h112 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s39973 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z7259 u11 11),(R u1 Z4 1)⟩,⟨Z899,Z4592,Z899,Z899⟩,⟨(R (R u32 Z1632 32) u64 64),Z5695,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2613,(R Z6749 u11 11),Z2613,Z2613⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3692,Z7425,(R (R u68 Z174 68) u100 100)⟩,⟨Z1100,(R Z4948 u120 120),Z1100,Z1100⟩,⟨Z1931,(R Z5865 u120 120),Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R Z6910 u11 11),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3873,Z7568,(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6193 u11 11),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z2942 121),(R (R Z7039 u11 11) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4228 u48 48) u112 112),Z7721,(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1474,(R (R Z5366 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2319,Z6471,Z2319,Z2319⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7173 u11 11),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,(R (R Z7288 u11 11) u110 110),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),(R (R Z4656 u48 48) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1743 106),Z5741,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,Z6794,Z2665,Z2665⟩⟩,⟨⟨Z228,Z3743,Z7455,Z228⟩,⟨Z1160,(R (R (R Z5038 u48 48) u112 112) u120 120),Z1160,Z1160⟩,⟨(R Z1971 u110 110),Z6018,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2784 117),Z6936,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4056,(R Z7642 u64 64),(R u91 Z529 91)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5201 u48 48) u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u121 Z2128 121),Z6270,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),(R Z7070 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z734,Z4268,(R Z7767 u64 64),Z734⟩,⟨(R u32 Z1504 32),(R (R Z5400 u48 48) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2413,Z6534,Z2413,Z2413⟩,⟨Z3261,(R Z7191 u11 11),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,Z7334,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4685,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u100 100),(R Z5813 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2689,Z6833,Z2689,Z2689⟩⟩,⟨⟨Z310,Z3789,Z7477,Z310⟩,⟨Z1181,(R Z5064 u86 86),Z1181,Z1181⟩,⟨Z2001,Z6078,Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z6973,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4116,(R Z7659 u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1388 91),(R Z5281 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2221,Z6342,Z2221,Z2221⟩,⟨(R Z3078 u64 64),(R Z7107 u74 74),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z750,Z4308,(R (R Z7829 u64 64) u110 110),Z750⟩,⟨(R u32 Z1557 32),Z5540,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2443,Z6630,Z2443,Z2443⟩,⟨Z3351,(R (R Z7211 u11 11) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,(R Z7384 u110 110),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z4907 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R (R Z5844 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),(R Z6883 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,Z7525,(R u4 Z340 4)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5131 u48 48) u86 86) u112 112),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2025,(R Z6134 u74 74),Z2025,Z2025⟩,⟨(R u57 Z2917 57),(R Z7008 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4164 u48 48) u86 86) u112 112),(R Z7686 u64 64),(R u78 Z634 78)⟩,⟨(R u91 Z1430 91),Z5305,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2250,Z6402,Z2250,Z2250⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7135 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1598 91),(R Z5583 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6714 u11 11),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3388,(R Z7236 u11 11),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R Z7266 u11 11),(R u1 Z10 1)⟩,⟨Z914,Z4598,Z914,Z914⟩,⟨(R u65 Z1692 65),(R Z5704 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R Z6755 u11 11),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z182 1),Z3725,Z7432,(R u1 Z182 1)⟩,⟨Z1130,Z4973,Z1130,Z1130⟩,⟨Z1939,(R Z5958 u74 74),Z1939,Z1939⟩,⟨(R u117 Z2752 117),(R Z6915 u11 11),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3877,(R Z7587 u64 64),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z5179 u86 86) u120 120),Z1302,Z1302⟩,⟨Z2083,(R Z6210 u11 11),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R (R Z7046 u11 11) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z708,(R Z4238 u120 120),Z7730,Z708⟩,⟨Z1479,Z5370,Z1479,Z1479⟩,⟨Z2336,(R Z6492 u64 64),Z2336,Z2336⟩,⟨(R Z3234 u64 64),(R Z7178 u11 11),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,(R (R Z7292 u11 11) u64 64),(R u65 Z28 65)⟩,⟨Z966,(R (R Z4662 u48 48) u112 112),Z966,Z966⟩,⟨(R Z1761 u100 100),Z5746,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2670,Z6812,Z2670,Z2670⟩⟩,⟨⟨(R Z254 u14 14),Z3750,(R Z7460 u64 64),(R Z254 u14 14)⟩,⟨Z1164,Z5042,Z1164,Z1164⟩,⟨(R Z1975 u110 110),(R Z6034 u11 11),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,Z6943,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z538 91),Z4080,Z7646,(R u91 Z538 91)⟩,⟨(R u91 Z1370 91),(R (R Z5228 u48 48) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6298,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7078 u74 74) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z738,(R (R Z4285 u48 48) u112 112),Z7784,Z738⟩,⟨(R u32 Z1511 32),(R Z5404 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2417,Z6545,Z2417,Z2417⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7195 u11 11),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,(R Z7342 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4695 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R (R Z5820 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2696,(R Z6847 u64 64),Z2696,Z2696⟩⟩,⟨⟨Z321,Z3800,(R Z7487 u64 64),Z321⟩,⟨(R u32 Z1187 32),(R Z5070 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2008,(R Z6098 u64 64),Z2008,Z2008⟩,⟨(R u117 Z2848 117),Z6979,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z612,(R Z4126 u86 86),(R Z7666 u64 64),Z612⟩,⟨(R u91 Z1392 91),(R (R Z5292 u48 48) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2225,Z6350,Z2225,Z2225⟩,⟨Z3086,(R (R Z7114 u74 74) u110 110),Z3086,Z3086⟩⟩,⟨⟨Z754,Z4388,(R Z7837 u110 110),Z754⟩,⟨Z1567,Z5557,Z1567,Z1567⟩,⟨Z2447,(R Z6650 u64 64),Z2447,Z2447⟩,⟨Z3357,(R Z7216 u11 11),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,Z7400,(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R Z4916 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),(R Z6889 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3835,Z7536,(R u4 Z347 4)⟩,⟨Z1235,(R Z5137 u86 86),Z1235,Z1235⟩,⟨Z2029,(R (R Z6154 u74 74) u110 110),Z2029,Z2029⟩,⟨(R u57 Z2922 57),(R Z7021 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z641,(R Z4172 u86 86),Z7695,Z641⟩,⟨Z1447,Z5331,Z1447,Z1447⟩,⟨(R Z2266 u42 42),Z6426,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7144 u64 64) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4491,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1608 32),(R (R Z5680 u48 48) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z6728,Z2581,Z2581⟩,⟨Z3415,(R Z7240 u11 11),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z7278 u11 11),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),(R (R Z4622 u48 48) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨Z2647,(R (R Z6763 u11 11) u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z207 65),Z3732,(R Z7440 u110 110),(R u65 Z207 65)⟩,⟨Z1143,Z4994,Z1143,Z1143⟩,⟨Z1949,Z5974,Z1949,Z1949⟩,⟨(R u53 Z2756 53),Z6923,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3881,(R Z7632 u64 64),(R u65 Z428 65)⟩,⟨Z1311,(R Z5186 u86 86),Z1311,Z1311⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6234,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R (R Z7050 u11 11) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z715,Z4248,(R Z7740 u64 64),Z715⟩,⟨Z1495,(R Z5386 u120 120),Z1495,Z1495⟩,⟨(R Z2346 u110 110),Z6509,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3243,(R Z7182 u11 11),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7299,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4668 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1788,Z1788⟩,⟨Z2674,Z6821,Z2674,Z2674⟩⟩,⟨⟨(R Z277 u86 86),Z3775,Z7465,(R Z277 u86 86)⟩,⟨Z1169,Z5046,Z1169,Z1169⟩,⟨Z1981,Z6050,Z1981,Z1981⟩,⟨(R u53 Z2810 53),(R Z6955 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4094 u48 48) u112 112),Z7650,(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),(R Z5254 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2191,Z6310,Z2191,Z2191⟩,⟨(R u121 Z3039 121),(R Z7084 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z742,Z4290,(R Z7795 u64 64),Z742⟩,⟨(R u78 Z1532 78),Z5417,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2421,Z6561,Z2421,Z2421⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7199 u11 11),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,(R Z7352 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4714 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),Z5826,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z6862 u64 64),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z328,Z3806,Z7504,Z328⟩,⟨(R u32 Z1196 32),(R Z5076 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2012,(R Z6110 u74 74),Z2012,Z2012⟩,⟨(R Z2880 u64 64),Z6990,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4134 u86 86),(R Z7674 u110 110),(R Z621 u14 14)⟩,⟨(R u32 Z1406 32),(R (R Z5296 u48 48) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨Z3097,(R Z7118 u74 74),Z3097,Z3097⟩⟩,⟨⟨Z758,(R (R Z4395 u48 48) u112 112),(R Z7847 u64 64),Z758⟩,⟨(R u91 Z1590 91),(R (R Z5567 u48 48) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2451 u112 112),Z6668,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3375,(R Z7228 u11 11),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,Z7409,(R u68 Z161 68)⟩,⟨(R Z1070 u86 86),Z4925,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1909 117),(R (R Z5852 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),(R Z6901 u11 11),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3858,(R Z7545 u64 64),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5145 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2042,(R (R Z6166 u64 64) u74 74),Z2042,Z2042⟩,⟨(R u57 Z2929 57),(R Z7030 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4179 u86 86),Z7703,(R u78 Z680 78)⟩,⟨Z1458,Z5337,Z1458,Z1458⟩,⟨Z2278,Z6450,Z2278,Z2278⟩,⟨(R Z3179 u64 64),(R (R Z7159 u74 74) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z859,Z4506,Z859,Z859⟩,⟨(R u32 Z1614 32),(R (R Z5687 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2599,(R Z6735 u74 74),Z2599,Z2599⟩,⟨Z3441,(R Z7246 u11 11),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7282 u11 11) u64 64),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R (R Z4651 u48 48) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1735,(R (R Z5735 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2659,Z6782,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3738,Z7447,(R u65 Z214 65)⟩,⟨Z1153,Z5024,Z1153,Z1153⟩,⟨Z1962,Z5989,Z1962,Z1962⟩,⟨(R u53 Z2760 53),(R Z6931 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3885,Z7637,(R (R Z462 u14 14) u42 42)⟩,⟨Z1325,Z5196,Z1325,Z1325⟩,⟨(R u121 Z2121 121),Z6250,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R Z7056 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z725,Z4260,Z7757,Z725⟩,⟨Z1499,Z5395,Z1499,Z1499⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6528,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3247,(R (R Z7187 u11 11) u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,Z7314,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z4678 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,Z5805,Z1803,Z1803⟩,⟨Z2679,Z6826,Z2679,Z2679⟩⟩,⟨⟨Z303,Z3783,Z7472,Z303⟩,⟨Z1177,Z5055,Z1177,Z1177⟩,⟨Z1992,Z6062,Z1992,Z1992⟩,⟨(R u53 Z2820 53),Z6965,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4106 u120 120),Z7655,(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),Z5263,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2215 u11 11),Z6328,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3072,(R Z7093 u74 74),Z3072,Z3072⟩⟩,⟨⟨Z746,(R Z4300 u120 120),(R Z7816 u64 64),Z746⟩,⟨(R (R Z1548 u86 86) u96 96),Z5534,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2439,Z6577,Z2439,Z2439⟩,⟨Z3331,(R Z7204 u11 11),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3632,Z7367,(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),Z4722,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R (R Z5840 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R Z6873 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z333,Z3826,Z7516,Z333⟩,⟨(R u32 Z1202 32),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2018,(R Z6122 u74 74),Z2018,Z2018⟩,⟨(R Z2884 u64 64),Z7002,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4160 u86 86),(R Z7681 u64 64),(R u78 Z629 78)⟩,⟨(R u91 Z1422 91),Z5300,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2239,Z6390,Z2239,Z2239⟩,⟨(R Z3101 u122 122),(R (R Z7127 u64 64) u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4408 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1594,(R (R Z5571 u48 48) u112 112),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6708 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,(R Z7232 u11 11),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3686,Z7421,(R u68 Z166 68)⟩,⟨Z1093,Z4936,Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z5856,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),(R Z6906 u11 11),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3862,(R Z7556 u64 64),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5164 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2055 u48 48),(R Z6178 u11 11),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2938 121),(R Z7035 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4200,(R Z7711 u64 64),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1470,Z5357,Z1470,Z1470⟩,⟨Z2299,Z6457,Z2299,Z2299⟩,⟨Z3199,(R (R Z7168 u74 74) u110 110),Z3199,Z3199⟩⟩,⟨⟨Z887,(R (R Z4528 u48 48) u112 112),Z887,Z887⟩,⟨(R u32 Z1623 32),(R (R Z5691 u48 48) u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2608 u122 122),(R Z6742 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3462,(R Z7254 u11 11),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R (R Z7261 u11 11) u110 110),(R u1 Z7 1)⟩,⟨Z905,(R (R Z4594 u48 48) u112 112),Z905,Z905⟩,⟨Z1659,Z5697,Z1659,Z1659⟩,⟨Z2623,(R Z6750 u11 11),Z2623,Z2623⟩⟩,⟨⟨Z175,Z3696,Z7428,Z175⟩,⟨Z1101,Z4949,Z1101,Z1101⟩,⟨Z1933,Z5867,Z1933,Z1933⟩,⟨(R u117 Z2749 117),(R Z6911 u11 11),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3874,Z7576,(R u68 Z379 68)⟩,⟨Z1288,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1288,Z1288⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6194 u11 11),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2943 121),(R (R Z7041 u11 11) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4229,(R Z7722 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1475,Z5367,Z1475,Z1475⟩,⟨Z2320,Z6486,Z2320,Z2320⟩,⟨Z3211,(R Z7174 u11 11),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3533,(R (R (R Z7289 u11 11) u64 64) u110 110),(R u65 Z25 65)⟩,⟨Z956,(R (R (R Z4658 u48 48) u112 112) u120 120),Z956,Z956⟩,⟨Z1744,(R Z5743 u120 120),Z1744,Z1744⟩,⟨Z2666,Z6800,Z2666,Z2666⟩⟩,⟨⟨(R Z249 u14 14),Z3745,(R Z7457 u110 110),(R Z249 u14 14)⟩,⟨Z1161,(R (R Z5039 u48 48) u112 112),Z1161,Z1161⟩,⟨(R Z1972 u110 110),Z6022,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2785 117),Z6937,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4060,Z7643,(R u91 Z531 91)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5202,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u106 Z2164 106),Z6286,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3026 121),(R Z7071 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z735,Z4272,(R Z7768 u64 64),Z735⟩,⟨Z1505,(R (R Z5401 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2414,Z6537,Z2414,Z2414⟩,⟨Z3263,(R Z7192 u11 11),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z7337,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1815 u100 100),(R (R Z5817 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2690,Z6837,Z2690,Z2690⟩⟩,⟨⟨Z315,Z3794,(R Z7478 u64 64),Z315⟩,⟨Z1182,(R (R (R Z5066 u48 48) u86 86) u112 112),Z1182,Z1182⟩,⟨Z2003,(R Z6086 u110 110),Z2003,Z2003⟩,⟨(R u117 Z2845 117),Z6974,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4122 u86 86),Z7661,(R u68 Z590 68)⟩,⟨(R u91 Z1389 91),Z5283,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z6344,Z2222,Z2222⟩,⟨Z3083,(R Z7108 u74 74),Z3083,Z3083⟩⟩,⟨⟨Z751,Z4310,(R Z7831 u64 64),Z751⟩,⟨(R u32 Z1561 32),(R (R Z5552 u48 48) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2444,Z6634,Z2444,Z2444⟩,⟨Z3352,(R Z7212 u11 11),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,(R Z7387 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R Z4910 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R (R Z5845 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),(R (R Z6884 u11 11) u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3831,Z7529,(R u4 Z341 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5134 u86 86) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2026,(R Z6142 u74 74),Z2026,Z2026⟩,⟨(R u57 Z2918 57),(R Z7015 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4165 u86 86),(R Z7687 u64 64),(R u78 Z635 78)⟩,⟨Z1435,(R Z5308 u120 120),Z1435,Z1435⟩,⟨Z2252,Z6409,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7136 u64 64) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4486 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1599,Z5585,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6716,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,(R (R Z7237 u11 11) u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R (R Z7271 u11 11) u64 64),(R u1 Z11 1)⟩,⟨(R Z915 u86 86),Z4599,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u65 Z1698 65),(R (R Z5718 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R Z6757 u11 11),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z186 1),Z3726,(R Z7433 u64 64),(R u1 Z186 1)⟩,⟨Z1132,(R Z4975 u120 120),Z1132,Z1132⟩,⟨Z1942,(R Z5962 u11 11),Z1942,Z1942⟩,⟨Z2753,(R (R Z6916 u11 11) u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z396 1),Z3878,(R Z7596 u64 64),(R u1 Z396 1)⟩,⟨Z1305,(R Z5182 u86 86),Z1305,Z1305⟩,⟨(R u57 Z2095 57),(R Z6226 u11 11),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R (R Z7047 u11 11) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z709,(R Z4240 u120 120),(R Z7731 u64 64),Z709⟩,⟨Z1481,Z5371,Z1481,Z1481⟩,⟨(R Z2342 u110 110),Z6493,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7179 u11 11),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7295,(R u65 Z29 65)⟩,⟨Z970,(R (R Z4664 u48 48) u112 112),Z970,Z970⟩,⟨Z1765,(R (R Z5789 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2671,Z6818,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z256 78),Z3754,Z7461,(R u78 Z256 78)⟩,⟨Z1165,(R Z5043 u120 120),Z1165,Z1165⟩,⟨(R Z1976 u110 110),Z6038,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2807 53),(R Z6945 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z541,Z4088,Z7647,Z541⟩,⟨(R u91 Z1372 91),(R Z5231 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z6302,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R u121 Z3036 121),(R Z7079 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z739,(R (R Z4286 u48 48) u112 112),Z7785,Z739⟩,⟨(R u32 Z1513 32),Z5410,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2418,Z6546,Z2418,Z2418⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7196 u11 11),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,Z7344,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4696 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R (R Z5821 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,Z6850,Z2701,Z2701⟩⟩,⟨⟨Z322,Z3801,(R Z7488 u64 64),Z322⟩,⟨(R u32 Z1190 32),(R Z5071 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2009,(R Z6100 u64 64),Z2009,Z2009⟩,⟨Z2866,Z6980,Z2866,Z2866⟩⟩,⟨⟨Z615,(R Z4127 u86 86),Z7667,Z615⟩,⟨(R u91 Z1393 91),(R (R Z5293 u48 48) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2228,Z6358,Z2228,Z2228⟩,⟨Z3088,(R Z7115 u74 74),Z3088,Z3088⟩⟩,⟨⟨Z755,Z4392,(R (R Z7839 u64 64) u110 110),Z755⟩,⟨Z1568,(R (R Z5559 u48 48) u112 112),Z1568,Z1568⟩,⟨(R Z2448 u112 112),Z6654,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3359,(R Z7225 u11 11),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,Z7401,(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R Z4917 u86 86) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R Z6893 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,Z7540,(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5141 u48 48) u86 86) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z6158 u74 74),Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z7024,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z644,(R (R Z4174 u86 86) u120 120),(R Z7696 u64 64),Z644⟩,⟨Z1448,(R (R Z5333 u48 48) u112 112),Z1448,Z1448⟩,⟨(R (R Z2268 u42 42) u48 48),Z6442,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7146 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4492,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1609 32),Z5681,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,(R Z6730 u64 64),Z2582,Z2582⟩,⟨Z3417,(R Z7242 u11 11),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R (R Z7279 u11 11) u110 110),(R u1 Z15 1)⟩,⟨Z940,(R (R Z4624 u48 48) u112 112),Z940,Z940⟩,⟨Z1718,(R (R Z5732 u48 48) u112 112),Z1718,Z1718⟩,⟨Z2648,Z6767,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7441,(R u65 Z208 65)⟩,⟨Z1146,(R (R Z4995 u48 48) u112 112),Z1146,Z1146⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u53 Z2757 53),Z6926,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3882,Z7633,(R u65 Z430 65)⟩,⟨Z1313,(R (R Z5188 u86 86) u120 120),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6238,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R (R Z7051 u11 11) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z719,Z4250,(R Z7747 u64 64),Z719⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨Z2347,Z6510,Z2347,Z2347⟩,⟨Z3244,(R (R Z7184 u11 11) u110 110),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7301,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z4669 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,(R (R Z5799 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2675,Z6822,Z2675,Z2675⟩⟩,⟨⟨Z281,Z3776,Z7466,Z281⟩,⟨Z1172,(R Z5047 u120 120),Z1172,Z1172⟩,⟨Z1982,Z6054,Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z6956,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4095 u48 48) u112 112),(R Z7651 u64 64),(R u4 Z561 4)⟩,⟨(R u91 Z1377 91),Z5255,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2194,Z6314,Z2194,Z2194⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7087 u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z743,Z4291,(R Z7802 u64 64),Z743⟩,⟨Z1533,(R (R Z5525 u48 48) u112 112),Z1533,Z1533⟩,⟨(R Z2423 u48 48),Z6562,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3317,(R Z7200 u11 11),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3618,Z7353,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4716 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R Z5834 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u100 100),(R Z6868 u64 64),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z329,Z3808,Z7506,Z329⟩,⟨(R u32 Z1197 32),(R Z5077 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,(R Z6112 u74 74),Z2013,Z2013⟩,⟨(R Z2881 u64 64),(R Z6991 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4136 u86 86),Z7675,(R u78 Z626 78)⟩,⟨(R u32 Z1407 32),(R (R Z5297 u48 48) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2236,Z6377,Z2236,Z2236⟩,⟨Z3098,(R Z7119 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z4396 u48 48) u112 112),(R (R Z7851 u64 64) u110 110),(R u32 Z764 32)⟩,⟨(R u91 Z1591 91),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2452 u112 112),(R Z6670 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3376,(R Z7229 u11 11),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3682,(R Z7410 u64 64),(R u68 Z162 68)⟩,⟨Z1087,(R (R Z4930 u48 48) u112 112),Z1087,Z1087⟩,⟨(R u117 Z1911 117),(R Z5853 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),(R Z6902 u11 11),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3859,Z7550,(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2046,(R (R Z6168 u64 64) u74 74),Z2046,Z2046⟩,⟨(R u121 Z2935 121),(R Z7031 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4182 u86 86),(R Z7704 u64 64),(R u78 Z681 78)⟩,⟨Z1461,Z5338,Z1461,Z1461⟩,⟨(R u106 Z2284 106),Z6453,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),(R Z7161 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z864,Z4520,Z864,Z864⟩,⟨(R u32 Z1617 32),(R (R Z5688 u48 48) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2602,(R Z6736 u74 74),Z2602,Z2602⟩,⟨Z3443,(R (R Z7247 u11 11) u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7285 u11 11),(R u65 Z21 65)⟩,⟨(R u91 Z945 91),(R (R Z4652 u48 48) u112 112),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1736 u42 42),(R (R Z5736 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2660,Z6784,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z218 65),Z3739,Z7450,(R u65 Z218 65)⟩,⟨Z1154,(R (R Z5029 u48 48) u112 112),Z1154,Z1154⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6933,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3886,(R Z7639 u110 110),(R Z464 u42 42)⟩,⟨(R Z1336 u122 122),Z5197,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2123 121),Z6253,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z7059 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z729,Z4265,(R Z7758 u64 64),Z729⟩,⟨Z1500,(R (R Z5397 u48 48) u112 112),Z1500,Z1500⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6530 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3258,(R Z7188 u11 11),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3586,(R Z7319 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4679 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z5807 u120 120),Z1805,Z1805⟩,⟨Z2680,Z6827,Z2680,Z2680⟩⟩,⟨⟨Z304,Z3784,(R Z7473 u64 64),Z304⟩,⟨Z1178,(R Z5057 u86 86),Z1178,Z1178⟩,⟨Z1995,Z6066,Z1995,Z1995⟩,⟨(R u53 Z2821 53),(R Z6970 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4108 u120 120),(R Z7656 u110 110),(R u68 Z577 68)⟩,⟨(R u91 Z1384 91),Z5266,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2216,Z6330,Z2216,Z2216⟩,⟨(R Z3073 u64 64),(R (R Z7094 u64 64) u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z747,Z4302,(R Z7822 u64 64),Z747⟩,⟨Z1553,(R (R Z5535 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2440,Z6578,Z2440,Z2440⟩,⟨Z3337,(R Z7205 u11 11),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3633,Z7368,(R u4 Z146 4)⟩,⟨(R u53 Z1030 53),Z4727,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,(R (R Z5841 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R Z6877 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3827,(R Z7518 u110 110),Z334⟩,⟨Z1205,(R Z5112 u86 86),Z1205,Z1205⟩,⟨Z2021,(R Z6126 u74 74),Z2021,Z2021⟩,⟨(R Z2885 u64 64),Z7003,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4161 u48 48) u86 86) u112 112),(R Z7683 u110 110),(R u78 Z631 78)⟩,⟨(R u91 Z1423 91),Z5301,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨(R Z3102 u122 122),(R Z7128 u74 74),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u78 Z786 78),Z4410,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1595,(R Z5573 u120 120),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3384,(R Z7233 u11 11),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3689,(R Z7422 u64 64),(R u68 Z168 68)⟩,⟨Z1097,Z4938,Z1097,Z1097⟩,⟨Z1919,(R Z5859 u120 120),Z1919,Z1919⟩,⟨(R u117 Z2744 117),(R Z6907 u11 11),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3864,(R Z7561 u110 110),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2056 u48 48),(R Z6182 u11 11),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2939 121),(R Z7036 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4210,Z7712,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1471,(R Z5359 u120 120),Z1471,Z1471⟩,⟨Z2310,Z6466,Z2310,Z2310⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R (R Z7169 u64 64) u74 74) u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z888,(R Z4538 u120 120),Z888,Z888⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5692 u48 48) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2609,(R Z6746 u74 74),Z2609,Z2609⟩,⟨Z3469,(R Z7255 u11 11),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7263 u11 11),(R u1 Z8 1)⟩,⟨(R Z911 u86 86),(R (R Z4596 u48 48) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u1 Z1663 1),(R Z5698 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z6752 u11 11),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R Z7430 u110 110),(R u1 Z176 1)⟩,⟨Z1102,Z4951,Z1102,Z1102⟩,⟨Z1935,Z5914,Z1935,Z1935⟩,⟨(R u117 Z2750 117),(R (R Z6913 u11 11) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z384,Z3875,(R Z7577 u64 64),Z384⟩,⟨Z1299,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1299,Z1299⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6198 u11 11),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2944 121),(R (R Z7042 u11 11) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z705,Z4231,(R Z7728 u110 110),Z705⟩,⟨Z1476,Z5368,Z1476,Z1476⟩,⟨Z2321,(R Z6489 u64 64),Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z7176 u11 11),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7290 u11 11),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1746 106),Z5744,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2667,Z6803,Z2667,Z2667⟩⟩,⟨⟨(R Z250 u14 14),Z3746,Z7458,(R Z250 u14 14)⟩,⟨Z1162,(R (R Z5040 u48 48) u112 112),Z1162,Z1162⟩,⟨Z1973,(R Z6028 u64 64),Z1973,Z1973⟩,⟨(R u117 Z2787 117),Z6938,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z532,Z4068,Z7644,Z532⟩,⟨(R u91 Z1368 91),Z5203,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6292 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u121 Z3027 121),(R Z7072 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z736,Z4278,Z7776,Z736⟩,⟨Z1507,(R (R Z5402 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2415,Z6541,Z2415,Z2415⟩,⟨Z3291,(R Z7193 u11 11),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R Z7339 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4687,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u100 100),(R (R Z5818 u48 48) u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2691,(R Z6838 u64 64),Z2691,Z2691⟩⟩,⟨⟨Z316,Z3795,(R Z7482 u64 64),Z316⟩,⟨(R u32 Z1184 32),(R Z5068 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2005,Z6090,Z2005,Z2005⟩,⟨(R u117 Z2846 117),Z6976,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4124 u86 86),(R Z7663 u110 110),(R u68 Z592 68)⟩,⟨(R u91 Z1390 91),(R (R Z5285 u48 48) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2223,(R Z6346 u64 64),Z2223,Z2223⟩,⟨Z3084,(R Z7109 u74 74),Z3084,Z3084⟩⟩,⟨⟨Z752,Z4374,(R Z7832 u64 64),Z752⟩,⟨(R u32 Z1562 32),(R Z5555 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2445,Z6642,Z2445,Z2445⟩,⟨Z3353,(R Z7213 u11 11),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,(R Z7397 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R Z4912 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),(R (R Z5846 u48 48) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),(R Z6886 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3832,(R Z7530 u64 64),(R u4 Z345 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5135 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2027,(R Z6145 u74 74),Z2027,Z2027⟩,⟨(R u57 Z2920 57),Z7016,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z637,(R Z4166 u86 86),Z7691,Z637⟩,⟨Z1436,(R Z5309 u120 120),Z1436,Z1436⟩,⟨(R (R Z2264 u42 42) u48 48),Z6422,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7139 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4488 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),(R (R Z5656 u48 48) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z3412,(R Z7238 u11 11),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z7275 u11 11),(R u1 Z12 1)⟩,⟨(R Z916 u86 86),(R Z4606 u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u65 Z1700 65),(R Z5721 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6758 u11 11),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z202 65),Z3727,Z7434,(R u65 Z202 65)⟩,⟨Z1135,Z4976,Z1135,Z1135⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨(R u53 Z2754 53),Z6917,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3879,Z7599,(R u65 Z424 65)⟩,⟨Z1308,(R (R Z5183 u86 86) u120 120),Z1308,Z1308⟩,⟨(R u57 Z2100 57),(R (R Z6230 u11 11) u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),(R (R Z7048 u11 11) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z713,Z4243,(R Z7732 u64 64),Z713⟩,⟨Z1485,(R (R Z5383 u48 48) u112 112),Z1485,Z1485⟩,⟨(R Z2344 u110 110),Z6494,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3237,(R Z7180 u11 11),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z7296,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4666 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R (R Z5796 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2672,Z6819,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z263 78),Z3756,Z7462,(R u78 Z263 78)⟩,⟨Z1166,Z5044,Z1166,Z1166⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,⟨(R u53 Z2808 53),Z6947,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,Z4092,(R Z7648 u110 110),Z546⟩,⟨(R u91 Z1373 91),Z5234,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z6306,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R u121 Z3037 121),(R Z7080 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z740,(R (R Z4287 u48 48) u112 112),(R Z7786 u64 64),Z740⟩,⟨(R u32 Z1515 32),Z5411,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2419,Z6549,Z2419,Z2419⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7197 u11 11),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3614,Z7347,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z4702,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,Z6854,Z2707,Z2707⟩⟩,⟨⟨Z323,Z3803,Z7502,Z323⟩,⟨(R u32 Z1191 32),(R Z5072 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,(R (R Z6102 u11 11) u74 74),Z2010,Z2010⟩,⟨Z2875,(R Z6981 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z618,(R Z4128 u86 86),Z7671,Z618⟩,⟨Z1394,(R (R (R Z5294 u48 48) u112 112) u120 120),Z1394,Z1394⟩,⟨Z2230,Z6361,Z2230,Z2230⟩,⟨Z3095,(R Z7116 u74 74),Z3095,Z3095⟩⟩,⟨⟨Z756,(R (R Z4393 u48 48) u112 112),(R Z7841 u64 64),Z756⟩,⟨Z1569,Z5564,Z1569,Z1569⟩,⟨(R Z2449 u112 112),Z6662,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3372,(R (R Z7226 u11 11) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,Z7405,(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z4920 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R (R Z5850 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),(R Z6895 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3841,Z7543,(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z5142 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2033,(R Z6162 u74 74),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z7025,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z645,(R (R Z4176 u86 86) u120 120),Z7698,Z645⟩,⟨Z1450,Z5334,Z1450,Z1450⟩,⟨(R u106 Z2271 106),(R Z6446 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7152 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4498 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1611 32),Z5682,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R (R Z6731 u11 11) u74 74),Z2585,Z2585⟩,⟨Z3418,(R (R Z7244 u11 11) u110 110),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R Z7280 u11 11),(R u1 Z17 1)⟩,⟨(R Z941 u27 27),(R Z4634 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1724,(R (R Z5733 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2649,Z6773,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3735,Z7442,(R u65 Z212 65)⟩,⟨Z1150,(R (R Z5005 u48 48) u112 112),Z1150,Z1150⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R Z6928 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3883,Z7634,(R u65 Z431 65)⟩,⟨Z1315,(R (R Z5189 u86 86) u120 120),Z1315,Z1315⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6242,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2999,(R (R (R Z7052 u11 11) u64 64) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z720,Z4252,Z7752,Z720⟩,⟨Z1497,(R (R Z5390 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2356,Z6512,Z2356,Z2356⟩,⟨Z3245,(R Z7185 u11 11),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7304,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z4670 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,(R (R Z5800 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2677,Z6823,Z2677,Z2677⟩⟩,⟨⟨Z301,Z3778,(R Z7467 u64 64),Z301⟩,⟨Z1174,Z5048,Z1174,Z1174⟩,⟨Z1984,Z6058,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R Z6958 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4096 u48 48) u112 112),Z7653,(R u4 Z563 4)⟩,⟨(R u91 Z1378 91),Z5257,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2210,Z6322,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7089 u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z744,Z4294,(R Z7807 u64 64),Z744⟩,⟨(R u78 Z1536 78),(R Z5528 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2425 u48 48),(R Z6565 u64 64),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3319,(R (R Z7201 u11 11) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,Z7356,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,(R Z4718 u120 120),Z1018,Z1018⟩,⟨(R u4 Z1836 4),(R (R Z5838 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z6870 u110 110),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨Z330,Z3809,Z7510,Z330⟩,⟨Z1198,(R (R (R Z5081 u48 48) u86 86) u112 112),Z1198,Z1198⟩,⟨Z2014,(R Z6114 u74 74),Z2014,Z2014⟩,⟨Z2882,Z6995,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z627 78),(R Z4144 u86 86),Z7676,(R u78 Z627 78)⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨Z2237,Z6378,Z2237,Z2237⟩,⟨(R Z3099 u122 122),(R Z7122 u74 74),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u32 Z766 32),Z4398,(R Z7852 u64 64),(R u32 Z766 32)⟩,⟨(R u91 Z1592 91),(R (R Z5569 u48 48) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6672 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3378,(R Z7230 u11 11),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3683,Z7412,(R u68 Z164 68)⟩,⟨Z1088,Z4931,Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z5854,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R Z6903 u11 11),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3860,(R Z7551 u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z5160 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2052 u48 48),(R Z6170 u11 11),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2936 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4184 u86 86),Z7706,(R u78 Z686 78)⟩,⟨Z1464,Z5339,Z1464,Z1464⟩,⟨(R (R Z2293 u100 100) u112 112),Z6454,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3182 u64 64),(R (R Z7162 u64 64) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z882,Z4524,Z882,Z882⟩,⟨(R u32 Z1618 32),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2605,(R Z6739 u74 74),Z2605,Z2605⟩,⟨Z3445,(R Z7248 u11 11),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R (R Z7286 u11 11) u64 64),(R u65 Z22 65)⟩,⟨(R u91 Z948 91),(R (R Z4654 u48 48) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1737 u42 42),(R (R Z5737 u48 48) u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2661,Z6787,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z219 65),Z3741,Z7451,(R u65 Z219 65)⟩,⟨Z1157,(R (R Z5036 u48 48) u112 112),Z1157,Z1157⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨(R u53 Z2762 53),Z6934,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z3903 u86 86),Z7640,(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5199,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u121 Z2125 121),Z6254,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),(R Z7062 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z732,Z4266,(R Z7762 u64 64),Z732⟩,⟨(R u32 Z1501 32),(R (R Z5398 u48 48) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2401,(R Z6532 u64 64),Z2401,Z2401⟩,⟨Z3259,(R Z7189 u11 11),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3587,Z7332,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z4680 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,Z5808,Z1808,Z1808⟩,⟨Z2683,(R Z6828 u64 64),Z2683,Z2683⟩⟩,⟨⟨Z306,Z3786,(R Z7475 u110 110),Z306⟩,⟨Z1179,(R Z5059 u86 86),Z1179,Z1179⟩,⟨Z1998,Z6074,Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z6971,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4112,Z7657,(R u68 Z580 68)⟩,⟨(R u91 Z1386 91),(R (R Z5278 u48 48) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2219,(R Z6334 u110 110),Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R (R Z7103 u74 74) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z748,Z4303,(R Z7826 u64 64),Z748⟩,⟨(R u32 Z1555 32),Z5536,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2441,Z6594,Z2441,Z2441⟩,⟨Z3339,(R Z7206 u11 11),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3635,(R Z7369 u64 64),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z4730,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R (R Z5842 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3828,Z7520,(R u4 Z335 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5113 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2023,(R Z6129 u74 74),Z2023,Z2023⟩,⟨(R u57 Z2914 57),Z7006,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4162 u48 48) u86 86) u112 112),(R (R Z7684 u64 64) u110 110),(R u78 Z632 78)⟩,⟨(R u91 Z1424 91),(R Z5303 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2241,(R Z6398 u64 64),Z2241,Z2241⟩,⟨(R Z3104 u122 122),(R Z7131 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4414,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u91 Z1596 91),Z5575,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R (R Z7234 u11 11) u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3690,Z7423,(R u68 Z169 68)⟩,⟨Z1098,(R (R Z4945 u48 48) u112 112),Z1098,Z1098⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨(R u117 Z2745 117),(R Z6908 u11 11),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3866,(R Z7566 u64 64),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2060,(R Z6186 u11 11),Z2060,Z2060⟩,⟨(R u121 Z2940 121),(R (R Z7037 u11 11) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z4226 u48 48) u112 112),(R Z7719 u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1472,Z5361,Z1472,Z1472⟩,⟨Z2316,Z6469,Z2316,Z2316⟩,⟨(R Z3206 u122 122),(R (R Z7171 u64 64) u74 74),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z890,(R Z4540 u120 120),Z890,Z890⟩,⟨(R (R u32 Z1629 32) u64 64),Z5693,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2610 u122 122),(R (R Z6747 u64 64) u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3470,(R (R Z7256 u11 11) u64 64),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R Z7264 u11 11) u64 64),(R u1 Z9 1)⟩,⟨(R Z913 u86 86),Z4597,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u65 Z1689 65),Z5699,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6753 u11 11),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z180 1),Z3721,Z7431,(R u1 Z180 1)⟩,⟨Z1129,(R (R Z4972 u48 48) u112 112),Z1129,Z1129⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R Z6914 u11 11),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z3876,Z7586,Z387⟩,⟨Z1300,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1300,Z1300⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6206 u11 11),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7043 u11 11) u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z707,Z4236,(R (R Z7729 u64 64) u110 110),Z707⟩,⟨Z1478,(R Z5369 u120 120),Z1478,Z1478⟩,⟨Z2334,(R Z6490 u64 64),Z2334,Z2334⟩,⟨(R Z3233 u64 64),(R Z7177 u11 11),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z7291 u11 11) u64 64),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1755 106),Z5745,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,(R Z6805 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z253 u14 14),Z3749,Z7459,(R Z253 u14 14)⟩,⟨Z1163,(R (R Z5041 u48 48) u112 112),Z1163,Z1163⟩,⟨(R Z1974 u110 110),(R Z6030 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6940,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z535 91),Z4076,Z7645,(R u91 Z535 91)⟩,⟨(R u91 Z1369 91),(R Z5204 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z6294,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨(R u121 Z3028 121),(R Z7076 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z737,Z4280,Z7779,Z737⟩,⟨Z1509,Z5403,Z1509,Z1509⟩,⟨Z2416,Z6542,Z2416,Z2416⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7194 u11 11),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7341,Z88⟩,⟨(R u68 Z1006 68),Z4690,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z6842,Z2694,Z2694⟩⟩,⟨⟨Z317,Z3799,(R (R Z7485 u64 64) u110 110),Z317⟩,⟨Z1186,(R (R Z5069 u86 86) u120 120),Z1186,Z1186⟩,⟨Z2007,Z6094,Z2007,Z2007⟩,⟨(R u117 Z2847 117),(R Z6978 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z599,(R Z4125 u86 86),Z7665,Z599⟩,⟨(R u91 Z1391 91),Z5290,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,(R Z6348 u64 64),Z2224,Z2224⟩,⟨Z3085,(R Z7112 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z753,Z4380,(R Z7836 u64 64),Z753⟩,⟨(R u32 Z1563 32),Z5556,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2446,Z6646,Z2446,Z2446⟩,⟨Z3355,(R Z7215 u11 11),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,Z7399,(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4914 u48 48) u86 86) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R Z6887 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,Z7533,(R u4 Z346 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5136 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2028,(R Z6146 u74 74),Z2028,Z2028⟩,⟨(R u57 Z2921 57),Z7019,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z639,(R Z4170 u86 86),Z7694,Z639⟩,⟨(R Z1446 u96 96),Z5329,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6425,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7143 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4490,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1607 32),(R (R Z5673 u48 48) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,Z6725,Z2576,Z2576⟩,⟨Z3413,(R Z7239 u11 11),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3496,(R (R Z7277 u11 11) u64 64),(R u1 Z13 1)⟩,⟨Z917,Z4614,Z917,Z917⟩,⟨Z1706,(R (R Z5725 u48 48) u112 112),Z1706,Z1706⟩,⟨Z2646,(R Z6762 u11 11),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z206 65),Z3729,Z7438,(R u65 Z206 65)⟩,⟨Z1137,Z4978,Z1137,Z1137⟩,⟨Z1948,Z5970,Z1948,Z1948⟩,⟨(R u53 Z2755 53),Z6920,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3880,(R Z7622 u64 64),(R u65 Z427 65)⟩,⟨Z1310,(R Z5184 u86 86),Z1310,Z1310⟩,⟨(R u57 Z2102 57),(R (R Z6232 u11 11) u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R (R (R Z7049 u11 11) u74 74) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z714,Z4246,Z7735,Z714⟩,⟨Z1487,Z5384,Z1487,Z1487⟩,⟨(R Z2345 u110 110),Z6498,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3242,(R Z7181 u11 11),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7298,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z4667 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R (R Z5797 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2673,Z6820,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z269 78),Z3763,(R Z7464 u110 110),(R u78 Z269 78)⟩,⟨Z1167,Z5045,Z1167,Z1167⟩,⟨Z1979,Z6046,Z1979,Z1979⟩,⟨(R u53 Z2809 53),Z6953,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4093 u48 48) u112 112),Z7649,(R u4 Z557 4)⟩,⟨(R u91 Z1374 91),(R (R Z5251 u48 48) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2189,Z6309,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7081 u64 64) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z741,(R (R Z4288 u48 48) u112 112),(R (R Z7793 u64 64) u110 110),Z741⟩,⟨Z1518,(R Z5414 u120 120),Z1518,Z1518⟩,⟨Z2420,(R Z6554 u110 110),Z2420,Z2420⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z7198 u11 11) u110 110),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3615,Z7351,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4704,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z5823,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6855 u64 64),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z327,Z3805,Z7503,Z327⟩,⟨(R u32 Z1193 32),(R Z5074 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2011,(R Z6106 u74 74),Z2011,Z2011⟩,⟨Z2878,Z6986,Z2878,Z2878⟩⟩,⟨⟨(R Z620 u14 14),(R Z4133 u86 86),(R Z7672 u64 64),(R Z620 u14 14)⟩,⟨(R u32 Z1405 32),(R (R Z5295 u48 48) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2233,Z6362,Z2233,Z2233⟩,⟨Z3096,(R (R Z7117 u64 64) u74 74),Z3096,Z3096⟩⟩,⟨⟨Z757,(R (R Z4394 u48 48) u112 112),(R Z7842 u64 64),Z757⟩,⟨Z1573,(R (R Z5566 u48 48) u112 112),Z1573,Z1573⟩,⟨(R Z2450 u112 112),Z6666,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3373,(R Z7227 u11 11),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R Z7407 u110 110),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z4923,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R (R Z5851 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3854,Z7544,(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z5143 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2040,(R Z6164 u74 74),Z2040,Z2040⟩,⟨(R u57 Z2928 57),(R Z7026 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z651,(R Z4178 u86 86),Z7699,Z651⟩,⟨Z1453,(R Z5336 u120 120),Z1453,Z1453⟩,⟨(R u106 Z2272 106),(R Z6448 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3158,(R (R Z7154 u74 74) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z854 65),(R Z4500 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1612 32),(R Z5683 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2598,(R Z6734 u74 74),Z2598,Z2598⟩,⟨Z3420,(R Z7245 u11 11),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7281 u11 11),(R u1 Z18 1)⟩,⟨(R Z942 u27 27),(R (R Z4650 u48 48) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1734 u42 42),(R (R (R Z5734 u48 48) u112 112) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,Z6781,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R Z7443 u64 64),(R u65 Z213 65)⟩,⟨Z1151,(R (R Z5022 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6929,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z436 u74 74),Z3884,Z7635,(R Z436 u74 74)⟩,⟨Z1319,(R Z5192 u86 86),Z1319,Z1319⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6246,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7053 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z721,Z4258,(R Z7753 u64 64),Z721⟩,⟨Z1498,Z5394,Z1498,Z1498⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6526,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3246,(R Z7186 u11 11),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7306 u64 64),Z35⟩,⟨(R u4 Z984 4),(R (R Z4672 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R (R Z5801 u48 48) u112 112),Z1802,Z1802⟩,⟨Z2678,(R Z6825 u110 110),Z2678,Z2678⟩⟩,⟨⟨Z302,Z3780,Z7468,Z302⟩,⟨Z1176,(R Z5053 u120 120),Z1176,Z1176⟩,⟨Z1986,Z6061,Z1986,Z1986⟩,⟨(R u53 Z2819 53),Z6964,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4104,Z7654,(R u4 Z564 4)⟩,⟨(R u91 Z1379 91),(R (R Z5261 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2212 u11 11),Z6326,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3052,(R (R Z7091 u74 74) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z745,(R Z4298 u120 120),(R (R Z7814 u64 64) u110 110),Z745⟩,⟨(R u78 Z1545 78),Z5533,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2438,(R Z6568 u64 64),Z2438,Z2438⟩,⟨Z3321,(R Z7203 u11 11),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,(R Z7361 u64 64),(R u4 Z144 4)⟩,⟨Z1023,(R Z4720 u120 120),Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6871,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨Z332,Z3823,(R Z7511 u64 64),Z332⟩,⟨(R u32 Z1200 32),(R Z5086 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2016,(R Z6118 u74 74),Z2016,Z2016⟩,⟨(R Z2883 u64 64),(R Z7000 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4154 u86 86),(R Z7677 u64 64),(R u78 Z628 78)⟩,⟨(R Z1418 u27 27),(R Z5299 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2238,(R Z6386 u110 110),Z2238,Z2238⟩,⟨(R Z3100 u122 122),(R Z7126 u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4406 u120 120),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1593,(R (R Z5570 u48 48) u112 112),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6700 u64 64) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,(R Z7231 u11 11),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3684,Z7417,(R u68 Z165 68)⟩,⟨Z1090,(R Z4933 u120 120),Z1090,Z1090⟩,⟨(R u117 Z1914 117),Z5855,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),(R Z6905 u11 11),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3861,Z7555,(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z5161 u86 86) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,(R Z6174 u11 11),Z2053,Z2053⟩,⟨(R u121 Z2937 121),Z7034,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4186 u86 86),Z7710,(R u78 Z692 78)⟩,⟨Z1469,(R (R Z5356 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2295,Z6456,Z2295,Z2295⟩,⟨Z3183,(R (R Z7166 u64 64) u74 74),Z3183,Z3183⟩⟩,⟨⟨Z885,(R (R Z4526 u48 48) u112 112),Z885,Z885⟩,⟨(R u32 Z1620 32),(R (R Z5690 u48 48) u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2607 u122 122),(R Z6741 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3446,(R Z7251 u11 11),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R (R Z7287 u11 11) u110 110),(R u65 Z23 65)⟩,⟨(R u91 Z952 91),(R (R Z4655 u48 48) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1738 u42 42),Z5740,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,(R Z6792 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z225,Z3742,(R Z7452 u64 64),Z225⟩,⟨Z1158,(R (R Z5037 u48 48) u112 112),Z1158,Z1158⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R u53 Z2763 53),Z6935,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4052 u86 86),Z7641,(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5200,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u121 Z2126 121),Z6266,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),(R (R Z7067 u64 64) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z733,Z4267,(R (R Z7765 u64 64) u110 110),Z733⟩,⟨(R u32 Z1502 32),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2412,Z6533,Z2412,Z2412⟩,⟨Z3260,(R Z7190 u11 11),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,Z7333,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4682,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u100 100),Z5809,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,Z6830,Z2684,Z2684⟩⟩,⟨⟨Z307,Z3787,Z7476,Z307⟩,⟨Z1180,(R Z5061 u86 86),Z1180,Z1180⟩,⟨Z2000,Z6077,Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z6972,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4114,Z7658,(R u68 Z581 68)⟩,⟨(R u91 Z1387 91),Z5280,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2220,Z6338,Z2220,Z2220⟩,⟨(R Z3075 u64 64),(R (R Z7106 u64 64) u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z749,Z4306,(R Z7827 u110 110),Z749⟩,⟨(R u32 Z1556 32),(R Z5538 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2442,(R Z6597 u64 64),Z2442,Z2442⟩,⟨Z3341,(R Z7209 u11 11),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,Z7371,(R u4 Z149 4)⟩,⟨(R u53 Z1033 53),(R Z4905 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1877 53),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2725 53),(R Z6882 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3829,Z7522,(R u4 Z339 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5114 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2024,(R Z6130 u74 74),Z2024,Z2024⟩,⟨(R u57 Z2916 57),Z7007,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4163 u48 48) u86 86) u112 112),Z7685,(R u78 Z633 78)⟩,⟨(R u91 Z1429 91),Z5304,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2242,(R Z6400 u64 64),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7132 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z811,Z4416,Z811,Z811⟩,⟨(R u91 Z1597 91),Z5576,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6713 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R Z7235 u11 11),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3691,Z7424,(R u68 Z171 68)⟩,⟨Z1099,Z4946,Z1099,Z1099⟩,⟨Z1928,Z5861,Z1928,Z1928⟩,⟨(R u117 Z2747 117),(R Z6909 u11 11),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3868,Z7567,(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5173 u48 48) u86 86) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6190 u11 11),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2941 121),(R (R Z7038 u11 11) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4227 u48 48) u112 112),Z7720,(R (R u78 Z702 78) u110 110)⟩,⟨Z1473,Z5362,Z1473,Z1473⟩,⟨Z2318,Z6470,Z2318,Z2318⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7172 u64 64) u74 74),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z892,Z4546,Z892,Z892⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5694 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2611 u122 122),(R Z6748 u11 11),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3471,(R Z7257 u11 11),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39973 ok39973)
