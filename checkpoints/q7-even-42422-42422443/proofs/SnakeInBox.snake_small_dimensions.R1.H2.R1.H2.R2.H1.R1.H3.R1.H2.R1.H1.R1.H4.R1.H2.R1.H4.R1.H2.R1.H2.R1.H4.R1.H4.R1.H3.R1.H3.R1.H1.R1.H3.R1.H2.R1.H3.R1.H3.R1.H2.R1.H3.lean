import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s40768 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522845) (lf 7969714098252183502870) (lf 90119)) (node (lf 8412526037914533249156) (lf 963882479369502796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497987) (lf 8412724199592309817390) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731139018789) (lf 9372081021903331885156) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3375445) (lf 108862389141536) (lf 1812045835)) (node (lf 15906349221) (lf 1026940570734198874) (lf 15906349221) (lf 15906349221)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 1022431475360464928) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 3219847) (lf 13960183888) (lf 5570207763)) (node (lf 1482805) (lf 927840484519739420) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 1008918473160163404) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919390896) (lf 78074720927756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404369013426299748362) (lf 927837189810274350) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16980091067) (lf 1135030259721961500) (lf 16980091067) (lf 16980091067)) (node (lf 14832853195) (lf 1026940568519524436) (lf 14832853195) (lf 14832853195)) (node (lf 1711436586065756268) (lf 120958896685070) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204363) (lf 3244337) (lf 846764701210902554) (lf 1204363)) (node (lf 3288670247) (lf 963883579015348302) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 7896044232040197341236) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 1022431474018287628) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42333143932939) (lf 3391835) (lf 7969849213937586257956) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 1035951068523839584) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139599) (lf 8486430117691059191866) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177957) (lf 124809335062566) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801155093) (lf 119855693643783) (lf 127556503011396) (lf 46732801155093)) (node (lf 101716973625493) (lf 1026922976333217820) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9371927886321861476428) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7674539165976971395084) (lf 2007251) (lf 2007251))) (node (node (lf 10805797007) (lf 1135002772669693998) (lf 10805797007) (lf 10805797007)) (node (lf 17114325167) (lf 8043591159733843034158) (lf 17114325167) (lf 17114325167)) (node (lf 15101288655) (lf 1135039055815114836) (lf 15101288655) (lf 15101288655)) (node (lf 140204511707326) (lf 6789095454835348815892) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 122887) (lf 3309887) (lf 114359544709146) (lf 122887)) (node (lf 15637749925) (lf 119855693643860) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 8855364995867386429492) (lf 1663051) (lf 1663051)) (node (lf 13282160193960348811304) (lf 1022401787740766228) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13892722831) (lf 3457381) (lf 127554489745446) (lf 13892722831)) (node (lf 8781505959783715651726) (lf 1080990361923141637) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893165199) (lf 8855401027962940342330) (lf 13893165199) (lf 13893165199)) (node (lf 7449927759) (lf 15235514556) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237139) (lf 5637373957) (lf 1237139) (lf 1237139)) (node (lf 104465954128038) (lf 963883575726948380) (lf 104465954128038) (lf 104465954128038)) (node (lf 14564384979) (lf 1144027563506171982) (lf 14564384979) (lf 14564384979)) (node (lf 2072821) (lf 7305703363693911605260) (lf 2072821) (lf 2072821))) (node (node (lf 1237135) (lf 1035926877187244037) (lf 1237135) (lf 1237135)) (node (lf 13624713411) (lf 918829987132964910) (lf 13624713411) (lf 13624713411)) (node (lf 2089175) (lf 8855473100950141190230) (lf 2089175) (lf 2089175)) (node (lf 3260681) (lf 7010501419716539875348) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3342663) (lf 96767761055776) (lf 1253511)) (node (lf 11745452171) (lf 981902372551442437) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 8265123228703135580212) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 1044959918186889238) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3375473) (lf 12617973816) (lf 5436088337)) (node (lf 1080961229026295952) (lf 1144052852877934716) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901350691461298454544) (lf 8855473085556978401338) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 124809335406672) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 126450682527749) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 981902372551442460) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691760790363645214744) (lf 8855446074954330406990) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 134155989614776) (lf 127552744914956) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 11208532131) (lf 981886982408585274) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 1026916379263664174) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101206689) (lf 9371981937213971415130) (lf 15101206689) (lf 15101206689)) (node (lf 3277077) (lf 7305766418486741418004) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 855787293360242710) (lf 286739)) (node (lf 10846892702916925472774) (lf 1008918475643289676) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023109831) (lf 9371954891426951331886) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 9372081028500401651824) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2885804043) (lf 3490133) (lf 127554087092256) (lf 2885804043)) (node (lf 1062946280492531852) (lf 1080983764853276677) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 130306960662733) (lf 8043699252721969889338) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859755) (lf 1044959918857977888) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 3441021) (lf 7674728344649111994430) (lf 12013707411)) (node (lf 31339638464533) (lf 1008905279020367900) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906933904) (lf 1135019264605585484) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958563) (lf 846758103201513484) (lf 958563) (lf 958563))) (node (node (lf 14698111115) (lf 963865983540641799) (lf 14698111115) (lf 14698111115)) (node (lf 4228341807) (lf 1135032458745249820) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 1144034160575987796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703836) (lf 7305793436785970806798) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597587) (lf 3473717) (lf 87971265249306) (lf 1597587)) (node (lf 3825541157) (lf 981897977524863054) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 8855274923874838855732) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1044959917515800588) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 107763145932836) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 1135030259721961477) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758518798) (lf 963872580610719802) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980484325) (lf 1022418282294476848) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840614172431630340) (lf 95666437472284) (lf 14765572166) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1144016568389681180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 9371954907919625748556) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 6493974566855176880140) (lf 2056371) (lf 2056371))) (node (node (lf 12819112087) (lf 918833288956182580) (lf 12819112087) (lf 12819112087)) (node (lf 4228325409) (lf 7527109347266800336942) (lf 4228325409) (lf 4228325409)) (node (lf 17114603735) (lf 8412697199984778100822) (lf 17114603735) (lf 17114603735)) (node (lf 3227907) (lf 990876590349172756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3440961) (lf 6493992592248802672672) (lf 1171591)) (node (lf 1400875) (lf 125353251864660) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 1008905279020630068) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 124809334915092) (lf 16175145191) (lf 16175145191))) (node (node (lf 113811198697611) (lf 3424615) (lf 12617908272) (lf 113811198697611)) (node (lf 3288719401) (lf 1135033558256893957) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 8412697184591615311930) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 2056380) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 117653515763717) (lf 1677910037) (lf 1677910037)) (node (lf 104465551376534) (lf 1035941170838618140) (lf 104465551376534) (lf 104465551376534)) (node (lf 14430134471) (lf 8486466157483194499150) (lf 14430134471) (lf 14430134471)) (node (lf 16980549813) (lf 101164465455116) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 1135006071204577332) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9371864819434403758126) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 9372026971011221946454) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 8560027921910960783380) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3457357) (lf 101165807632416) (lf 1253509)) (node (lf 12685025451) (lf 1026938371710943318) (lf 12685025451) (lf 12685025451)) (node (lf 44535388921925) (lf 9298140896832749518900) (lf 44535388921925) (lf 44535388921925)) (node (lf 909387) (lf 124807187480602) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3482023) (lf 107764488110136) (lf 11879456911)) (node (lf 3557187603) (lf 927837185984806940) (lf 3557187603) (lf 3557187603)) (node (lf 114912858316945) (lf 9372026955618059157562) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992432) (lf 16846028880) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877013) (lf 131950455947292) (lf 14563877013) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 1080981565829988380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564384969) (lf 8855473096552094679118) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 81373390077966) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 1008908580172857402) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1144009971320127534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 8486529217773582450784) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 104463537258516) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 7674701301061115166742) (lf 1138821)) (node (lf 11745435815) (lf 1035940073407561804) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093574) (lf 8855473078959908634670) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229124) (lf 1022401787203895308) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476770955) (lf 3473751) (lf 91270471270436) (lf 11476770955)) (node (lf 1433647) (lf 1135026961925505114) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 8855355991966666555450) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 1022413883442593828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 3359103) (lf 114361960628286) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 1135006070465789980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6107603027) (lf 8412679180088710447180) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 990873291277369356) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 1008901982968873006) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432213954964701230) (lf 1144040757645852700) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 139103322218701) (lf 1135030259721961556) (lf 139103322218701) (lf 139103322218701)) (node (lf 9335178535360133824700) (lf 118756785979406) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 106501) (lf 3211577) (lf 96767358402586) (lf 106501)) (node (lf 7046897705) (lf 1135020364721520718) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 7896125296833490157620) (lf 15638012103) (lf 15638012103)) (node (lf 1071984270166999206) (lf 1022405085873045518) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918813498284261508) (lf 3440993) (lf 12617826342) (lf 918813498284261508)) (node (lf 131403519221927) (lf 1144037459580928096) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 1035930175722389562) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072813) (lf 138003474677808) (lf 2072813) (lf 2072813))) (node (node (lf 98966046916740) (lf 98964972404764) (lf 127557308317776) (lf 98966046916740)) (node (lf 12416606375) (lf 981896874993221660) (lf 12416606375) (lf 12416606375)) (node (lf 102762974708232082422267924) (lf 9372026965513663807564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1126034062429536434) (lf 990879888347234316) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1564833) (lf 981883683739484212) (lf 1564833) (lf 1564833)) (node (lf 175926021652528) (lf 8043618181331607306286) (lf 175926021652528) (lf 175926021652528)) (node (lf 2089185) (lf 9371927891819419615318) (lf 2089185) (lf 2089185)) (node (lf 3326211) (lf 846764700808249364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139271) (lf 3547567) (lf 90170691190816) (lf 139271)) (node (lf 3959775267) (lf 131948912214021) (lf 3959775267) (lf 3959775267)) (node (lf 99739700883462732043010058) (lf 1135006070466052148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145189) (lf 16845537300) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140973581) (lf 3228009) (lf 7305793455477668479024) (lf 1140973581)) (node (lf 7583703057) (lf 1144040758115811430) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 9371927876426256826426) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1022425980218163268) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797333) (lf 119855827861532) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423310975000) (lf 117653516222492) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777753) (lf 8265123242996786741326) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 12617613324) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830169) (lf 918836587491065914) (lf 6509830169) (lf 6509830169)) (node (lf 55531042021443) (lf 8265069182209072152622) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556703776) (lf 8855446081551400173658) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162383) (lf 96766955749396) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384593) (lf 3408207) (lf 12617777184) (lf 1384593)) (node (lf 12684976269) (lf 1135024762768031830) (lf 12684976269) (lf 12684976269)) (node (lf 12248998395249496195084) (lf 8855446060660679245876) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 614443) (lf 16845586458) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3391859) (lf 882809993186279486) (lf 14026940557)) (node (lf 12550840499) (lf 1008901980485435420) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595473) (lf 8043708269816829296716) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 1859804) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161576596) (lf 139646903238684) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 1026940568519524380) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 9372026966613175435342) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 7231844330904412749838) (lf 2089211) (lf 2089211))) (node (node (lf 10773132748219717271556) (lf 1080966174076698682) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 8855473106447699329120) (lf 843875) (lf 843875)) (node (lf 3195163) (lf 114359142055956) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 118757322850326) (lf 1138823)) (node (lf 15503581351) (lf 1144026464464650316) (lf 15503581351) (lf 15503581351)) (node (lf 5436416071) (lf 9372026949020989390894) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1022413881831981068) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3227993) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 34637904994319) (lf 1144034161180262490) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 7896134307331279798330) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 1044959919126413348) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 3473791) (lf 990906280384790596) (lf 1220629)) (node (lf 101716973740197) (lf 102260219002908) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586627) (lf 9371909871923351961676) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 6493947545257412608012) (lf 679987) (lf 679987))) (node (node (lf 1279039888305635340) (lf 1035923580733145134) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 6862999539014284247086) (lf 12819325103) (lf 12819325103)) (node (lf 1135030266232520908) (lf 1144039658134208596) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1720444884832141374) (lf 6789077440436839301140) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1155205) (lf 3440955) (lf 972880883940524058) (lf 1155205)) (node (lf 12416524455) (lf 117653516222469) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 927840484922605620) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 124809334865934) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593089371192508422) (lf 3539297) (lf 108862791794726) (lf 9961593089371192508422)) (node (lf 131403384938639) (lf 1080989263820882020) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 8043744288718243676218) (lf 16040730831) (lf 16040730831)) (node (lf 8523751535) (lf 15235219512) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777027746147745798) (lf 112159112134684) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 1080976068271767580) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 1008919572671791182) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 7674584201973245181964) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819062927) (lf 1008905279020367879) (lf 12819062927) (lf 12819062927)) (node (lf 1597507) (lf 8855274920576303972398) (lf 1597507) (lf 1597507)) (node (lf 17114554575) (lf 9298167937122211463254) (lf 17114554575) (lf 17114554575)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598057) (lf 3162439) (lf 7231916398394055458848) (lf 598057)) (node (lf 1532075) (lf 138547525812308) (lf 1532075) (lf 1532075)) (node (lf 13758980235) (lf 8486466143189543338036) (lf 13758980235) (lf 13758980235)) (node (lf 16175145129) (lf 1022408384944848918) (lf 16175145129) (lf 16175145129))) (node (node (lf 2214731789) (lf 3457387) (lf 114361021104176) (lf 2214731789)) (node (lf 16174686383) (lf 1144046255673950320) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418129) (lf 9298167921729048674362) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 1044959921408114758) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972959257) (lf 123154362794012) (lf 5972959257) (lf 5972959257)) (node (lf 1515673) (lf 126450682986524) (lf 1515673) (lf 1515673)) (node (lf 53332287348761) (lf 9298140911126400680014) (lf 53332287348761) (lf 53332287348761)) (node (lf 15638143161) (lf 108861046964236) (lf 15638143161) (lf 15638143161))) (node (node (lf 15100813457) (lf 102263641767994) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 9371873826633658515502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 9298185953719744233562) (lf 15101305041) (lf 15101305041)) (node (lf 3293455) (lf 120958896734228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646761) (lf 3178833) (lf 7305793446681575456800) (lf 1646761)) (node (lf 12685025421) (lf 1144031961552699399) (lf 12685025421) (lf 12685025421)) (node (lf 12249124497688531337228) (lf 8855473082258443518004) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056429) (lf 124807187529760) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252850316) (lf 3539315) (lf 12752224318) (lf 7674638256168252850316)) (node (lf 1466531) (lf 1135002771930857500) (lf 1466531) (lf 1466531)) (node (lf 123709085556881) (lf 9298086866831360507980) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 5903597691702104670220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 810743599498428462) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 1144034160575987740) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558312547386998810) (lf 1080981565829988436) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1711436586065756268) (lf 91268994875406) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 125906229436579) (lf 1144016568860000314) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 8486484154289517969454) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 9372026976508780085344) (lf 1859747) (lf 1859747)) (node (lf 3391773) (lf 127553281785876) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155659) (lf 3178785) (lf 87970996813846) (lf 155659)) (node (lf 1368103) (lf 963882479503720524) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8486511175887282241582) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 9298240003512342544486) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 2885787659) (lf 3391829) (lf 114359947362336) (lf 2885787659)) (node (lf 15906152589) (lf 1035947767908483077) (lf 15906152589) (lf 15906152589)) (node (lf 121509793849485) (lf 7600977394952135344186) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 1022435873407041568) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3375485) (lf 14497054808) (lf 1812127763)) (node (lf 31339638579237) (lf 98961684070428) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 1026932871938080844) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367650955440) (lf 5903624713299868942348) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12550627475) (lf 95666437783598) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 1144037459110920220) (lf 16980091061) (lf 16980091061)) (node (lf 14832853147) (lf 1035947767908483156) (lf 14832853147) (lf 14832853147)) (node (lf 208915598835820) (lf 12617629710) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1335435) (lf 3309873) (lf 7010483408616565243930) (lf 1335435)) (node (lf 3825541159) (lf 981897974504865797) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 8043618184630142189620) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1022435872064864268) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42333143965709) (lf 3440987) (lf 104464611000356) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 1035951068658057312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 8855364999165921312826) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 1044959919260631078) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801187861) (lf 126452897726469) (lf 8560226107782356140102) (lf 46732801187861)) (node (lf 134702591025301) (lf 1035930175722176540) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569923) (lf 8412724216084984234060) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 990876589812301836) (lf 2007219) (lf 2007219))) (node (node (lf 12819112091) (lf 1144009971790233646) (lf 12819112091) (lf 12819112091)) (node (lf 2089151) (lf 8264952088618760306734) (lf 2089151) (lf 2089151)) (node (lf 17114603739) (lf 1144046255204073556) (lf 17114603739) (lf 17114603739)) (node (lf 3162371) (lf 846761402273316884) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3350935) (lf 118757591285786) (lf 188423)) (node (lf 12416589993) (lf 119852807913479) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 9371873829932193398836) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960214593576) (lf 1022405086275698708) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113811198713999) (lf 3506533) (lf 7674674293757002055728) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1080990363332509798) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 9298122885732774887482) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 16846127292) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 8926167068) (lf 14429642899) (lf 14429642899)) (node (lf 104465954128022) (lf 981897974504865820) (lf 104465954128022) (lf 104465954128022)) (node (lf 14564384967) (lf 8043744299713359953998) (lf 14564384967) (lf 14564384967)) (node (lf 2007269) (lf 7674638245168773726220) (lf 2007269) (lf 2007269))) (node (node (lf 1564823) (lf 1035926879268028468) (lf 1564823) (lf 1564823)) (node (lf 14161584323) (lf 7896125293534955274286) (lf 14161584323) (lf 14161584323)) (node (lf 2089167) (lf 9298194958719975735382) (lf 2089167) (lf 2089167)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3244363) (lf 846777895753285664) (lf 1384583)) (node (lf 12550758563) (lf 981902375437156438) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 8412697181293080428596) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 15234940950) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3408241) (lf 7231979461982978293816) (lf 5436219409)) (node (lf 1466419) (lf 810743593928343580) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 9298194943326812946490) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722695761) (lf 13959454800) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877015) (lf 126452763508764) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909034) (lf 1008923970718318620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210438467608) (lf 9298167932724164952142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15571026104) (lf 6051198666989325418510) (lf 15571026104) (lf 15571026104))) (node (node (lf 11476967587) (lf 1008908577555300357) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1035923578652622894) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961617) (lf 9298239996915272777818) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326229) (lf 7674701299961603538964) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 882808891124514838) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1008918475777507404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 8855464071760653877294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678058756990325784612) (lf 1022395190134030348) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5033287691) (lf 3359063) (lf 7010510435711887654948) (lf 5033287691)) (node (lf 1062952877965000844) (lf 1080983766262743130) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 121510062301325) (lf 8265060181606887161914) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 15235022880) (lf 2056395) (lf 2056395))) (node (node (lf 14161191059) (lf 3473789) (lf 7969876249829001691198) (lf 14161191059)) (node (lf 64325255864341) (lf 1026919677798285340) (lf 64325255864341) (lf 64325255864341)) (node (lf 8855446076609772716176) (lf 1144026463994544204) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 7010429357724455305228) (lf 958547) (lf 958547))) (node (node (lf 14698373275) (lf 963865986829303854) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 1144039658134208540) (lf 8523341883) (lf 8523341883)) (node (lf 123709890977997) (lf 1026943867054456916) (lf 123709890977997) (lf 123709890977997)) (node (lf 1139548161054703804) (lf 107761669537806) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597603) (lf 3506485) (lf 91269800181786) (lf 1597603)) (node (lf 7046766629) (lf 1008919575289135182) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 15234859020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797112474236461060) (lf 3318163) (lf 8560262117887677497380) (lf 9887797112474236461060)) (node (lf 97318524510351) (lf 1135030260326170720) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 981886979388637242) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676941) (lf 936845486160740400) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 95660598853639) (lf 127556637229126) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 927853678659469340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 8486529206778466173004) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 846764700271378444) (lf 1859795) (lf 1859795))) (node (node (lf 1319063) (lf 927840488210939956) (lf 1319063) (lf 1319063)) (node (lf 4228259873) (lf 7600896323561772761134) (lf 4228259873) (lf 4228259873)) (node (lf 1843415) (lf 8486484176279750525014) (lf 1843415) (lf 1843415)) (node (lf 3252619) (lf 84672327663636) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 3473729) (lf 6789140497428692369440) (lf 1237127)) (node (lf 3154468899) (lf 125353386082388) (lf 3154468899) (lf 3154468899)) (node (lf 6107553867) (lf 1026919677798547508) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404873) (lf 138003474448404) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892968591) (lf 3457383) (lf 7231979457584931782704) (lf 13892968591)) (node (lf 62125695688745) (lf 1135033558861054054) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 8486484160886587736122) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1044959920871243838) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 117653515763719) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1080977167783411740) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 8855401038958056620110) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 936852085981970444) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830105) (lf 1144013269854748677) (lf 2214830105) (lf 2214830105)) (node (lf 8338874188302428700867) (lf 927837186387722286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556769360) (lf 9372081014206750490710) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244301) (lf 90169885884436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3490125) (lf 972880884343177248) (lf 1384581)) (node (lf 11879669901) (lf 1035945568885194757) (lf 11879669901) (lf 11879669901)) (node (lf 42336231399437) (lf 9371927873127721943092) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 124809334964250) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3506545) (lf 114361557975096) (lf 14026940559)) (node (lf 3959840803) (lf 95663149137948) (lf 3959840803) (lf 3959840803)) (node (lf 132505178595529) (lf 9372080998813587701818) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225344864161882050265136) (lf 124809335472216) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416458905) (lf 138547391594524) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1135024762163740700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 9298194954321929224270) (lf 14564384921) (lf 14564384921)) (node (lf 1007707) (lf 82472901722126) (lf 1007707) (lf 1007707))) (node (node (lf 1351717) (lf 1026922978548154426) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 8043744282121173909550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013430876934635680) (lf 8855464099248444571744) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277079) (lf 107762072190996) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 104463671476246) (lf 1204357)) (node (lf 15503532199) (lf 1080976069681348684) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 9298194936729743179822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 1022405085738827788) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624254603) (lf 3490135) (lf 7231916400593078714404) (lf 13624254603)) (node (lf 34637904994347) (lf 1144034160575987717) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132676) (lf 9298077849736501100602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1022424878559035428) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3383707) (lf 118760007204926) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 1144013269854748700) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704933443) (lf 8486466156383682871372) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 81373255860236) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 1008901983103090734) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 1135039055815114780) (lf 12819325103) (lf 12819325103)) (node (lf 1135030266232520908) (lf 1144037459110920276) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089087) (lf 14765113358) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3309881) (lf 846777895350632474) (lf 172037)) (node (lf 89464347826477860678582308) (lf 1135020364855738446) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027399365) (lf 8043699249423435006004) (lf 14027399365) (lf 14027399365)) (node (lf 1071983720075411622) (lf 1022413881966198798) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1171471) (lf 3473761) (lf 7231979452087373643814) (lf 1171471)) (node (lf 105015240155279) (lf 1144037459110920199) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448519) (lf 1080966172667183162) (lf 14027448519) (lf 14027448519)) (node (lf 1941709) (lf 15235153968) (lf 1941709) (lf 1941709))) (node (node (lf 98966248267908) (lf 98965106622492) (lf 14765719640) (lf 98966248267908)) (node (lf 12416606359) (lf 1008918473160097820) (lf 12416606359) (lf 12416606359)) (node (lf 12544308434414017740820) (lf 9372081008709192351820) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 87970325725196) (lf 2007157) (lf 2007157))) (node (node (lf 10403111055) (lf 981883683873701940) (lf 10403111055) (lf 10403111055)) (node (lf 175926021652512) (lf 8264979110216524578862) (lf 175926021652512) (lf 175926021652512)) (node (lf 14698602703) (lf 8412724221582542372950) (lf 14698602703) (lf 14698602703)) (node (lf 3416479) (lf 7010483405318030360596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204817) (lf 3195205) (lf 91270202834976) (lf 204817)) (node (lf 3959775243) (lf 131950321729620) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 1144013269855010868) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 1022401787874983958) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731791) (lf 3309929) (lf 7674728336952530599984) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 1144040758250029158) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 8412724206189379584058) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 15235317828) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 123151744991237) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 119852807913500) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 8412697195586731589710) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 7231979437793722482700) (lf 16443580633) (lf 16443580633))) (node (node (lf 6509830161) (lf 927843786745823290) (lf 6509830161) (lf 6509830161)) (node (lf 46734412161093) (lf 8486430111093989425198) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401054597152) (lf 9298167939321234718810) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211535) (lf 101165002326036) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646737) (lf 3440975) (lf 7231979448788838760480) (lf 1646737)) (node (lf 12685025445) (lf 1135024762902249558) (lf 12685025445) (lf 12685025445)) (node (lf 100344827885064449117683724) (lf 9298167918430513791028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176133264657432618) (lf 1022407286104293408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3424627) (lf 936853188714823742) (lf 11879587985)) (node (lf 12148170915) (lf 1026916379263352860) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556937) (lf 8265069198701746569292) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 2056412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 139646432673799) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1035947767908483100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 9372081009808703979598) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 7674566188674247294990) (lf 2056411) (lf 2056411))) (node (node (lf 10773348921001831055364) (lf 1080966174210916410) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 9298122879135705120814) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876195) (lf 9298194964217533874272) (lf 1876195) (lf 1876195)) (node (lf 3244315) (lf 990910675210141716) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 14765178902) (lf 1204359)) (node (lf 8486285992611741450374) (lf 113258623828046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9372080992216517935150) (lf 5973286983) (lf 5973286983)) (node (lf 65427989127239) (lf 124807187365900) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 13624369291) (lf 3277145) (lf 12617809956) (lf 13624369291)) (node (lf 25841409253391) (lf 1026943869269082208) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 8043708259921224646714) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 15235055652) (lf 8389501029) (lf 8389501029))) (node (node (lf 29139004465171) (lf 3506559) (lf 8560226106682844512324) (lf 29139004465171)) (node (lf 101716973740181) (lf 963872580610506780) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586579) (lf 8486484170782192386124) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 6789095450437302304780) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1279038238836817932) (lf 1035923580867362862) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 7600869301964008489006) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553297944780) (lf 1080990361923141716) (lf 138553297944780) (lf 138553297944780)) (node (lf 1720444884832075838) (lf 7969669061156398088212) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1220741) (lf 3473723) (lf 120958896783386) (lf 1220741)) (node (lf 15637749927) (lf 117656670355540) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 7896134304032744914996) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498665) (lf 15234875406) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 114360350015526) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 1135032459349426276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448463) (lf 8265105217603160948794) (lf 14027448463) (lf 14027448463)) (node (lf 7584211023) (lf 16845832248) (lf 7584211023) (lf 7584211023))) (node (node (lf 1252047977019793414) (lf 112159246352412) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819259559) (lf 1135019264605519900) (lf 12819259559) (lf 12819259559)) (node (lf 12618104419557713788998) (lf 1035941170838667342) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564565) (lf 90169349013516) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269903) (lf 1008905281637974068) (lf 1269903) (lf 1269903)) (node (lf 4765294659) (lf 9297996778346138517550) (lf 4765294659) (lf 4765294659)) (node (lf 1794255) (lf 9371954913417183887446) (lf 1794255) (lf 1794255)) (node (lf 3178761) (lf 990879888884105236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 3227975) (lf 7305703374689027883040) (lf 79791760605869320014184452)) (node (lf 1400971) (lf 139646433132549) (lf 1400971) (lf 1400971)) (node (lf 13893198019) (lf 8855401024664405458996) (lf 13893198019) (lf 13893198019)) (node (lf 8855486620552901755048) (lf 1022418280549646358) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473613) (lf 3506539) (lf 118759067680816) (lf 3288473613)) (node (lf 132503030849681) (lf 1144046255204073479) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192777) (lf 9371954898024021098554) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 15235334214) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 125353251864604) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 131948912214044) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332425) (lf 9371927887421373104206) (lf 53332287332425) (lf 53332287332425)) (node (lf 16376463576) (lf 114358605185036) (lf 16376463576) (lf 16376463576))) (node (node (lf 123156108083344) (lf 963872583764852794) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 963865983540953134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304993) (lf 9371972930014716657754) (lf 15101304993) (lf 15101304993)) (node (lf 3326223) (lf 1044938477575929876) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7379454317793767374980) (lf 3244369) (lf 7674728328156437577760) (lf 7379454317793767374980)) (node (lf 15906349233) (lf 1144031962157006934) (lf 15906349233) (lf 15906349233)) (node (lf 121510062301387) (lf 9371981916323250487348) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941707) (lf 1022421579755667488) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3252619) (lf 13154877508) (lf 1204243)) (node (lf 1466515) (lf 1144009971319816220) (lf 1466515) (lf 1466515)) (node (lf 132505178579089) (lf 9371873843126332932172) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 6493893502061884063756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 50031738707979) (lf 837765197128482862) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 1026943867054456860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 1135024762163740756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 7674638246268285353998) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12148088997) (lf 1144016568994218042) (lf 12148088997) (lf 12148088997)) (node (lf 98530627489893313900199942) (lf 8855419035764380090414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 84672461881366) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286731) (lf 3211553) (lf 96767089967126) (lf 286731)) (node (lf 56628003282983) (lf 981896877879017548) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007486173379) (lf 8855446057362144362542) (lf 127007486173379) (lf 127007486173379)) (node (lf 64328208785445) (lf 9372026979807314968678) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5033271307) (lf 3424597) (lf 118757993938976) (lf 5033271307)) (node (lf 846773498378748044) (lf 1035947769988956250) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 121510062301381) (lf 918836584202731578) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 124809335013408) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 3391869) (lf 1802428) (lf 10134659219)) (node (lf 31339638579221) (lf 963869282075574300) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 1035940071327039564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085497268139327664) (lf 6051198665889813790732) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14698111123) (lf 963865983540641797) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198964) (lf 1035953265466703900) (lf 138551150198964) (lf 138551150198964)) (node (lf 121510733439131) (lf 1080983764853276756) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 7674701296663068655630) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597579) (lf 3375413) (lf 7674566195271317061658) (lf 1597579)) (node (lf 7046766631) (lf 981897977390645326) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 8264979113515059462196) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 124809334849548) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887580933094851559428) (lf 3473755) (lf 7305793448880598712356) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 1080987064797626464) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920481182758551622) (lf 9298086856935755857978) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177933) (lf 15235072038) (lf 16175177933) (lf 16175177933))) (node (node (lf 83417800140907063963435012) (lf 138547391594503) (lf 114362497499206) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1080966172666970140) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 8486511192379956658252) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 84671790792716) (lf 2056419) (lf 2056419))) (node (node (lf 1319067) (lf 1144009971924451374) (lf 1319067) (lf 1319067)) (node (lf 17114325167) (lf 8855247898978539700270) (lf 17114325167) (lf 17114325167)) (node (lf 1843419) (lf 1144052852273938516) (lf 1843419) (lf 1843419)) (node (lf 3187075) (lf 7010456383720266088468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 3375425) (lf 14765211674) (lf 319495)) (node (lf 15637815465) (lf 119855827861588) (lf 15637815465) (lf 15637815465)) (node (lf 5167996995) (lf 963869282075836468) (lf 5167996995) (lf 5167996995)) (node (lf 132506789404901) (lf 124807187431444) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11745222795) (lf 3359079) (lf 101166881374256) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1080990361923141639) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 9371909862027747311674) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 127558584074344) (lf 8523735119) (lf 8523735119))) (node (node (lf 1761431) (lf 5637373959) (lf 1761431) (lf 1761431)) (node (lf 101167016493206) (lf 1008919572671741980) (lf 101167016493206) (lf 101167016493206)) (node (lf 14564384919) (lf 8265105228598277226574) (lf 14564384919) (lf 14564384919)) (node (lf 2007221) (lf 96766418878476) (lf 2007221) (lf 2007221))) (node (node (lf 1564815) (lf 1080962875541815348) (lf 1564815) (lf 1564815)) (node (lf 13624729795) (lf 8043699246124900122670) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465285902542) (lf 9371981935014948159574) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3375437) (lf 7231952427191074488352) (lf 1646727)) (node (lf 12550758539) (lf 981902372551442439) (lf 12550758539) (lf 12550758539)) (node (lf 8043708269824413548682) (lf 8486484157588052852788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909411) (lf 16845553686) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3441009) (lf 7674701319752812838968) (lf 9731956877)) (node (lf 3959857203) (lf 837765192095219740) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 9371981919621785370682) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 15235416144) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 126452897726492) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909018) (lf 1026938369496236060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691792317210304249880) (lf 9371954909019137376334) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056315) (lf 7010429358823966933006) (lf 2056315) (lf 2056315))) (node (node (lf 12013838499) (lf 1008908580038639674) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1080959575597416494) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 9372026973210245202010) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 990896381558767636) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 120958896750614) (lf 548899)) (node (lf 10847144904496058220550) (lf 1026932874152804428) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 9298185929530488422446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 1022398488668962828) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3408215) (lf 7231871364596804927524) (lf 9597722763)) (node (lf 1062952877562298508) (lf 1080983764853276679) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130306155323533) (lf 8412634134196832010298) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 16845635616) (lf 2056363) (lf 2056363))) (node (node (lf 10403111059) (lf 3506557) (lf 107764890763326) (lf 10403111059)) (node (lf 11363446580124630417428) (lf 1035926877187244060) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 7231790286609372577804) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 981880385204600878) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 1080990361923141660) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218715) (lf 1035951066443415636) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 108861181181966) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 846773497304055834) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1035941170838618117) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 9371783757939645825076) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 16845471756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758472331) (lf 3375457) (lf 127554355527716) (lf 13758472331)) (node (lf 105015240155303) (lf 1135030260460388448) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300615) (lf 1008908577555513402) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 1022431476434206768) (lf 1941733) (lf 1941733))) (node (node (lf 83572884127876) (lf 95666571690012) (lf 990910679236673616) (lf 83572884127876)) (node (lf 9002857884217955877012) (lf 112155823800348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544182333624451366932) (lf 9371972922318135263308) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 12819112079) (lf 98964972666932) (lf 12819112079) (lf 12819112079)) (node (lf 3825606689) (lf 837765193840148526) (lf 3825606689) (lf 3825606689)) (node (lf 17114603727) (lf 8855419057754612645974) (lf 17114603727) (lf 17114603727)) (node (lf 3260675) (lf 6493974571253223391252) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3506497) (lf 7010501426313609642016) (lf 1368199)) (node (lf 3959808043) (lf 126450682986501) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 1035926877187506228) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404841) (lf 1044959918052671508) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842263877932630150) (lf 3506535) (lf 7674701315354766327856) (lf 7600842263877932630150)) (node (lf 7583703087) (lf 1135033558995271782) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 8855419042361449857082) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114734831) (lf 15235268670) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410071) (lf 117656804573212) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 1135020364117164060) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 9298122896727891165262) (lf 14430036119) (lf 14430036119)) (node (lf 8523800679) (lf 972880883000999948) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214830097) (lf 1144013270325116980) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 7896134300734210031662) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 8412724223781565628506) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260685) (lf 7010555462912068419604) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3539277) (lf 120958896832544) (lf 1646725)) (node (lf 12684976293) (lf 1035945570965700694) (lf 12684976293) (lf 12684976293)) (node (lf 44535388872717) (lf 8412724202890844700724) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 138003474497562) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3539313) (lf 990910677626060856) (lf 10805715085)) (node (lf 3959840787) (lf 963865983540641820) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353743) (lf 927853679062138956) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 15235481688) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563942553) (lf 138547525812252) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 1144031961552699420) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272265) (lf 9371981930616901648462) (lf 15101272265) (lf 15101272265)) (node (lf 1007675) (lf 84671925010446) (lf 1007675) (lf 1007675))) (node (node (lf 55528894275619) (lf 1035930177802911802) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 8265105211006091182126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 9298185957018279116896) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 108861583835156) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 108861718052886) (lf 1335429)) (node (lf 11745419427) (lf 1135019265209892940) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 9371981913024715604014) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 1022407284762116108) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476787339) (lf 3178841) (lf 96768029491236) (lf 11476787339)) (node (lf 34637904994343) (lf 1144034161046044762) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 9371864826031473524794) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 1022425978070679588) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 3408255) (lf 14765506622) (lf 14161240211)) (node (lf 11363716797751741415444) (lf 918836583665713180) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5704933395) (lf 8855401037858544992332) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 82472767504396) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 1026916381478387758) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 1144046255204073500) (lf 1564859) (lf 1564859)) (node (lf 123160135155916) (lf 1035953265466703956) (lf 123160135155916) (lf 123160135155916)) (node (lf 1720444884832141422) (lf 127552879132686) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 303109) (lf 3359035) (lf 101165404979226) (lf 303109)) (node (lf 11342766245) (lf 1144027563976278094) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 8265060178308352278580) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 936826794463068174) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3490145) (lf 104464745218086) (lf 43433863553039)) (node (lf 131404458762415) (lf 1035953265466703877) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 1135009369000935482) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 16845766704) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 102263507337244) (lf 15571058792) (lf 1237015)) (node (lf 12819308711) (lf 1026932871938015260) (lf 12819308711) (lf 12819308711)) (node (lf 12544308436063486509076) (lf 963883575726997582) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 7010501415318493364236) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819062935) (lf 1008905279020367877) (lf 12819062935) (lf 12819062935)) (node (lf 175926021586976) (lf 8412553062806469427246) (lf 175926021586976) (lf 175926021586976)) (node (lf 17114554583) (lf 8486511197877514797142) (lf 17114554583) (lf 17114554583)) (node (lf 3514795) (lf 7231844334202947633172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3260741) (lf 6789194540624220913696) (lf 335889)) (node (lf 1433771) (lf 131948912214023) (lf 1433771) (lf 1433771)) (node (lf 13758980291) (lf 8043744285419708792884) (lf 13758980291) (lf 13758980291)) (node (lf 15638241449) (lf 1022405086409916438) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 3359083) (lf 107763951239216) (lf 3288473615)) (node (lf 11879702697) (lf 1135039056419192944) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418185) (lf 8486511182484352008250) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 16845930564) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893717) (lf 123154228576284) (lf 5972893717) (lf 5972893717)) (node (lf 1515701) (lf 123151745450012) (lf 1515701) (lf 1515701)) (node (lf 48934106603593) (lf 8486484171881704013902) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580601) (lf 104463000387596) (lf 16443580601) (lf 16443580601))) (node (node (lf 10625756950164750401552) (lf 927843786880041018) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042054213) (lf 8855364992568851546158) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401054597152) (lf 9371954915616207143002) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 855787293226024980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384601) (lf 3457359) (lf 7674701306558673305632) (lf 1384601)) (node (lf 11879620749) (lf 1144031961552699397) (lf 11879620749) (lf 11879620749)) (node (lf 12249124497688531386380) (lf 9371954894725486215220) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958125) (lf 1022408385615937568) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3473779) (lf 120959031279678) (lf 14027071633)) (node (lf 12148170899) (lf 1035923578652311580) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 8412643151291691417676) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 15571116136) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437539397651) (lf 139647037456412) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 1080983764853276700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558312547387064394) (lf 981902372551442516) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2056379) (lf 87970459942926) (lf 2056379) (lf 2056379))) (node (node (lf 12148056227) (lf 1135009369605242938) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 9371909855430677545006) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892579) (lf 9371981940512506298464) (lf 1892579) (lf 1892579)) (node (lf 3277083) (lf 118757188632596) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 127553416003606) (lf 1335431)) (node (lf 1384489) (lf 963883575726948357) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 7600896326860307644468) (lf 7047028807) (lf 7047028807)) (node (lf 65427989127207) (lf 1022421578413490188) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 7231979450987862016036) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 1026943869403299936) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 8265069188806141919290) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 16845668388) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801122323) (lf 3539327) (lf 114362363281476) (lf 46732801122323)) (node (lf 103916265447589) (lf 981886979388424220) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 8855419052257054507084) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 846761401736445964) (lf 2056437) (lf 2056437))) (node (node (lf 1279039888305586188) (lf 1080959577006932014) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 17114325179) (lf 810743596075876398) (lf 17114325179) (lf 17114325179)) (node (lf 138553499295948) (lf 1135033558256894036) (lf 138553499295948) (lf 138553499295948)) (node (lf 14093884496544902529086) (lf 82473304375316) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3506491) (lf 12617728026) (lf 1351813)) (node (lf 11879653541) (lf 117653516222471) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 8043708256622689763380) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243913) (lf 16845488142) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961593105863866925062) (lf 3391845) (lf 118758396592166) (lf 9961593105863866925062)) (node (lf 8781505959783715651750) (lf 1144039658604183652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 8412679170193105797178) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 124808529936464) (lf 7584210991) (lf 7584210991))) (node (node (lf 1252047976952643590) (lf 113254932381701) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12013854871) (lf 1144026463994478620) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419557713788950) (lf 1080977167783460942) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 846773496364531724) (lf 7852564533) (lf 7852564533))) (node (node (lf 1564827) (lf 1026919680013271092) (lf 1564827) (lf 1564827)) (node (lf 5570650179) (lf 9371783754641110941742) (lf 5570650179) (lf 5570650179)) (node (lf 2089179) (lf 8486529212276024311894) (lf 2089179) (lf 2089179)) (node (lf 3211529) (lf 87970862596116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1106053) (lf 3260743) (lf 7674638256163890004000) (lf 1106053)) (node (lf 11745452195) (lf 139646903238740) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 9298122882434240004148) (lf 14698537163) (lf 14698537163)) (node (lf 909421) (lf 1022425977131155478) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3539307) (lf 14765391920) (lf 5435957261)) (node (lf 16174686377) (lf 1144052852273938437) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192721) (lf 9298185936127558189114) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 16845946950) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893333) (lf 125351036682247) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 138546787287068) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 8412724217184495861838) (lf 53332287332377) (lf 53332287332377)) (node (lf 16376463544) (lf 118756651761676) (lf 16376463544) (lf 16376463544))) (node (node (lf 1335331) (lf 963872583899070522) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 981880382318870574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272273) (lf 8855473103149164445786) (lf 15101272273) (lf 15101272273)) (node (lf 3178773) (lf 12617678868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3293521) (lf 107762877497376) (lf 1138699)) (node (lf 15906250893) (lf 1008926172224684122) (lf 15906250893) (lf 15906250893)) (node (lf 114912724082829) (lf 9298239976024551850036) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 882793496149786656) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3449251) (lf 13289095238) (lf 1543675923)) (node (lf 12550824099) (lf 837768490630152220) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353737) (lf 963882476215369804) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587504) (lf 7231763265011608305676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10404224881745549475850) (lf 918829990421299246) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107381) (lf 1035951066443415580) (lf 12685107381) (lf 12685107381)) (node (lf 12765696388194831515674) (lf 1144031961552699476) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 208915598884980) (lf 96766553096206) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 15369314469) (lf 927853682350473292) (lf 15369314469) (lf 15369314469)) (node (lf 98531217785703672605851654) (lf 9298140893534214635566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971973) (lf 9371981942711529554020) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473693) (lf 6789122477532624715798) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548875) (lf 3244321) (lf 101165136543766) (lf 548875)) (node (lf 56628003266595) (lf 981896878013235276) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023044291) (lf 9298167915131978907694) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280644) (lf 9372081023002843512934) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812062219) (lf 3473749) (lf 14765260832) (lf 1812062219)) (node (lf 1062952877965000868) (lf 1035947770123173978) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912724033677) (lf 7896125300132025040954) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 138003474546720) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3416479) (lf 15570796648) (lf 10403094675)) (node (lf 29140480991253) (lf 981883680853491740) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906966672) (lf 1080976068271833164) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974965) (lf 6789068428839538032652) (lf 974965) (lf 974965))) (node (node (lf 12550627467) (lf 963865986695086126) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1080989262411497500) (lf 1564735) (lf 1564735)) (node (lf 14698569883) (lf 1135026961187029076) (lf 14698569883) (lf 14698569883)) (node (lf 139104127525053) (lf 104463134605326) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3424565) (lf 990879889286758426) (lf 1335443)) (node (lf 3288670245) (lf 981897974504865799) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 8486340042399976734772) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 138003474382860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 8560172045895129923620) (lf 81000833945388945089052676)) (node (lf 91277957943849737030778894) (lf 1080987064931844192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920481182758551566) (lf 9371873833230728282170) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974509) (lf 16845684774) (lf 1974509) (lf 1974509))) (node (node (lf 83418980732527781374738436) (lf 95660598853637) (lf 118760544075846) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 1135009369000722460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380672499858) (lf 9298167931624653324364) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 6051252709085342334988) (lf 2056403) (lf 2056403))) (node (node (lf 10805764239) (lf 837768495663366196) (lf 10805764239) (lf 10805764239)) (node (lf 4228325425) (lf 9371756733043346669614) (lf 4228325425) (lf 4228325425)) (node (lf 15101255887) (lf 8265123247394833252438) (lf 15101255887) (lf 15101255887)) (node (lf 3195139) (lf 7674539170375017906196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3408193) (lf 127553684439066) (lf 581639)) (node (lf 15637881001) (lf 123154362794068) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 981883680853753908) (lf 6107537483) (lf 6107537483)) (node (lf 15638257893) (lf 1022421578950361108) (lf 15638257893) (lf 15638257893))) (node (node (lf 13892706443) (lf 3408231) (lf 120958896963632) (lf 13892706443)) (node (lf 1450033) (lf 1080990363466727526) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8265123232001670463546) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 1859772) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 9060384796) (lf 1253401) (lf 1253401)) (node (lf 104465954029718) (lf 1026933971449659420) (lf 104465954029718) (lf 104465954029718)) (node (lf 119311441649815) (lf 8412679181188222074958) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 846777894411108364) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900466610318) (lf 1135006071070359604) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14161600707) (lf 8265060175009817395246) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 9298239994716249522262) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 990882087907393556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3391821) (lf 7674674284960909033504) (lf 1187973)) (node (lf 11879669925) (lf 1008923973335646294) (lf 11879669925) (lf 11879669925)) (node (lf 1679437) (lf 8855419039062914973748) (lf 1679437) (lf 1679437)) (node (lf 1007727) (lf 1022405086678351898) (lf 1007727) (lf 1007727))) (node (node (lf 10805715087) (lf 3457393) (lf 104465953177656) (lf 10805715087)) (node (lf 3557187619) (lf 918829986595848220) (lf 3557187619) (lf 3557187619)) (node (lf 132505178595533) (lf 9298239979323086733370) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 13959651408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393365) (lf 131950321729564) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957843482) (lf 1035945568885194780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272279) (lf 9371972923417646891086) (lf 15101272279) (lf 15101272279)) (node (lf 1024123) (lf 7231790287708884205582) (lf 1024123) (lf 1024123))) (node (node (lf 11476983971) (lf 1008908577555300359) (lf 11476983971) (lf 11476983971)) (node (lf 918844288368394372) (lf 1135002771931168814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890896033) (lf 9372081016405773746266) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211543) (lf 8560145015501272629268) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 12617695254) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 1035940071326973957) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466154191170060422) (lf 9371972905825460846638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 1022399588180606988) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403029131) (lf 3424599) (lf 7674593222366639472676) (lf 10403029131)) (node (lf 1062952877964951692) (lf 1135026961791287386) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121509793800333) (lf 8486421110491804434490) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1022408385884373028) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3539325) (lf 108864402407486) (lf 12013723795)) (node (lf 11363716797751741530148) (lf 1080962874132037660) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839167571) (lf 8265105227498765598796) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 981880385338818606) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 1135033558256893980) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103053766861) (lf 1080987063388209236) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548160517701820) (lf 114358739402766) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1089541) (lf 3178809) (lf 990888685379911706) (lf 1089541)) (node (lf 7046832169) (lf 1080977169192976462) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 918833285667848244) (lf 14564270279) (lf 14564270279)) (node (lf 1071984270166999238) (lf 1022399588314824718) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 13758505101) (lf 3408225) (lf 96768163708966) (lf 13758505101)) (node (lf 97318524477583) (lf 1144037459110920197) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448523) (lf 1026922976333430842) (lf 14027448523) (lf 14027448523)) (node (lf 16980484301) (lf 124809335144496) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 98959536390149) (lf 14765654096) (lf 810731505810817156)) (node (lf 12819308723) (lf 963882476215304220) (lf 12819308723) (lf 12819308723)) (node (lf 12544308436063486623764) (lf 9298239989218691383372) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 7674566187574735667212) (lf 1728691) (lf 1728691))) (node (node (lf 1319055) (lf 98961684070407) (lf 1319055) (lf 1319055)) (node (lf 1441185969377509408) (lf 7896044228741662457902) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1843407) (lf 9298140915524447191126) (lf 1843407) (lf 1843407)) (node (lf 3293443) (lf 6789122476433113088020) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1630343) (lf 3522881) (lf 7231862355198526914592) (lf 1630343)) (node (lf 3154468875) (lf 126452763508820) (lf 3154468875) (lf 3154468875)) (node (lf 6107521035) (lf 1080962874132299828) (lf 6107521035) (lf 6107521035)) (node (lf 15638257865) (lf 15234924564) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3211625) (lf 104465416306736) (lf 1187857)) (node (lf 7583703081) (lf 1144040757645852677) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 9298140900131284402234) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 16845881406) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893719) (lf 119855693643804) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 1144027563506122780) (lf 3825639449) (lf 3825639449)) (node (lf 972895731106496662) (lf 9371909873022863589454) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800663) (lf 120958896668684) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830173) (lf 1144013270459334708) (lf 6509830173) (lf 6509830173)) (node (lf 46734412128323) (lf 8043708253324154880046) (lf 46734412128323) (lf 46734412128323)) (node (lf 193520556769312) (lf 8486511200076538052698) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326221) (lf 990888684977258516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253521) (lf 3359055) (lf 1044938478381236256) (lf 1253521)) (node (lf 11476967565) (lf 1080981567239487574) (lf 11476967565) (lf 11476967565)) (node (lf 12249124497688531386436) (lf 8486511179185817124916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811051) (lf 15234973722) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3359091) (lf 14765457464) (lf 11879456909)) (node (lf 1482931) (lf 981880382318559260) (lf 1482931) (lf 1482931)) (node (lf 123709085573265) (lf 7896134317226884448332) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488242360368) (lf 16846094424) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14564139161) (lf 139646432673797) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 1008926169741606940) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 9298239990318203011150) (lf 15101272217) (lf 15101272217)) (node (lf 2072827) (lf 6493974567954688507918) (lf 2072827) (lf 2072827))) (node (node (lf 55528894308389) (lf 1035930177937129530) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 8486466139891008454702) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 9371972933313251541088) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 990906277163565076) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 114359276273686) (lf 1597573)) (node (lf 15503515811) (lf 1135019265344110668) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 9298239972726016966702) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 1022408384273760268) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624270987) (lf 3211609) (lf 7231952429390097743908) (lf 13624270987)) (node (lf 26941189316623) (lf 1144034160575987719) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 927843783457488954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 124809335046180) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 127556100358206) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 927843783054671900) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107619411) (lf 9298122895628379537484) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 6051225687487578062860) (lf 811059) (lf 811059))) (node (node (lf 1279039888305635348) (lf 1035923578652311557) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 17114325179) (lf 1144052852273938460) (lf 17114325179) (lf 17114325179)) (node (lf 138553499295962) (lf 1080989262411497556) (lf 138553499295962) (lf 138553499295962)) (node (lf 14093884496544902529086) (lf 5903633724897170210836) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3391803) (lf 882808891392950298) (lf 565253)) (node (lf 11879653543) (lf 1144027564110495822) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 9371864822732938641460) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 1022431474152505358) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 107763280150566) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 1035953267547095140) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 1144016568389894202) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 138003474743352) (lf 7584211047) (lf 7584211047))) (node (node (lf 1252013892092182534) (lf 102263641554972) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308695) (lf 1035940071326973980) (lf 12819308695) (lf 12819308695)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 7231862344203410636812) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269911) (lf 1008905281503756340) (lf 1269911) (lf 1269911)) (node (lf 175925618933792) (lf 8486340039101441851438) (lf 175925618933792) (lf 175925618933792)) (node (lf 1794263) (lf 8855446079352376918102) (lf 1794263) (lf 1794263)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3342661) (lf 846773497706709024) (lf 598033)) (node (lf 1400995) (lf 138547391594580) (lf 1400995) (lf 1400995)) (node (lf 14698520779) (lf 8265105214304626065460) (lf 14698520779) (lf 14698520779)) (node (lf 16175145161) (lf 1022407285433204758) (lf 16175145161) (lf 16175145161))) (node (node (lf 5435957263) (lf 3391851) (lf 108863462883376) (lf 5435957263)) (node (lf 11879702673) (lf 1144046255204073477) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192781) (lf 8855446063959214129210) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 124809335324742) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825475609) (lf 123151744991239) (lf 3825475609) (lf 3825475609)) (node (lf 1515689) (lf 125351037141020) (lf 1515689) (lf 1515689)) (node (lf 53332287348809) (lf 8855419053356566134862) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 107761535320076) (lf 16443449529) (lf 16443449529))) (node (node (lf 15100813465) (lf 102263507550266) (lf 15100813465) (lf 15100813465)) (node (lf 55531042086981) (lf 9298086850338686091310) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 8486529214475047567450) (lf 15101305049) (lf 15101305049)) (node (lf 3260687) (lf 882808890990297108) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646745) (lf 3490127) (lf 104464342564896) (lf 1646745)) (node (lf 15906250917) (lf 1144031962022789206) (lf 15906250917) (lf 15906250917)) (node (lf 12249124496039062568972) (lf 9371972909123995729972) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 1022413883174158368) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3506547) (lf 1044939579771912254) (lf 14027202705)) (node (lf 1532083) (lf 1080959575597105180) (lf 1532083) (lf 1532083)) (node (lf 132506252353741) (lf 8855365009061525962828) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 16846225512) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 32437539397643) (lf 810743599364210734) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150619963546) (lf 1135026961187029020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558312547387064346) (lf 1008923970718318676) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2072701) (lf 90169483231246) (lf 2072701) (lf 2072701))) (node (node (lf 15369281699) (lf 1135009369739460666) (lf 15369281699) (lf 15369281699)) (node (lf 47834057990211) (lf 8265123225404600696878) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859779) (lf 9298240000213807661152) (lf 1859779) (lf 1859779)) (node (lf 3375389) (lf 14765162516) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 6493974574551758274586) (lf 1597575)) (node (lf 2751782949) (lf 963883575726948359) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 837768492375031860) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 1022425976460066828) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3359067) (lf 7674701308757696561188) (lf 1155085)) (node (lf 34637770711055) (lf 1035951066443415557) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 8412643141396086767674) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1022424878693253158) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004497941) (lf 98964972404743) (lf 14765555780) (lf 29139004497941)) (node (lf 103916265447573) (lf 1008908577555300380) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 9298140910026889052236) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 7010456379322219577356) (lf 2007267) (lf 2007267))) (node (node (lf 10805797015) (lf 1135002772535476270) (lf 10805797015) (lf 10805797015)) (node (lf 1564847) (lf 7896017207143898185774) (lf 1564847) (lf 1564847)) (node (lf 15101288663) (lf 1144040757645852756) (lf 15101288663) (lf 15101288663)) (node (lf 17114718399) (lf 5903651739295679725588) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1613957) (lf 3522875) (lf 108861986488346) (lf 1613957)) (node (lf 12416524453) (lf 119852807913477) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 8265069185507607035956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243881) (lf 1022399588717477908) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 3424613) (lf 14765309990) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 1144039658738401380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893198023) (lf 8486466146488078221370) (lf 13893198023) (lf 13893198023)) (node (lf 8523735143) (lf 124809066807384) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253527) (lf 113258757996572) (lf 1253527) (lf 1253527)) (node (lf 12819161239) (lf 113255335444508) (lf 12819161239) (lf 12819161239)) (node (lf 12618104419007622332438) (lf 1135020364117213262) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 7231916387398939181068) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819030159) (lf 1026919677798285319) (lf 12819030159) (lf 12819030159)) (node (lf 13356277955) (lf 7600977388355065577518) (lf 13356277955) (lf 13356277955)) (node (lf 1761487) (lf 9371972927815693402198) (lf 1761487) (lf 1761487)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3293511) (lf 990888685782564896) (lf 1187975)) (node (lf 12550791339) (lf 139647037456468) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 9371909858729212428340) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 124809334931478) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3285391) (lf 127555160834096) (lf 3288604689)) (node (lf 16174686353) (lf 1144052852743716988) (lf 16174686353) (lf 16174686353)) (node (lf 101553310987325458780586000) (lf 9371972912422530613306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762097385646) (lf 1022435876628267088) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780631) (lf 125353386082332) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 139646433132572) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 8486511193479468286030) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16376332472) (lf 14765096972) (lf 16376332472) (lf 16376332472))) (node (node (lf 2617548835) (lf 981886982274367546) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 1008901980485746734) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101272225) (lf 9298194960918998990938) (lf 15101272225) (lf 15101272225)) (node (lf 3195157) (lf 7231979442191768993812) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006739467) (lf 3342673) (lf 7674737335355692335136) (lf 1006739467)) (node (lf 12684927117) (lf 1008926172358901850) (lf 12684927117) (lf 12684927117)) (node (lf 121509793849541) (lf 9372026952319524274228) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958115) (lf 1022425977802244128) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 3187075) (lf 120960239239248) (lf 1812111379)) (node (lf 12550824083) (lf 918833285130780700) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 981896874993287244) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 7674485122781442850828) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404368996933625331722) (lf 927837189676056622) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 139100906021045) (lf 1080987063388209180) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853203) (lf 1008926169741606996) (lf 14832853203) (lf 14832853203)) (node (lf 208915598884972) (lf 101164599672846) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 15369412773) (lf 112159112200268) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 9371927869829187059758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930430971941) (lf 9372026978707803340900) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490077) (lf 7305631311597431685142) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p40768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a161c5879aa50710243175281922220d43cbc7690f2e1c4c1b1527f915e173a93ed167120549ee37482c7057949e628b8574a4ef0fe476d5275915a1742939c907115d49c6481886f922621ba8f7c5f123dd49be3a686bf0f2949b6343872b0b1149ae1fc8620a42b22d490a52698c6e1ba2933c4e70989499621b807aa4c71f0402d4833915620ca930c7b90f29497e35c8794a4bb1b44380525b91b219ca92cc6a708ba48fa92bc7670e9e1e623d9c7b31209478626586ec91430bdc8fb47b98ed6244448a87b90f66240c45091e10cc21dfa90dc25f2435480e3b584470d3e480a92ad2230d21494e489889ea42b1dac2bc85770cd24852928c7690f35493e45785d0a49b102489d524b8d8a1e6a924c3b5248f24144838846a3271b3c8d648b58ece244448a87b90f66240c45091928f6b1ed445a51598eea4562922c265030e48461ca9210a487154c29e5241828a0d2291fc6cf0d21116e22f845b00591de63b4877923ea48f63b4874d0d7e1e5a312c5f10c4948ee2299204a4731a7c3c1c7370f050e6e1cd87a0a46f0e843d052358bea17e410d48d58f72235433952338f0219cc481891311a948c63da88a6a4370bdc0b98775243548be34f922d8ed248a43bc922b92061ee444f891122e948a622586c50ed21c1c38587950a0e15d2913c9071141489612c91e58eea0bdc8f2522388b211540165221899611d290fc7950a0f141c450521d87021ac4143521b87320dea90cc6370c45485e8f98916a42b1c443ca52138bee17e401652118eea0bdc1bd520f8e9e1e52906c90b10d323a4434520b8dd24826482890711c51e963d287d10171481e8a388e0a40b1acc8d65203922a1ecc45089110f72240c3bc870b0ae9480635c91ff8ed21e5a8fec5f30e8e1aa43094f55a0ee3fa40ca8f54a3f7032c12f8399058147e62f986ad235947de0a28342a3eb475448851f391fa23228f8c24d0541235e46b8672a3df0fe431251ed919623a444851eb81de0b828f4c673114a479e47488d8a3cb0e541b951e38ed609341c78179227f44fc3ce51e18ed615d4385877ca3bf143c29d47958ed21e528eec47523b7227c4898864a3b3093416682a0a3af227c8eac9131205474e474881ea3a3207c47489188f83237c3e051cf85f61cc40888342a39b0efc20651cb809a18a4158821aa39300f411a81e10401471e07981daa38b240440241098216042439851c385e20dca8e0c2ef068546fe01d8745026546f62a08730a37700ec0b3807aa37317d43168690a36f1d1419451b5809e0f14229840aa0ff013412a8257043541e683c8419082e41ea83cd07f083e41e28d9c4bf078a102a8d8d139235e104420784b3077e124a8d7c42b085a124a89cc4bf227146b63ba82590d2146ae36a84530d2146a6026823900f504ae083812aa34f041c0b3812aa34b095435984570d21468e2a48730a34310b42598508a33f013c218807aa33b42243729082a33717d43b88730a3332404406485991fe2162279c4f300f5465e3dc89030f0146563b38835107a1ee43da8903114e464e2bb85790e1646463308780a31f0da438c857aa31b03bc058518b8ede1aa43a3878aa31310ec03d5187a30e1e0448187b9106a23bc1b1866f0e35461e32f8663230b1c6c1b1918391e623f441c5181820a04c28b9c06f0ae1236e43586730f6a236a8b5c50f0aa614ea0c2c185031200b28b3c913106945760d98348a28b455c2e54ddd922622b2283c7b31229140628080730a0d31e6264844308e91eae7028b8d039e1eac6ee91730b6e24446e087b9115a31e28a1c4c90ba131e62e785531b352b1e48889150f721ecc48188370efa1c348b647ab971a381456387b912061eac0b9817919c21dd43b482f704b20de41c091671c051eae7028b8d158e1ee445688450fee31e43d58ce090431da41c791428f571da45608ac5039e0e2c2e885cf032e06641da83b3084a055406e822d00b61efc3d5882105a6450e363824d0f3644fe8b1836698f338145c68ac70f72240c63c916b1c0531e67028b8d158e1ee43fb81cf05ee44fc1bf819722ba31e289fc769228644fc48a87b3114245128a0c1230a5d2b1e488889f0ed22b1c6cd85110aea15dc334817302f21e543cd8ce10e9e0e1c3ba82f71b820dec0a2834904c6097c8a0517f913e14441eb87b9110214aa8bec5530b9545ee2f98610a2f31fa447d87d4a2ef1dcc22b8588a2eb1da4362844b0f2a1c442ba51738ed216dc2dd8dc11ad21d3c3628794909f24741da87b78f6e213a8b8c4350eb545be17b8730a2af451c456513f8ed244fc8ab516d8efe198c1b1516b8ed21df439b8d9aa2d31dd417b8372a2cf1df439c837d18f145963b49164a2bf1da48af87b91206454c41b87b3122a45963cc879b0e0e19743bd515386ca1c348a95163922a45864838836a2bf1da441a891106ca1c4c3cc515d8246366a8adc2e506c5456617b825f06e5455e1c98c10a2ab13242e5515386ce198c3bd51518ed2227c45087b90f66240c48a87790cba1e528a1c77522860dca46bc90711ad453e3b5914d8a2215d28a5c3bf08561d0c1f55149908a451e4898910a2871dd48a18374a28b15dc2888d9aa287097c1318ac7036e0d248a0c3430472086a89fc6c7071a1e6a89ec7b5123544ee2fa86d7043218ca89cc3c5082544de22183f90949) (q (ReplayFast.packedGroup 6 0x1a0438082d90aca07749648e9d04520c2402d88cf03e14b2639491c906894b0e39a869b0bde0cac0f586091ddf1dec44cc8bf11fa242243dc40f00560b642b2c72904360d12270cee90e3a4b1c74680e10ebe3bbc21281590b92138443d887911f623fc44c87d10aca158c29b92c3081e00a41df8ed50a5239440b3812ca5873b7402385391cca058403d80ef01d238b471e807f0171463638e92ad13de19643408cdd0e023a9c96386490dc2127c7748e8d01c24b243af8eef02b217248c68411258603a4960518d9dd23bbc212849f0e4e14dc2b1889911f621ec271918d2586153c07492cb82c201ea8c6c467081a47340128ed508da463471652c9a59215ac03d80e90a864b0a964c49f0ee61dc420892c301d201ec2b785c4855b0ab410d52c7a48e3bdc3af52c5912a1f9647f87e4a53b15bc03d51c59196229277bc16b1ded3a9e340868b0092013c26291c50eb23a9c961929c91e3241c478871aa5873ba476e84a31c794a76393804b009e153c5108eef0a723b72753c04b1cc933764f792ad19ba1c7494e875f0df2196475392c186b201ea403c1d5100e1fa2753ceef1d6a1c9c346868100960124026804f1cca38f475382bf1dba153c14b853913154afe95e8127112e1f7e48087de99bb13fc66e52bd8842159295dd2b70f794a7637c8759257603d475d929d1d694aee3ac86f90cb23aec75a91c500f605b494ec3ad1d194716026804b0e520d12566c0fd02710b6e6e78d5107f2369a00ec9ef0cb24ab43b987710e521a0438e82db0e0200743af8d2d14e6337403d856b253a2b3266ec4fb159b1dcc66e47c9a38a1f22539c56f13ef13fc03d401d8d020b6c38089ef0cb24ab4346801d070e27dc1ac807b01d60b043b8877514e633ac1c68bba94e70e2c1c48c1a93ef0e1c39489c9809601341a4401d93de1d6434082db0e02192432c880d0bf64ab43468359139203c4145801d051127263ac85ef0ee61dc43b287270eea01ec8cf804b15222b844fb8acd0a9e1afc3a68a730a2e0d543ce89c9122e0b9495cc73d254f23f4479c8f30e3500763b987710e4e0c74100802b003a01ec27f84f11d9e103419b854f0b894a6e401919991fe1f42563c1d51132201e47d880685b727bc40692ad0e3a2b1c3af835905b526863a686bf0a9e0fc43ce92170c410b6e32c86490e3a1d7c8cc86f90c6a17bc3b287270d161a044d082db254e01ec8cf83870566012c566854f098a1afc3a6929b14e5268632c86490e3a1d7c8cc83550df218d42f787650e4e1a2c340877505be01ec8cf804b009227dc56689a11392153c26286bf0e9a0e3412682e514e628cc1b1926b256b232c41d51998ee22b841ac92b4958f466456351ed8ea214ec8f68620a5371e7494d8a32a56f24043e452b585be01ea959c1c509894ac60e18344a55f05141a2524782da3bde079807a9a5b012c026834493df203495687250d021c7437e86fb0eba34b412180f713de3bdc03d91a9009e18c49578acc93df27bc77bc03d007e3bdc74e86011da927be07b871d0eba090c1638d2d00f646a434087250c62013c39a869b0e3a1d741a587710eca1dd495789ef15a60e2c1d892470ef54abe77b8ea70c3e3b72956c6810e3a195c37d92ab88721d6a950c95f00f520364068ec89a5b1c743ad816f0eb9203638e880d0eba195c3af8d2d2542159c56352a18ae246662eb8ef29b2b1f2448087e69a5b1c74406875f0ade2b1a66ec5931de52b1e7798a9d8ee6165a54dca9b153a01ea525c05b03e6233e8cc87bc901b203432b92a114962b1c75a86f9119e0b7c1398e9d043e3a9c1ac91a8958f08841138ea71d3a0c748e44a4b901a1d643248657254233743408a4b0e022b1c746816b01ea3bcc2f381da958f1a043808eef158e3bcc3ba8d2b1ca214a476a803f090a0fba563ceb50ee21d943ba8caf1b3236541d58ac724791f062b2805b0f82226a695c31f0709292e13c92a1101a1be446787591dde3ba421282c70c92195c123834b19ba1d943708e2d0062037469583ef08ce292c39b83eb0efa0efc4828edd120e011c42383b702b2172402d84e31a5a1efa525c46725523a34079816b149601ea954c42502b217242b284e3113234b647d887a9a5738b477487710d161dd424b8ed508da34ac6468d2d0716452491e48cf9dd21a2c01f8039092e3b54716846d1419203695087710d021c7437086fd0df61d6c12180f7087205bc9518ef705b209e41398e2d1d3a00c411592a90c86233c480880d03e6077c753833523523b3c1c68994a55310742118edd1daa013c01f807aa54f1a3434091a900f64a9602482c4a5472af455f807aa5431c94340871d0ca21bf41398612a53f03ac03d5149a2920ec294dc919119649aa738c16f00f533763b98dd90eea33745c481791ce206f494d48a78e9e145c2bb88a7116e20f448d83670cd61e7294dd29b1d9d478e363874f23c54a7627385c4a5371dd466e87710716380294cc2d90da20b020adc14d02b614f28c8d14f0e6e46422bec367252615f294bd26d0b121a44292852304b6095c0165295839e41b21cdc7710db60e6a949c83f10a222a2948c7710da61e826eec5d11bba227a942c76b25094a3e47e888ea51b154c899528b916e21da944c16f048603dc03d518f8eda05e48c7528790a220fa465c8e91195479e33991e71075) (ReplayFast.packedGroup 6 0xcbc56f88490e621d3447e850d11e53f7e75d89c7007600fc8328fdf0612438a832c9c70bde00e401e803f1ea60b8c17b89f50eda09341b18835122622ec303869d142a125c3478fc9870a0a32447cebb138e24943ac888f1f8b0cbc7a9c7310a1a3efa447c0d3007600e4017803f22123f7c7a9910b02a2065403f80a5084a223a7dfc3951f1209344fa4f89872a0e8c4fa8adf0eda0b943a691849ee3460c38d4edd9e6e00fc3d28abb1d76271c39e803f133e01ac02e81210c92005410d801d1dde1be476e90cb052e42ca79bc06b00ba0484324801504361c8c3aa8efda5620d0276ec01d1dde048431a803f0f4a2aec2f78039007a1be4144824904b227d43b682e506c620d448988bb0c0e1a7450a82a989ee0aa41d18ade9037206c52b4ebb807600f477e481b803a267c777806b00ba0484324801504362b2c31a803f0f4a2aec39d8edd1d76206c01c803d1e4f1f44380481b807600f440d89c71dfb0bbc79b481b80ce0b1c565899f0d86017401c8011007e07bc40d8a151dfa125c7b8845301993bf6565892500ce00ec01c802f0022017400b803f00da285424b8453146210340668f891ece3bf41f98151032a03648c6481b8e7617bc34e86071176230448988e91036221c151824d13ea25ac17b81230e6214342994ebb8c6a00fc39187450eaa271c7938ebb075a43a2793c03b007e3ed418490649d77267c2f780670072004402e803f1e4e206c48988bb0c0e1a7450a849708a63aea793c6c3054609344fa839506813b7600e899f1dde048431a803f0f4a2aec37c8f271dba3ce601d8039007a0a24124825913ea1db41b182e305ca271c79bc35506553b762f780670022017401f8edc9e4f048437c899f0c6a00fc3d28abb0bde019c01c801100ba00f400e87451dde271c144824904b227d43b682e506c63b7641a89131176181c34e8a1509ce3aee0668f8a8243048401e8e9b024200fc3d28abb1da63a9e3008ef49d47087c751488fa576016a090cfe7024121ee15582b306f5048600e803f0f4a2aec447874514ae3a9c7e48edd138e3f144cf8121007200f401f80d701a202d479c8f3714620f5c853412180d6017400a821b1596005c036812107ae285484c887b1e4e1032090c06b00ba005410d8acb1d76249401d8039002e00f401f806d1f863cdc7df812300fe1034090849f01713f167538acb00d6017400a821b007e1e9455d888f14ae00743a28edd1f8a271a8c6c05b257602aa8a6c6cf09da1bea855c309075d3f1684c8fc4a14f139c50a50a5807a00fc8545099824625aa7e4cea71596223c3a289c714ae00fc3d28abb007600f431d81ef1f92429c29490ab0eae0d3484c508d84be0e4c16247bf807200f43df4fe78da23f6e16c86fc9f8b019c01d801100ba00f47b1887b019a130c25b86fa9dbb271c76a82d9133e25ac0918edc9f7f00f401f908d214e187c8524f278d9e139c37d4edd9dba3bbe1c3838d15be3ba636687a09dbb00ec01f8ee90c023f7c76e8fd69dd33f9c7ed8edd872a0e1276ac039007a1bf43e8c68505111efe06980d11e4d048601d8039005e00f401f87d50fa223ec47f87bf0f8e016c0908f051f860f5c0534ebb807a00fc31c83d5214d3a9e365862f0df612cc74e86cb0df618bc033805d002e01b420585ab0a063a9c1548ade9d4f4a442a183350ec53a763658630911f00744478adf1d1b1b341d187a09ccb0e1c1a5839707420d544fa899f138e1db412682e5075e0d8c4f7d1671089223e01f87a51576223c51886cf0df6131c27684e70eb627bc034806d0ae1337644f8913115a172a4f7ca150d3a1da452b83d70b662a3c223914d23b611ba464c5670eb5223e4648aab0d8a1da466e86cb0da22b2c4cf874d071a1e7448b88fd111e1d6c2b389ef1cc933764648aab0d8a1bec26384f7142a110c66e84a510e623f4447875b1ccb15442b38a7114ae39463a791de99bb0fc43ad862f0ace2b2c4f7c3f914e1232624f85c713de1b4446486fa93df267c2e3849f0ed21d741a5838d24962444489884511921c1416383b09193019c03682a90a0521ee01d803d1f923f1430f8fbe8f4b17cc3d2479b8ed2092412c89f5071e1e74172891522c20d8a3b2c8c911fa21ca154caab09ce28c436284c7007e0aa4220868f0d061a1c3cd8acb24de244448c891311d2211443a84a701661d9455d87a58e8619443084765807200f43d2899f071a0a2416387650769203617192ae8f4b0e7c01e803f05821be43d29117221a180485147a5871a0b644cf479b8d8a1da4324862f0c620fc42528877116e246c3cd838d0432267a154c6c50ed200743d2926f0f362b2c1c685f50c921b2c318899f0dfa0aa434847a59222244c45685d10ecb073c4b5401d8d1a27bc00e803d00721d9466e8039007e1a2c24b87a514291d9600e8039007e27bc3248635101a1dc43b2868b0eea1a6c39a8e51092e21ec3d28a1113a20e2c3bc487b8e6a1a6c2f78a1910f62972728c01d007200f44f7868d19bb1be414448cf91d2230243dc3d71dde181a3d2cee91daa11b4716471d80821e922b2c6bf0c41138647d87bf00b500768c6871d255a27bc32c868119ba1c04406801d1d4e4b1c32486350bf61d9439486e11dd23a34270875905be01ec2b5816302d2394443d8edd08324b0c0198e6500863aec0ab8ee901c2))) (q (ReplayFast.packedGroup 6 0x6090801d08d618143c08e7b0d3617bc39c8767007600e4017803d007e1b8473e905121523f2c79d877b02a203640ca890b120a23a448388c1108e182431a84231daa0b1c1d8834d0c82234446988fb11561f2c3e180a50002016a3c0c01d024211ac30287811dd2391a3c0c387003a04842358e1d0c0b1ce412c83950c0a00ec01c803d20a2428c7e58f3b071a0654494460585ee0dec774869b0bde1d9c033801100ba005401e806b134625c43028781121623a446088d90c1218d43df821b0d9618bc8dc86fb095a11040668a351eee1b2414e86728f7f0d240d98f77053e4242302c03b007200f43df446b82420074302846a913f145c2bb446b9dd21a6c39c8767124a227c235864915a226644f6838d1dbb1b1c1268ebb8ef629de8ea928088d71d9c01f846b1cf63aea235ced5058e3ba401f89a313f20e24235826914ee43da44fcee9007600e444f864915a226644b1838d1ea9227e12c82f706f61a6c01f889f1d760e344cc86cb0c5e3a748dc818b0df612b44c6922d12fd3aee88b86012219227e12c82f706f63ba434d876715a2268c44f86cb0c5e46e437d83f1095a11042638a350d921e0493884a490eb23a443a49259dd21a6c39c89251c8e39f63bc8e7b871a0e2c4bd4e47934627e41c4860a94ef1804878492580d6017400a861904361a6c17b825906f6227c3b3874d0d7e1dec488c903122624443ca489f82e60bdc34d87672482062c53b8a950a2e1e044818913113e15da302c1210d361ce43b383870c0a19247238999072a24944f64e47870e048434d87390ef20e5470ec3a30c1526864d08f2b032640824d0c18f032a3c72305c69b0e721d9c4fc892513451816090860b0c023b5416383870d3600ec39c87670c0a3fe2492c24d05ca0d8c40dd1971069182e76a82c7070e1a6c01d803f0e721d9c7f586058ef60c24301c90f0f6e0ec2235c9f915a2268c12682e506c61b2c3178e9d237220ec37d84ad040623a451a881f0d920a82154c529257d04863cd82a902421924565803f0f4a2aec02e801500d600744cf821b1dde1bcc4e3899f0d861a1c3448635007200f401f82890df2125c50a846913ea11ac1ca888e88d725ac1ca803b0072391c70e81951cf511a634e873d0bde1db412682e506c620d441d891311d222ec46c86070ce611ac2348e2085531e6c4cf8605007a00747778603214600fc3d28abb024218d44cf85ef003a3bbc37989c70e7a00e401e839513ea1db412682e506c620d448988bb104a182c304830f0d3a0d2c50a881b007e1e9455d81210de6271c39e806900721be424e82a90ebe21262f291c68c0704843248acb003a267c77786f3138e2124035805d002a086c3028039007a223c4fa86030eda0934172828906c61a1441f87a110a22b7c479c91d2479223e17b82590692067c1bd4849807200f41ca860310370e141474603803a267c77789f50eda09344e382e506c620ec47488d9106a244c422803f0f4a2aec39e81210c922b2c3618605039218d42f78039058e1bd437c90ab075e0d2c40d8fdf0c06223a40dc9c7007e1e9455d873d00760aa41c28fd68f7f3f0482681951e691816302879b807200f416c82550511181640d803f0f4a2aec4cf86050e7a0074777803d0f361efc4249095075a4142424c039007a0a2479c8259106a27d448982e5104a0c3a3dfc03f0f4a2aec39e830102421c8c3aa8a57109200f401f904f21260eb484b479b807e1e9455d873d060200744cf8eef0c0a01ac02e81210c92005410d8acb0bde00e401e86e1058e1be479b88f30f7e42943cd869d142a125c347828d124a3b7417b8384924b00ec01e87591f8a3f0482690a1213e14a495448f38e7a267c36185ef124a00ec01c802f007a39f476e875911e63f148458fc1209a3cd4850909f040a05440ca80d9084211b48c648f3933e00f401f8fc52139206e4e386f38e8a3aea302c03f0f4a2aec40d86050c0600e401e82a90de63c9c3cdc2a90de600744cf8eef0242192456586c300d6017400a821b007e1e9455d85ef00721bd43cd8edd05c60bdc4fa876d049a0d8c41d88e911b2223e3398441092e1a4450a826908d611a47a5479b9d76271c4cf8acb0c6a17bc3ac888f0f422b7c3b4874d0f360b8c397833305ee26844fa8a5714e209341b1850f1ee11e6e3d08adf00d6017400a821b06922b2c3a68769133e1b0c3cd8691088239944fa824d05ca479c1b1488f9d76271c4cf85ef1f891bce75d89c7003a267c77781210c922b2c361803f0f4a2aec2f78039007a1bcc37c8289111e23cc4cf488f8f422b7c3a6879a855300744cf8eef00d601740908649002a086c565803f0f4a2aec2f780390e461d143aa8a57138e0d041eb8a15111e0aa424b4edd9d76271c7a983409cfb0b8c17b89f50eda09341b182a323a620ea732c1b706f523ce12486c307463e2456f87110f3521261eb8a15138e00744cf8eef00d601740908649002a086c565803f0f4a2aec2f780390682212424b888f88ae2a3c2888fbe9093048401c803d0df20a2414782590709206e00e899f1dde01ac02e81210c92005410d8acb007e1e9455d801700da206c79b8edd10921c0485b86cf052e28c420690d309464342424c99f058e3aec424873d138d212631a85ef007600fc75d89c703de3f7c4478fb51cfa41cc73290ab060e) (q (ReplayFast.packedGroup 6 0xdc1ee40a9806202a2052c0310149029e01880a6815700c40554139808604e209ec043027904ee021813a826f010c09b4129806604a205bc041016d02ee02080ba8173010405c40bd808202f2105c04504150836022820c84130114104420f808a083a093c033024d0ff602383fc87ff011c1ff43fb808e0fea3ccc7690f31188e2f886228ff3241c3fc4867920e219a441c907110522de48388bc8f87244c3e1488b9226231242ec91311151eb646f87ac90ab237c42a481591be20523e6c8df0f991f5e46f87d690b7237c42e47a991f61ea2409c8fb10251fa647d87e890a323ec42d482d90a220b2400c8511001224e45b8892911322dc444486b916e21aa3ffc8b70ffd22fe474925a846723a411948ab91d2239a413c8fd104d221647e888490af23f445f48439086215a44ec843113921fe421887e90c3210c43048639156234a420c8ab1081208e4558822902f22ac40b47a792021e9a429c90110a51fc648087f08f4723fc3d1480f91fe203a38dc8f90e35206647b871a8f8b23d438d47c391de1c6a339c8dd0ce51146431845084672064119405b8f8a016a3dec7c300b51eee3de805a8f631eec02d400f8f62003a3d6c7ad001d1ebe3d7800e8f531ea400747a78f4e003a884c3d70d3a1cec23b809f051a07ac30650f7871e1b1c3b48179049a44fa41fc83f10a224748ff50f18d6e17c490c50e98ed2492a1b1c76d06c50dae3b6836a86cb1db41b243698eda0da23bfc7670efd15e63b585788aeb1dac2ba45778ed615da2bdc76b0af518262f786088c1b17bc3064f658d4e3d92791c5f71e453ba63b88ee89d3b17d474e4e658d4a399200ec76f0039438e12a9298a1a708dc8e550d1809e4732865c259243942de36e91faa16b1b1490750b38eea470a855c04f227142a602791b2a14f00ec8d3412b807604aa10dc04d0435103e027840e8827013c209440d809e1032205c04f0815104602784108f431dc43d0437b8eea0dea2c4c7730b111e363b7878c816300e405841e98bf207a21e5c5f7079504c601d8130825b00ec09640cd80920332319c5f50c65429601d9180825f00ec09750a3807604ca309c5f30c2518c62fa86308c5f17d43174201807a08021f4c03f07d10f9e01f83e687db00fc1f643eb807e0faa1f7c03f07dd0dce3ba837286eb1dd41ba43778eea0dda1bcc77506f118562f986148c2f17cc30b47918ede1e423c7c76f0f1d1e2e3b7878a8f131dbc3c44fdf8ece3f7a7e0c7671f811e9635087a48f371a9c3cd50a18ee649b284fc04d2469427601f914a8f471e8c0075099881e17dc1e38730a12f1cc408b9064a1271a2413282630e62422e28f8521005941ce83891010b92440a832c68920c90aa60aa803705514196343809d2425413e83890e1075a4322826c4af0bb2140a43bc6bf0c451e763b486c5094e1e7489e8876a0431c7c3ad4fe18092013415f481f8bea086440f4fdf8ed61db46674fd78e8619443ad4fc585ee0e549204fc18ed61da46f34fbf8d9e17d432492829f1317e4344820105113e1e22184c9094d3d9616f8e1c9eab1d343a78dc29ea73e1c14b90b49dab0d6476a46118e8645c43084f399e720eb47a5d03103223d1279ccfd3031e40d279bc7210ebd3cd636386bf18253cae78e85ea9e4f05b40ed4f23885e10d41e54f1d8ada4a72777c18f032a3c8a76ec16302c21d7a76ac35700f53aee32c83570eb93a367b28fe309463f8273ec1a50bd5399636784e70e01387636784f10e0124161ac813f068513ae367865709d61bea479c83f10a223ca40dc7671035223e9398904906f1d9c75d477b8e6a1a6c305c7670ef504862fa881e80031e6c000405da1363f7418490e08003048401f87a5003a017400086f31c3a223a000c1210e72017400085f5007e1e9400e860b132a266434d8e7d1d1a268a305c12100ba000401f87a5003a20dc7748e6513f20e243058abc9ccb0e34766483780021a2401e803900ba048414482c70e721d9c01f87a500760e1c7278e9b06120ec44238907120a20dc3bd88350d3627aa723c039007a0a3251ac44b229d23060c98e6680bb000400e805d00d648d4344872d072a39941a44001824200fc3d2801d0002230451a86f31c3b39ec3b389bd12ee269c34d87351db92b4636786fc946b23043b3803f0f4a017400b806d0de60bdc4de89770d361cd41c68a351386192436586050c5e1bec16391ad095a102c3bd8905120e211c1d8834b072a47da51ac8c10de625dc1c6803f0f4a26f4492c7350d361de2460c6f3111f3a344e6477d8ece1df241ac24d22b5207e3248e9c800304843b3803f0f4a0004460888f106a26544f58e7b103d20d60e481210d361ce43b38039007a39ec73e877b120624144898907106a211c1da82c705121814124915b13d9223e000801d111d230600e8001124a00fc3d28abd003a0004460892583623ba246cc2690d212306090801d0002391c447c2f700d2019c008805d002a005c0358259072a223c1bd821b03b61924365818b0df646b427b84ed08c900060908767007e1e9400e8001132a3a3455e838d103e23044f5481f8d8e00fc3d2824d05ca0d8c41d883f11d2214440f891d247a2adc3248e9d11a3181410182c70541230601d803912b60e547aa47bf9f7a3ccc0c990288f031b3c27687008c0b1924235c6cb0df9) (ReplayFast.packedGroup 6 0x3dc284807905c150ce34b932ca8630bbc1a0542f8dae0864318542d9156212aa15c6b10e921e42a14c47d091a1a42a13c229006a010c0a69262a84b055407e94238a7204e2a10c4b70199044e089808f06de0632a0fc8cb0f8950760898730a83703f4093541985de1cc2a0bc1e5040150563d494138f9602a2a08c0030149503e29b8570a81b041c096433386661cc2a05c60f07d5502624283e6a80f023c05854058fca234aa01c80f1015500603f80b9014e4ffe95b87d2a7fb04949da8138a7f70bec01653d9a7b21f529fcc10302fe04e43f487f28f2f451c8b38796908f211c4229161228e1e5a9fbc72d06894fd63b693f3117e20ec48c8796a7e71c3c38b93f1a3fe4fbe8b18362a7db1da48ff8919122e22fc44287090a654fae11e8200a417482c30553e982964f7408187d50fd204e2932c03f24c94f9e30783eea7cb145c2878d869ee33dc441a53e38e260d8a9f0c103026d4f7e06a80d320b94f7604380b8a7b7038406b8f6ea7b31fa409b53d7806600dc01a8fc290fb218c43e53d58f7a218c32153d3839e2e2a9e8c5170a1e362296ec73925b94f3e12682a2a79b077c0f853cb807e00e424b53c9a4a24f1e8ab85d0a78b0fc429f53c184b24f049c6516f8eea45ba9e1c16921454f063918378a77f47d43bf53bd85ee4e829ddd1f50ef94ee62a98123276f143c29753b58fbe1f9a9d9c6d50d214ec636391fea75f209c18853ad82460c429d5c4c91a294ea61159262a6eb0bdc1cb937526ed4e9e1bb86850f414e962a985cea6831a749a053a380de0b829d0c39304be0dea9cfc44708ed4e760918532a72b498c9ca539ba58a15829ccc6c718094e5e92987f6a72b226c2b053939162173a9c8c7410eb54e3e8498372a71b1ac41c0878aa7171d3c3cc538984320d229c3c69f0efd4e1638893838cd215d29c0c35526c54dfe04f8496a6fb246c4869164a6f71c1c3055379994613246485377872e1e829bac68506f54dce0f58314a6e31ac43c5536f8aa24b9a9b6c74526a1102636a84090c5d4dae0918b94a6d319c41b553678f3219ac389836aa6cb1b1c928536385de46da9b0c4092276305a9afd0e919454d76918935b921a4d6639b877ca6af1d243c548dd8db623729aac7410ebd4d4e17c821aa6a30d543af534f8cc6182a9a6c2ef06aa0c9a9a5c25505154d2612a82c0a68f1d2c398534584aa1a429a1c5110aed4d061eb860ca67f07fc196533d88961b24255533b86de1cc299cc45b0d2149ae3a5926aa66f182c8fa87989107220c48a5335a1260de2999c66d0ae94cc6046802ca65f1b1c60848a782f2229a996c7390c15454639c915124294cae0ff8612a65322d43cc53278c6a18c2992c44b088e33da991c7390ef94c863e18902a63f13843ea52438a1e490a98ed2930af14c6e076849685030a0434853198fbe1eea98bc1ff262b1ab430b53138d560faa988c7372386475c77b530f8cc2182a986c2e506d14c2e36e8690a6131d3c2a98799260f455c2e7530584b20dca981c2f10e614c0639b85530efa4bfe44785cea5fb1cd430552fb84b242ca974c51125d14be639b874f0aa64bbc2e752f7a2a215d4330866925eb244430552f38e7e4a9a974c73711ee45442ba891525d14bc648483f120994bbe45788ad0f66451c976c60b0cba1e52975d1470aea4ba63348794a5cf18d43ad52e587e218ba971d2310aed4b868fa860aa5bf1b5c31752dd824614cc305888912194b6e07582c0a5b30efc20552d78c1649f41b252d58d3a154c39d850f07ae14ac2378869110d4b4e2c891e6a5a31b4c217843d0c5d4b3e841908109463dd2966d2270ae94b261ec884300b54b0e35487470f114afe21784310eb54aee84290810a72400a308c6530c210f9635583e522f54ac64788914a3db1aa48f652ad87ae454a954c741230210f43af51838886460a94ec4c709494a66123865aa4ff23dc93f52978a764a3c4515283844a1382940c167025d49e68cb8578a4e70b941b2526d821204ba89cc69d2271454e8a98ef6a4d707fc193525b922a489c77b524ba02614e488952378462088c43b523587ae447a47bd2270f6623da919c3d70aa6143c39d852aa43b1e9c3e95219827247ee3f287b0a3db1d1c8bd51e78d5e1e228edc7511232245c465928f0aca14ec31a85510ec54756303852b239b222446151cb8b2a1e228e1c69f0c1546ce357858f0f1146c68eb877c91cf132447351a78d3e461c8cbd1d70c15464693e8366a31f21d4452518d8d5e1e2a8c3c517230b111c2ba51838ece093491951818e821d728b6c2450cb5456e2258574a2a714ac8a5c885114544fe31a8606a27b09143a1865aa2730f5c3035137849a0daa885c873209b4a3c29d4f898f461ec277bc447229d2b36018918c94e71d9c96149138ee64a5a2bec76d0af9241e3b3918692031d9c8b648ff8be63e2247ec5f123d923ee27e8a7291f3111c8c748a78eda229a47bc767232123d63b391528c2317cc30848ef8ea249aa474c04f2361239e360913691bf11ec82648778be221da46ec771246d21ee3ba887a906b1db441a48d380862b322b2c5f10ac90ab602682ac918b090c77b489f8ed2227a45ec76b24f104ce01c813286cf1db41b346078bde181a092c033024918862f8862083e700d40f941f1806a07c21edc03707b50f6601b83d887bb)))) (q (q (ReplayFast.packedGroup 6 0xcf60228f79008e3e3471e94f50a8e10bc025833d06721d743159098a9eb0114a7a8f78a9ef3df41d68f7ea9eb0ce43af54f385fa098c1b954f189ae13445df54ef8d560f8c30b54eb8d660a32a74c0ef01ee125a98dc0f5263549c60798f268e0b145c2bd43058e0a2bb41828af729d62bcc3828aed29d22bec1828af729221a9ca648af90d3653bc57a85f50d963efc32494ed0c5e46b457484c707e2110436284a524e2182aa77d4c915f253a457d926f122a1ecc3bd54ed8d96192437d54eb8be61d0c7eb854122dd53a638285c115d9539e35194e586fe4d5a382c30515ee1c1457d94e3873a3ba2382c7050e9e1e5448a87b329c6536457c54e38e9e1c143ca89150f660e041828af729b22be4a70c6a329bf1d043c554dd8e9e145c97b54db8af648c448d90b4a9b34d6457554ad8a2e533a382c70515f60e742e1929115d21b0457a47058d8a2ba42dd8aef060a2bdca4886b50e0a145c97b8af90d461b1457486bf15ea199c3328669125215d44519231254e246c1718799070e1d04324812109d61814482875d0df603dc8d447058e9e52b2381c7050cea1c0aa6bc6a509ee1beaa6ac5f111dd09963978264a9a7475c2bd54d1a44e456aa67c60b299b475c8ad54c799ba456aa62c7b328650c16a638aed298a2bbca648af90d2e5244305830515f6145c48192530aee532e0b99374a9931d049c654c7860a170457d50758e8246ca833d05d20ea0e9c83354c5860a16f457d54c39116240a9d9c90b11561b9a132c5230a4a062c1bd826304ca00b2970d2e123fd31e622184a4924f18d4373466d840621da182c30515e244fc57c86970d72524497a830515e21d3c1bac5ab15d90c1635c83050e9a1d3c57a8aed06ea2be4a46890324a61d3c57685b7124e2bba1bac2f70bea24a449687750e82530c8b7909315de4ecc918891b24a20e1c1bd81871f8a085c84543058d721e5448a87b3291a2be448c88ab10d20e041828ae709ae1a6437682c70d620964145809f08ea31e42238ae90b762bba182c6b90f2a245491387b3291a2be43a08381122e1da4a488929125a1dd4357879115d6163c57785110aea15dc3368173254e0b8c1ba8387060a154c99a8aeca98714742fa94c18e8245ba9d9c929125a1dd4286872f230a424c57386af276546ae2fa91aaa76717d48ad857515d211049d954bf8b6e165aa5ec79712061df2a5dc34b230152e61d187a0925744fc57c49278e221d3c8ad8aed089b16fc574430592361ed448a9161244e245c442913f15e2524449589270b9e172ca5c81d103a6136ca5d844d15de0d3428892630aea14bc2bb87f50ce2113c08e830506c605f2a5ccae312361ed448b8885227e2bc4a4885cb09ae2b9c2c78aef0a2214bc08c9380889b246c3da8915244e245c442891911561ae43b4913f15e25244495892729762bbc28894b90b9e172c2ba852f03a2074c26d86610cda113c226811d0dd24a9c16782e71f1152ee48d87b5227e2bc42c78ae709ae172aa5cc91d0f6e246c3da85cb0dca0ec289fc741227d52de8ff866b06c552d608a8526a96722fc3e254ada6ee2bea89fd49125a62b9c57594a90b1a2bbc3b58511088e52b43c5913f079a0f5c579917b0c2e15d432381eb114648c457a88270be24e34572838315c60b9440c830f0ea20d2c57685670ebd44fe9698ae7295216345778aeb0a22524489f86990d3a2bdc57991530aa23f5a89fd4a90b1a2bbc57592d315ce52cc57b84470a2252442ba9153114a154446794911fae1d6c89f8af2a9674b4c57394a90b1a2bbc2238aeb0a225244a5994b515e615d48a988a524621544434891b08de132c574875b0c8e2bd493785ad15f552d6a4886070c6a175c3ad54b3888e144445d92530ae952c695b80a4a95f233c45254ad95d64b4c57386a915e60f5ca54878722e243eaa55c60708de230e43588c2a2e30fbc21b9170a9531ac43c454a7886e0fbaa52c6470ec1528e1fc90b51232528643a84a4a93f456ca4ed231121a1dfaa4dc34b0aa21d7aa4cc3a31dd1525e4f783b0a9271dc4a0c5491a9222bcc39d8aeaa923524ca488ae2a927524c57c94958706462aa49c73715d5524639f8aeaa9130b1ca44548f83fe1ab414348b7916e238aa46c6970efd522e1aa91c0a91307ac143548782d215c2995c6ad265552163d58df0a9071964000807aa90314243248410a8ff1d4c3984111821251c2087c111021e1cc2a3ec4530dba510aa3dc00b0006128c05c83fb0fb721843ed54798dae0af2a3bd4690f6151d6294947381fa04a224ec6750d06125a24ac49d0cf61252248c49109061a42a38c165025951be15c9442a8db187c105546b8d5a184aa34c7e5026d519e01880dd0f61519633e868f0931518e0ca80aaa8c30654093545f81fe063c093545d864204baa2dc5e30e0151663a58616a8af21843f748238a520eec1ec42d38f7a208c16947cf87b2210c3e75455a74615c2a29c48b0a15514603c80750ae14e8e03a93a2a89f04dc0048208a89b0b8412182450ec5512e0b581daa89310c4208544780e6076aa22c6750d061262a21c6b32689510642187e29497142403b81da8c7b00d431e8637149550fe03f80a90f8e466405b471d810e1c72082c105025950f607982e100ea076aa1dc0ed1e4d50e69e1812d0e8a0422905c697241550de20e84e0a86b) (q (ReplayFast.packedGroup 6 0x195c32c85ed0c720b1c13c82df05b21be41de85f90bea086c38f8ecb126611a44b189650c760eba499c71f126224cc31d830e9d971c7c494892d040e18ee76a8edd25661d7a234c2e50c6a09341c486c306c611a48b388450c764fdc49cc34b076118ee343871f00963b74932807b092e24e21dec5f90bea086c38f8937126a0ef403d46398be617e432c82010cae19fc3448701051200e424580f1016223bc00c86388bdb196432b867f0be6256c4af85ed0e0223fc07888ef0c733b541f945ed8be6257c2fa895b0bf21c7c16f82d900f6086c1decedd06b24fda045c67f0d1217b42f985f50e3e1d743ad86fb0dfa0d2c1fa93cb02de428c21c82c704f20b7c16c8207061e0ebc36183bd071220d441d91d3279e18e4045895b254118e67658e291d12393419b81d303a2398407e813700fe1876a5887e6877b24dc49a899081170e2404543af92c6259403d430f926224cc03d4207925224b403d408b8e7a0b9431d86390eda09343618835107620e48b391d3104e211415093cf06220c3c1d78045040e187401981510bfe074c95388bf0f7604041de808b0f4d54067768ee50b923a2a9f6c6371de94f2e16e82470df94afe38f94a89a5b1cb4696415f83b601d40af92ab8e5a17d42fc8343068a0e7c10d527780ce01a40ed523782ce428a910c2e506c52a8e21980f1090e142a550c5f30bea36646d186371b3d2a6e48a916106c923ce2f985f500ca018c32d42db871e23cc41a423384660b6a53ece25032a39224aac5f30bee19b621a83ea87eb0fd40b5806703b508ce119866d12a9282e0789452932305bc03d8243141525561c58ecc91df1c7c1fa8f270ebd19b61cf8a7d132223bc11983830cfe1a1c2fa85f70d6219b40e285bb0b7e0d5c4aa840f11fe131407b92371da929f64c888ef0e3e1ac43c4867f0d0e17d42fb8039073e19b40e285bf081e1314078848b0162006476a4991873e2642505c23f051126462fa88ef0bee10341c382330e3e1ac43c48793070619fc39585f30ede070c0e281bd0cda0d5c53e83592042153c94c85c50b1e428c4c882790e0228260788502932318d42f985f904021cac344872d0bea1c7c14494f905be2a6c5059097154226dc4c892211411282e2fa8aa31376264c50592218d7e11a253ec1bd038a070c47782330e3e1ac43c483830e561cb42fa92b3214615c493b81170b6e16542458955246e41924aacaa112aa26449108a7c8cdb070c39685f50bf219b495552b38e5a17d42fc807502de4aae10d8344a4ef06f40e188ef04661c7c358878907061a1c395872d0be617d42fb90a3022e15c42db859507d6125c9e580ad242648de5518959132629fc910c74d21ed23be1c382330e3e1ac43c48793070619fc395872d0be61dbc032806d00ee4aa47ed9171066e23bc3ad86fb0ad2428c95985c5073e07140de858f212e48dc04f874d0d7e47fc48c891510d24584955927724414ace33f8687256523be03c92a9066e45c47ed807304661c7c35887890cfe1a1c39586350cae1d642a792b3070617cc2fc8201070e1e4c34485ed0d6217141cf858f05c20a2404f92370e9a1afc8ff8919122a21a44659161255623bc910cd0f1b6636dc34e844324414aae61f883517a148de2f985f51bd231bc5be8d5f1b6a37c46018d251b1a1b143a78695049a110c091850f07ae4fb28b8c71f08764aaa7edc71f257d3ae640787b09cb708fc1004e3fa146393a336c71f0ebe460403882451e4e0fce7458eb9075a3aca119c38104660fcc76643f5aa0a512a1f9c66d1232232c2fa8cd50cfe1a2439686b1071a2ecc1f9835707ea0d240e082c48cdb17d49378cd487eb17d466a874d0be6334c33f85f90406086c43b90f10c6a3f6c66b43f38e9a1cb48c086350cda0d02119c381070617d466a86bf0e9a279c4f18c250be6334c58f872d0bf20e1c0e181bd23fe24644659171039607341cf8bb307e608cc3d887e507ea0d2c1d68efd1d6608dc10d43f5922e209c2f98cd3184a1cf458f9501026e38fa119c8cb0e9a18ec10281ef246e08ca1f9c74d0c7215941f983f5193a16fc65d4233859208ca71fcb1f1ca6396c0c78359214638faa80c11b05d20c428b8c1b11d150b6e1c0867f05b652e466d42db8cfe0b6ca5c8b8285b71ac4a8081790cfe1c7c3c494b905b617cc2fa85f70e3e37bc6ea85b70b76163c2098d2922e2364c1eb8ed085b717d416d8df51baa16dc2dd8dbb07f2359216dc5f50b7a170c2e082daaa0319fca8087a1037a39baa84c5f30bea541e03b80750cb5541603880f301da23faa81c07103b55406737838318ea0b94a81950124e60eac1d48eb31d7209e48538e2b032a393aa80c5f31bde31d439e871f1072209ca80831106961d7c9e18e4eaa073a2c0d181a11d9a19fc3968389181224148e39348aa03048c6c954ff91524a1c1b254fd889615e2a7dc17924e553e621d86f9273703dc284532b8e964caa7c5d39b02710cf6021833d1ed53dfe33a867d05813dde20d83bb0a520ffc2b0885b1135151e356917a867b0cf43a280451ef20ce47bf833d008e3e348528f691eee3e4484e87430ea63e2c8e485471f293dde8528f69008a3de419c8f7f067a3ddc29494f91f153dde0228f79135e0c247bb8743239153e619e8047213a3e32a7ac3bf07d526fe42a889a8a8f3ddc1848601137d) (ReplayFast.packedGroup 6 0x1e403982e0aba7010c0a784e083e7089430081df03e521463a186128177128c06b87cb0f8e21448cc83fb000e02eaae8c6dd09894f9e21b93e6ab9f183c10055cd81ea076aae5c0f10916501aa40c4b30a865202ae4c01f07d5563e0b4958f0259571e33a8685050d571607a8f26a31303ac066409b848a462204cc09b01321a42313c4672acd12d631384b508190bce179802ca8130efca0455c3897657060758502ab7f1b3c22986a50d212646172953d13220c42adec69f088e11ba981c775260556ee221846eab73482437655b7859a1ba2adac74125a54f66216840c85874f7408193d885770b0c34282baab671af415155b18c8e50baad7c91d24a156b63598492a6274c4c24c55ab8e460d0aad4c0ad2b4f096c04e48fd87f218dc47e55a5834a1622ad1d1472169504607e9410a8370524a0d482f86a251a441755a185f6045aacfc07f2b3d540e03a9502ab3f0344053559d8d56184aacdc26f0d2155761dd955cab33108c931559783be0822acad4290161564e01b841f24c5564624f93dcab1f006c0098169087201eaac6c42f00f5562e0439544ab0700c4070814b2b0556263ab81088f931f240535587885a12dc2055585a4c6226c2b1489d913a049aac1c04328ed542e078950aab0310bc0b685430bbe15c2abfd4370faa4f72ab5d56b0249507608a941c851f1fac09b4285850a19f4147557da8ae0ffaabdc029281555e61808128aaef4f64a8f47ef87fe21843f78138aaeb05b4aa0489d8fc622742b055738b06165aab8c1932abd55be21b83eaaadb151c100556ba8d21f72ab4c0ed01614d1e1779346aacf0efc21583e6aacb121c2815563886a15c2ab0c0dd08da029aaafc081014d557620c83fa900f052c4038138aa4f091c03d54118292549ca08555b80fe034405c55598ca21a8437e5529811a0394058432f865e1cc2083c1072a5150de0239436aaaf004c00d807aaaab004400c807aa37f46fc0965553821204b2aa8c3c107d1553e47888c70c49553600180a6825f04bc8dfd1bf02110c8e02383bb25910c6618c8200863704bc18d83230e61552e18f9280a8bf0544a2f4093863e429a048c09101261a42aa4c60f07d1502e21b940aaa8f0a7c05b5545894602e2a89c0332a25550e1dd861f07f9022e353808aaa8300e4076807aaa7f12c425e8690aa7b0e2441a553b870650aaa9cc6a122990aae15582b70d2154de07f83090249083640b820caa6b01dc097553380e601c41f5802b040154c601a814f008610a49d4552f8296040c4038136aa5b104420980732a570094066552982d204b28b9c07322e5549e9da8126aa4b10ac26092d8a31303dc8c45523855e086c01180ccaa4300dc2109262a81310cca04551f810e02daa8ec323246d546e143828d01de02c2a31c0d928c554661aa9236a7d3034c9f454c78a22531a006c6b10e3e00343c5551786aa4752a8ac149282303f409b4ea38e5a06b40d383489d3350447518e98aa27498c3f081269cd339a40c88e1aa80b50143d8551181b2543e04080a4a7d717cc2fc93eaa88f01dca23550d81c6035471b415d86520d0c082c15d0209542e24580b0a82308ac1128e8e9d2700dc01a8e92a7af39140c78e68a57f059ca064e2181b203847105277804204b28eece1b032a3912404c01900be02c21fac08d01990ef621783f48203498c40481d4801b0404006871f0d62175c3c44101aa160e0c93b800d0b8e1c7c358878925a6163491b875b1d16393c77681510be617dc1f691d5077a04047498e150a524af406c8897032a4adca0882a888d3063c07f82a8820304041dec5f30bee0fb40a883bd280e3b4c29492bd112e1f7ca2f8e6e820317cc2fb83ed08d2475491b85f30bee0fb49eb92bf16ae25145818b2d16a607bc34e8ed3088e054421092bd0552226c07f810124c615ec06c80e123b90ef633f8073077a022c31d550b8d621c7c00685db0f1154160339504833f068c0cf8342a963059485154538e3e1d7295fc1951c554ace0838130a543064406c8081014a1f263e481d4a4ef003438f86b10f121c7c2eb875ea3ab17cc2fc8e5a9d970b345784991a2ce20924aec021016124ce0a5813891df21543f548638e5617d42fb854f096610323dec3690ce215ea31ed14b0a5d18e634e83d723a911a62948ed2875f3b4c2948eec8467145c2bb408b85be1c02006d2bf04660e041c185f30bf21c7c358808b075e01cc0388067019e541431d82010eb64f0c1de84690f7a4f5c74581d11d363bd476985f30bea108c300822b170e2e144ae805b0c7a210c772800d0c711ef62f985f707d511a6033950508d10ef6033807101e203dc47f43af8d620e0c1c08233257e022c1de83af0c7645c421e95008c7717cc2fa929922da0fca1d7c3bd0be617e438f875b278611a474581d303a20ebc03c84151fb645c421a820127ae17cc77a8edb1da63b9474d8047077608ac30087bb170e214c31cc4d707b50ebe38f875b075e0fd476d43af8e3e1d743ad816f0bea18e41d7867f1dea187c752833523521e847668935071625c231cc6890bea018c035823904862644a298ef51d4a3b94759861f0dca2e322f6c8630f790fd62fa85f70a86103a045c71f0116073c2f6875d07ea3a2a2f6c67f0cb217b403382df11fe03c438045ed877a11a60e78e8a877b49dc477408b8116))) (q (ReplayFast.packedGroup 6 0xddab51c18b242121e631a83cd22f51c760b9921089bf035c26f871d10f10a96022804105495a8622188bea3071a7c3649182ad3f1b2445f5685a7ba055cb42569d82f2591ab4dd16724a614440bc9662ad3301340278632ad2f1a3c14456958c2a265240ac209102a1faab49c9090ef95a462238474ad1f0f5c299568d8d2e1e0ab45c1e1043518563568614a5374a6c0ea47c9810203640c887c8ad1303fc0925687806600dc2995685884e4c7ab25c5f12c955a0e1d48196ad03042409847af902e1ebab07c2f92c1d59fe26595baa69b1d149a6567d82f259dab3dc39f271159e608c852eacef0e241268366aceb232ca6a561f873e587ab39c2030c4559c61c4824d2cd959be295881991122062b36c1792ca659ae9498366acd314743985667873e588ab32d22722c2598e2bd96618ce20d9ab21c6bb2c85597e4558828acbb1b7422e8690acb7023c0c6565987d61252b2bc39f068d1ef692991670f7959561e681190a65594e0bc9634aca350740c6564f898e124a9cbd635272e066ab21c4cb0dcd22de45b86e6abc7578cb1a551b83fe590c012951aac9b064c299564b8ea24a9a993d1d311560a843748203264d592631a932a87cf10d41f356478a2258dab15c67b0d1e0a32240c2552c561acc12a85f3262e07fc240562b8be61ab498b962b2c85590601e80390509184ea2c96410c254d1e98b932b268e59161e19640ac874c5c9959641886e0f9ab1fc45309314cfe3a5933eac7b0df41c9563b872a4bea1e0c3c108c958e612c82f106fa0de297dc37d25f558de225857aa3c31aec8f056358a2258c2b19c259242144264678869221158c6223857aac5f0244058562d8c6a0d2c3b0562b87821a428acc6750d06124a859c6bd0dd1417e3238630a0af07e401643938726456279ecf3d20ad40b61cc90b29e7b3cf40c8902c90ff016c43f84dea05f417c7e7818f205d58a602784070059589e17b91f71f8a589611c821aac470864a3c56218a2215eab0fc28b2a524d221e4c3c90a4d4dae9b58c7eac3b085415d561b892a126401f9222ac331dac28888f091f30b6485b4673888e19cc45f9287114a23e2966d20f0a2e4b3448a5617a46215e2b0ac8d511c1584e3538700a167097c85956118da20b6435386fd050e582631a81eb2c11583e12e821503d14b5e3bd890322ce451c39a869b25ae58361b387132c1719ac8ff56098d361cd430455b78d7a56da27cc21703d113ce27c84f2a4f71b5ca1782190c6a49eab03c6d104aa0b6435382bd23920a1aafac9030cd657d28b4c25922d123464688120ac0b09543538690ac0744eca1796018862102a934c2cd24d157fe36186372b6d464e353845d232557f636382cd109e494293cc44724f157ee33a87a0abf31a7434a8d0693ef13f44fb55f3a65a49f441a554f8be2553aa41c65729054cd63ba9334a71f1dd49c754818bba520244ec15511390c8e20b8322905f0534417431b82ce0c6a849c775212542660279098a5871d2c96143dd88360f72adbc6972b6d201e0818806ab07040cac14f7782aa3ddaa3dc0d728f5528e36294a2a7e719949f951538a22454a956c73b255923fe33b88feaa6f054ca9b558b81ae562aaa2c0d72a89550e2119542a68f17cc9a35423829e508aa91c0e92a454f2e35393caa8c30544a30540181a25002411c41b104551d60a79474a8db0894a3655cf8482573a25ac431096956a622c95a8863308fc18c5549886e55229e6c21f2799541633b9504aa230644a88545d82ce5172a18c3552861535636094d4a7830e049e053df81ae4f7a9edc0e327b521de3a6887691a7052446945658e9a1592156c237055904ce0b2813295cb0c14572433d80820cf2a7ac42b29e90fd607283f4a62f1d2c98b52d988564b6200ec6790039434621590d0abcb1b7406582c4a9d70b34a4b42f5859a180ca1942f385ea0bca961c1ff262e123ca7551f9a3f2363c34b8d912586532465652c3a3f2363c34b8d910d323404961858f1afe2d54330865d0cc605e4af98d93071657941b38711107a48c42bd55f3a3f2363c34c8d010d2e36445aa92c30b1e35fc0bc86610cc657e41b3883d246257caafcc38911ba2f7a961d1f91b1e1a546c5869725863642240d44309020a22a4bc389292e54f2afbd287121e1df2afad16706c557ce2c78d7f2be305e42bc51f9a3f257bea4c8d92a6af0e0c9ab55eb9b1652f6328932aa92b04141a251f996aa197433191f9195a5254af5871305ca57946248d7f297a3644af6c58f2a7552f61c586630cba57ac38694bcabd70e2c32e86930cc60d8caef883b0e9a474c6c68121103e080c5ef82a1058e1812a4ad1f9195a0e2c680869d1b16525462482e52bbe1d346c695e98ca21e9436595e7aace18baa4acd010d3e364434e94951b1547e68fc8d010d3e53246c851f984b21dd432e94c91b221a6c6c585f32b7e34e4328932b18921ce4af38d7f08ae47e436886cb17be36341c6874d27774eec8ff55e7a6461ee4481925322e957961c58179107e0d9aaf1d29306d1578628391feabbf197433193f0abbb1b1c1c6824d0f2e240c73887070ef939c61c686c7049a1e5c48191ff122a45841b1870d0ef926fe1218e7087bb053c1dd853907ba26fc2b055d982ce5762acec3e72b3a0faaaedc42d09661042aecd51d2aa5575e0818138abab) (q (ReplayFast.packedGroup 6 0x17441da84c7058e1c02bf7c2cd07695fb692888f712295fae31a84f8afd31c2c30557e78046009c0c657e58b82339436297e38b7e3282bf0c1cf16455f7e06584c4a89f1fa4409944eafbb01fc05b45858e6250742c2818cafb71d043c457d9886a00fc02480e9137d5f5e86d8fd10a524352bacd07d210a14a47de50e78756439a98cc15501fe4c62415c3d71bb51fd6bac882a8f5b1eb43fa817ca617097c98557d58a2e456abe9c17929f95f46455883aaf8f1a94be357cf888e22fa9e5c2dd27951d263b78748ad63108cb5851a58ee64692b2ec7732cb902ee20c80baa8f71064a3d56f78e9e418a9a0c73b268118963a68624ad971a94b7b53458ede4d1289cc6892d9513e639d913886330be427c41e583ca0c627c5c14f1f155f3635286fcaf971a74bdf57c9a51620f2a6bc4390a05197e28893330c16197c33092a71146453aa22c4f709321254a2284552ade535abe3c4f70e015ef603b97bcaf8b489c45e57c38a22143c6d846a98d52415abdfc3d72f7d5f06037850291b7110c46d57bf899256eabdec06f0a095eee35d84d10dcd5ee635b86e6af6f021c9fc57b5879a18d48f657b3a4a628d29fec0fd27f95ec61268362a3c31a648f057afa6ae31aabd6d35718cd5eae44c860aaf5311746f443e9877e0fa29b4d161244e4da2bd3c6351fcf1a9c7f357a58d9e1312bd1c4c70dfd5e8638a9184af3f1344376579d89ae1a64376579b8d721b9abccc7730bea1b5c8d24d2f89a234ba322cd6b0c8a35ba63cc4c918f14ce63679338af2f134c25248798dce21e4239579582f20d929b4d3690af55a8634f96a0af2717bc34e97918eda1b1c12688be99eb134426b8cf49bd31dbc6f4525ba4b647faa68d4d120c54d5e3589356857f1b7415f578fa2f2547abc6c6dd26915e2e12a86d105b20af2bc4d287123a20f4918851723fe19a42bd5319a63204a215fc0cb057d5e1e3518780af0b05e4b18578389a2172abbfc6c51881418e36291fea0671b1cbbf4f479e8e418c0c89032af0319ec34186fc84ef099c13b8690aeff1b145eb577d89ee1c0ab37c5ef07ae59ba3a5c3f10949184e3a58612aef7577c9705775849a5dd26f4c6dd268934966f483d71a495de68b38834aeef0f34add577590360d8aba1c6cb2e855dc633a9770aee71a5c3055771a88a126c2198508aedf090c8dd576d82463fa2bb5c6b90d8a3582bb4c04b0092071a9d7d3af1211571e3978588a79708fcae393caaecf14442878da6aeb7048c3e1975aa667242448192a724a64ccabb2d1c32ec747d485a5761907e0daa9a7d1610f664d3c1b157438d425d0abafc43b0a055d7612688d4a91f0954a47575b904a0c42bacc8890a5d5d5e3639755913e5d4e283920eaea31ae490748ef91de0f6aab4c08f2ad15d3ea7a84928f231abc3c8574d831e3fd29f8c38f0d8e09349f8574b8a0e15daba4d2a72e8f228c2ba514b8a5e452c2ba574581660b12ba1c6450df92356364844311a95a7e225969ea09b413448b5741898e129ab9fc2e52e355cf6353828887c70f8c1e554b7a28e459ca5b46258d7e1892987d30f2c4153ce1c994f304355cee4869322a32346443be573985ca4c849965737a3ae4d0ab9ac695117d548e11b9522ae635cc461a53fb85f24feab99c39f21f1457e1c5915eac230954b08573198e2132c61f4613a0ae184ab97c7d7016d5cb6362844327e91d263a49418ae57167488255e7871a4ec23d1c6cb0f45487e90f8ef6a8b31ab4a2c47a38c8a579c8bd41f185da0bac3d1880b03e1581e1cf9606a3971d248e55729a4623bdab26c3d72c995c9e7fb91330a52447ab92c0ed28955c8e0c593a08f23163c3c8571b8ed25c6a478c76d22c223c2b90c0d505855c463639710a3830e7c8e0571f8ee61b448d2571d85c60d8ab8cc8392e315c6e9f9871b254e4a1cb8cc917296d4fce33793f2ae2f048c7fb5715ae12336cb89c38d17655346a688914ae231b145e855f7abee20d29ddc6c7071a4eeab87d10321f614a47ee570d80fe034405456058da25812b85d08721de0eb486e570987160e24604570782465c1687792371fed5c0e8438ff7032a3d7ab80c1790af95bfe41a8c06adfb09641bd48f1ad7223c2b7dcc61146a30fab7cc6a509ce58fab7bc4e708a6125a1f7c43307dd5bd61eb8cd2ade7170c58056f1870245a2ab5c0fd029255aab77c3272bb20cb2b76c0992ca15bae1d191f6add3170c64156e7826a14f2b72c8b10ba95b8e369862ea68b1ac40069344a1670b3485956e1886a0fba46dc8db2b755b7e45588b2adbb0b34b6e4cdd8992337477b56dd8d7a1bb282bc03f007a185a309d0570c255b6e31a8408a55b144495656d983c20a22b6bc45709315b5612c96a2ada717c4360844b117d050e0a18521022d5b461cf90e2ac3f1b4412a82d92c3d5956322942ea8b307fca2c9655267d5b3e416890ead9b1c74b2356cb85ee0e5490881871392060c90956c98e3a58d2b26c90324a658d42888909110a242c434964d273d5b1ead88dfead8b062cb1c56c3873e49eab60c5512d655afe28881790af54a860ac92a0ad7b1cdc3b396bb8a1e592ab5cc66f0e2e0d8ab5bc1352d6b080c1a456b38e8a0d543b056b18c020f6ab57c42709c15ab639085889e63064c79856aba96241b2b54c3d72b755a9e09189ccad4b097cb5143778316) (ReplayFast.packedGroup 6 0x26c2518c3952de261e44508fc50472005410d825931021acc349803d30fe05cc51886352686229491888cf121a620cc42c73b09f2182c50a4a31872a5bc4c3c85b711423f1411c801504360964c4086b30b361a9c349803d30fe05cc033806d08121414c4287330eae39f49a188a5246221a4486860b155628c455d97cb142962163ba82f7072a22847e28239213e005410d82592de2620433a91a30c5d620e55d97f5141962060338039007a0a2400082e0b0ff1ab43238850b0fb1c843ad587980ce0e5445082f7028a4e84c3c85ab289561e603380110b7e61e2c3dc8cb10ed61e606681c6b0ef165c88253afa75e182ac3ad3fb0e6161ce32b865900f561c6843819503223fdca069044b0df49bc5915867a44e1ecc8c2870b2385499e03280610ae12766367804f0092114c93349d593b22754c33806100ca16fc2b8586d8c8e2c8ac35c443294561a67ad904103263fc24ecd86713d2018403285510ae227642db89e1146a494c45691f7126d479e3a091e6b0cf619c2d789d4b0cf16c42d585a513f6277494489e0b0cb112c96644af8d9e19ec25786fab08f1b5c10c9847268950b6166942d2db96006324862eae83461c666975119a15b3e99196cf0625145635382d921c61c0405997408a27166488a41ed8e724eb4b67877c81470f3498b40a1824660fc48687ff0336028405181971212221448588cf0e6e1a7c1eb980126824b7429a822b085207b4289851502b23e22c31c2f90e61618605886a70121617e1d590f8ab1b013cac6574584065d12c2ed3bd04be1b5c10c938903660b12c2dc6c7106d5e263a79788b0b3145c3a794d0aeb71dac288873f2eb5615e39f93acb0ab0d040da8344ac17080c9b4c8cb23dd463e22597d5231e12aa1b5c5172f124da41b589152c1558de28b9636adcb2214b725853a47a485c43b5851885a103ac27c63529a947be3a891eeae6b02cc25556618a1e1d3cb8d52f38a224bca986c38b0e9e145c0bc857b2f12598240dc17926191c5e2f797348e2b206c1b444798e2a1c243878717120d11c623c866108e16136a9e97d121654fbe1c58837906e613438693eeb09b47fc3838836b0974a4410d52fd8d3a4bf2c24d231123622a4943981ab08f18cc31883c52c01611610c95e4a3df1b048f758438e9e4bd2c20c73f02460c4ac1fc69f265960f68a39200a67f0df4b1c82f1267e4afc9355669811e00b289bc7732cd120fe38c8711071e20fc89b583b8e321c44385977b871657d6aef977b2bea182ac1cc745007a00ec19556ef8e8a5bbaa16d42d076960de38c857a91871a7446184f8aebb1db4bae58358d4a13dc22b858b092560aec1584f8b0671bec37e80f70a0560c61249210a9d343543009094a36b01cc8da94e8b05f37d40e78b90b05b0e2c970582b913248e2ba7c6a508a6032c273974f2ba14bae92992ea8a0f28d42839526b053233c27c58278d8a1b1c5d5579388865e4a5f2c6b90d8e2f92c12d42f17e5608e4819821a2ce451cc0d581f871a4d92c0ec38d21d1606e1c593e2b03347d492857bf8d361e0a461c8c32f7d4ede2a993b6b02f0e3c92858158bb61622c09d14f24624df29f1d2510f3219ac9f156b7ad6e14fa46dc3d711b55a7e126969ead1f1444b4758118c6e445a96bc38b25ad601634a83d7300a48e2c07c74f25d1603635c9250b01718dca6a580989a21e0c447917ca23718dc88d5807abaa03dc2825805a41a59fac01d7370f056006bd584f8af7318dcbdc57ff8aa6436abfec5110d36533abfdc511299d5fe6b3a88a4afef125c2ce57f5ac6a475c91c57f38d8e09341c797e594ee4d62bf1c38b2bfb47fcaf0d1f526b1549e3628794a5ab578444f5289889632c2672c6bb0d7a2f62671c90b115656da320c7430c813386328870299ab132422192d48c831b3461345ed8bda1902665cef7295e4d0265fc42f081d328616691e0991f1a7c3888707232e4612613c6a10ca255647eb86110df64a243ae4bb78876549a591cb2319aa338c5db95b5191d2ede5db8ccb088e2c8c66a8c27197e16c42d78ce5194232c636292cc976f2c8c2d28cd49647309c65f97e31942170c672874f164616ec66591872462246c3cc83871962111c96686c7176e032c8714cb1afc632846138cbf19c232c4afe88ac99632c8c67084d7184e32fc8be8cb0afc72c8c6138cbf2fca332c8c39253115a5f8abf2cc27197e2c8c2de8ce5216a246c3da97e399625f86264917cabfb451cba895fc96472c8c8a3925319c6323c6138cbf19621d048d98ccb146a22f46508669241e57f62e18ce4a5f30e34afe51418e7e4502591ccb1115a309c65f8553164647de0e785ce99c7309c65f8ce323ee3354bf18ce519625f8497c57e399c65f8ca4c8ce0afc71a5c6138cbf0b8616f46508ccb293f145ca4f51f7a3ee16c467251f7984e32fc3a78cb10b4a4ba46654c27984e16ac66a463d946a048c288863c984f5fcc8fb855119625f8c2e08ce5146a144491488a32462221448d852f21d20e1c0a2948b184e048c59151f799625f8c2e08ce52fca5fd4397851d199628d491488a32462209c48d90e90f2a0e1c3898145291647dc613834b275a2c8abfac5b7199632c4bf185c119ca5f942258a35114a48c443a891b21d20e1c0a2854f07e20e3425284ab176e134405990e319c15fce2db8ccaafe3))))) (q (q (q (ReplayFast.packedGroup 6 0x34b4061872d04f213bc1a083950c0d23064608e428c0f1cb40618d2d0c0e60e41c241a9818617d42fc8e3f035208dc16c821a835338fc550872d035138fe06185f50bf2589c747823b1c7d3a3e33f86770df938fe955821a9a5b38fc061871f0eba00f4696867f0cee1c7c32b865901161c0403d8edd154138fe7498e3f1d1d3a4e38f875e9d1f030c38f875d0df20fca301c71f0c6a180c3ae4e3f807a10e4696872d01ea05b403d823530f1272674786011d3d181e696872d05b20b7413c909f0c0e0d02301c6350cee030c33f86fd058e0d2c71f80c30cee180c0008e928c071cb42f98abf13920e1c301877a9d27030c31a867f0cee1bec8b880f71da938fe31a80c30cfe19dc38f8ae115be1bec37e8ebb0eba45c407b92c095431cb42fa85f906860ab49fb46078d121cb433b828909de0b6416e834530aa050483244ef8d1219dc14482d905ba427a26cd7ab0c0d0c1e35b86bb1ad9030e9d785f30bea514c18385c70186542494c875906aa545c20a843b086210dc74984ef1d363bb47728edb1da6011c8518e4f02aa14a495e8c53112e226c0f7885324c6136441144ef8186514c2f985f5253210dc1aa87592a1217cc6cc8eed1da614a471f40c3a8a60c1c38f80c30eb6623477a40c386ae19fc343872d0e4a17cc2fa871f157a2afc6fe8ef5204215b42b38f1d213236fc76d861f07f23a946b3909f09de030c2624307a8a617cc2fa830725321d64c44843b3116514c2fa85f3060e545c94c84371d2610c420a835531121d6431a93af1bde2acc6fa8c750d2a1adc7768e9b1db607bc0068dfb2866242c45586e905a22a84a258e8a954305641d595851d9a14e419b8e62860f4ebc2f985f5060e37bc9f68df4860f514c77a9021275e17d42f9988d1bfa0d5463b8abf157a545c74d8551001a3804a198739121222149e98ed50ad236fc550850f2d7a0c1c29753d38be654149e98e8ab11b545c74d860112aa3b4ac45d44b2a01514e396871f28a562262f985f5310f01cc038865ab10717cc2fb956e835306a41a058818dca3aca832c1bf20c9615639685f50bf2086cc2a52ab8cfe1a241cf92ab034e0b02b13c72d30f14ebe56c93af227233a29d7c72d0e3e4ebca29d4532c4e1d7c1a08345087a06a431d5879868206a41a253afa75e0d5463f53af8be637fc0068e090d360c04172873d06964a7c9d75707801a0e12b82c3550d1219dc8ea8286ad4f1d7c21e916cac4f17cc2fa871f04761d7caa2c43d0cb553ce21c85088a2b1b4428a536bad4e25c294fd36b1b45424e2b393909f8b32045cb81231b49313633e86850df92fe62a783f10c49258e21c929e91431a5c9164625a4de485c31243c5839e421a131c5ab173a313439b89631f8a16dc1e28259242205cc13182150efa240c92991470b7e4d0c9378d55303a2fe2131c3951f8a0bdc450894f22725bc40a2948b04b248440c181871392422c016916f0e861d5c8e4854f034a06ec84e840104c63b52626c39505ee16dc1e296f1028a09649088b9d02e616ac2cb8c4d212650960e781a5210d258e12c92110306061c4a7913905ee0e544e488a11f8a051410b96292116258c8b7509396ee4d0c918891b24de2e3cb3d981f15f131361ca82f70b6e253c48291392de20514a458775025e2e742cb8b812e2e31ca5cec2f7072a16dc0a2948b078a5bc412c921102e622842d5909306962e746c88d87039e3134a7e938f8b7e34fa626c8a924621edc48d83b324de0e346ce967b17cd2e761ca82f70b6e0514a4583c504b248440b9938f188e22d490a926f246231349be967b071a2e729c7c2f7072a16dc0a2948b078a5bc412c921102e622842d5909306964c8c481890f24a6451c3db938f1afe073c1d9838d17ba4e249378d82a71f0f1412c921102e64852849cb5316ba2c0c39c91b124293e2e3a694d09eff0e3416690ce9e77421c89985c9225d25ae4b590dc92c71d5c2a743c5872a5bc41e285c1072a22840a2948b069616dc2d58da51902165cb838b96878b253c89c839511420514a4582f7069627242db87750eee16fc2d58963078a424c9c791a3242206940dd85970eb644ccb82912920363e4c4b5942521ba1fac13c94f90fae3d7c897807f2a890f163ba82f7072a22844a7913912c616ac3bb8145291624147e28239069627242db85370e421d0c2a794f5078a01ec20a859722665c1480d911f01fa14a47c5496b9e7644521e2c77505ee0e54450894f2272258c0a287210a9e1d0ca7a948b1f8a47242d585bf0eee01cc4b5851304c60694b7e4263929e0e540a281c7030e060c1319629078a589c07880f71efe0a22289c02b042e10321e2c2f7072a16dc0a281c70b2e060c0c3894f139200b4b1483c52c4e0b5c7bf84930a26437479dc3ab210d098e0c18187129e3f141ca88a104720dc4131962929e525ae0dd96fc92c71d5c8de494f8b6e258c79d894e92c753240a2839505ee02849c485c130f205cc79d896312d625c445a926e9e775324c3c85b7034a01a401c85ab0b2e61c47af4a31807600e401e8fcb1e7606548284921884647ea050c3951f8a228411c85c106960514a4582592de2620435380a114ba294c4d6898314ae0e3417a40a1872a5bc4c3c85b7028a22847e28239002a086c12c98810d6600f4c3f948b02e600bc5188a8f12422a044a78a050142) (q (ReplayFast.packedGroup 6 0x57c0298b1682bf4d644819253146a16f458e40538b7261da007c741164e2c640078b2900a62c5c2d385a11636603c58e40538e862c843a08b27001e2ca43bd8903228e42d42d58b1a801f1d0c5908741164e1a6c58c87330b4616b458e97fb162d0026731800f0012382c067815f001d01462f3944a8013003c00481a100a6033c02841a1834e0f343438677092654a477080d71c71014e5508053001e002401c81a10415014e0078009019e069c1e686870cee1c7c0b2805328e20084058849303b617943af4053801e014ca38420baa1a38cc06b8eac80a7003c00480cf034e0f343438677004202c424980518bb6512a007c00901f61cac396855f1cce040c02980fb0abe399c08183ff01f6399c0048039019e083471880d5010e39dc13a8eaf1ce60144007804f275e10b44e485dc80a317e410685f5055a071a007c1a701f639fc1dd8e8900a2015401b8e751d2a077c00787a710c22044aa180b50415157e07d80090bd2157c74045e981f6035c0718e3110f639da2afd5cb1d090ffe07d80090042542c74240539d02035c0718e311cee083413a811707fe03ec73992a51cea014c18093cd28d2202a1ffd2371541083601c85f90bee4cc2004ce2b0012036c0688e3301f606bc73b40099542157c71580d101f6033c00492a5289638c202bc529282100266968eaf0bd217749d78e2b01a203ec029805700aa069c43188951d0639d474a8e7f077614e41ff87ef10be002410648959d4638ea431ce2b01a203ec3968e5510c638ba2eec72b0bba153a431c1ad069117a62af80cf1e4e03ec745455f9c5603ec2af88630bd2178c742455f9c560374395855f0a9e169cb348ee48abf38ac07d889b1a5a22546de855f1caa179c72f4dbd9d06179c7754895834e0f3434386770936179c745455f8b8e036c06880fb00a6015c0d385f30bea382c7188e771cfe3abc95283bb0a723a541ff8d131b7a21641eb88950abd382e2f38ef09a5b38ac431c0db01a2037407d8862913738ac06d80d101ba03ec9d788639d0238dcb3a8eac8bbb10b443140fb80ae069c06c80d31a5a03ec7108e0b1d5e4a947148e171136387c1dd861f1ca6383c0dd8e11020638542ee83ff28ae24ca2eec89b1c3e14dc29c8e230bba10e4a434e1581f603647298e0f00ae38840698e0b1a5a4a9470b8eaf1c52226c70f861f1c2a069c1dd8049019e383472b85391c4610e44e44e57aafa234a70ac1a70be617d401e8ab70c023852729c0fb01b2034c0e08e0a81f734b407080fb04f23af270cc05300ae386207dc0d301f638ea4e4c9bf1541226e25b966881f703ec0868d2d10f71cb4952889a82f7069c1e68e8f0c3e272207dc049007202349098d2d254a3abc13a8051019e1cb474b84bb019a0a4443d8ed12cd2050407d81a70d0e1cac2fa8e531cae396472e8e612a16077c1dd946d164616240bd8810acd317d42fb93d89da334b47578ef482f7069c01b85f30bea077c30087a702f6375a757c43b2cd13a5e696808d009200e4909827501f6542c74b4e199c3204e2754c3bb07f53a8602981369d2f34b4952805300aa033c74b8ea103be12ec0668291102b205409b4e198fd6216c1fd4d2d81be03847688e191d5a0234a858eae845708bc118822b1a5a3aa28eac41924c53a4620e92629a5b1a2433b8e911a5a4752bd5d1792a29557e3dd92b725b70644aaf5265848e49928d4c67f0d1217d42fc8239043646a419a80f725b55c165a88b5907f22cfab53ce6b031e392270cc0df01b2386294dd29b2a3d59d69528ea29da70e2c591489b83720d223e6c7cd113506862fc85f7009202340d041a79da62554b3a41a1805a1cac39681a70342045ab3aced3310640829fec14927f91f6640b87d8acd317cc2fa86f922d9589e2878532ab9b3bd4c408ee4ab0b01840ed55178bb6076a955c5e92b89136639a869b09b10436025810d25554ffe9ff80a4a9871cac025804f0a9d4cc60249330a8a7088c1a853f7891616720c0c7f103014fb633b871f1c7e1e2a9f5c1c10a9d4f4e0b295cca75f17d42fb9850a583122c2ca52bda56e543a955c5f90bee00e4b3452a5846e0abc84f51c78d3a52aa84cc07f01493b7607f8edca0cb14dc46943298e5a1c7c139832927d53f260a682c29dbb0544092484f909e48f2768c0d301be38ca766c6870cee09e424b4ec58be617d438f96a70eb93906720804d0cfe1a241cc92a51c813a9698f951e9c831cb47204dff8d2e1a6c6ff484982da2122730ce591cc2187c72e4e959d2a39fa74fc16b238d3a5673a861f1d1139be7378ef49d1f3b443008e949cdf3a9430f8eda9c8327ec9d04e3f863e48da569cef51da6180474d49fb8306061c90944699c9e11a473748c1837a0de20d4c2470be617d438f9299258e06a2061c00d0185180e46084ef832a0644720415fa896057a0d4c67f0cee1c02061c4ef018619fc33b81a90c0609e437e46038c063b120d4c4ef007244e44fd81a906aa0e124fdc4ef01862b4c07782d913f52b4eb8281a8875f0ebc72749fb83520d5430180c30cfe1a1c39586770bea1d6471f86f90096012402789cf15a626944fd84c50a9e54f451b8a7b2cea20ea277c4ef03520d5433b86892a2e3f22721d4c329a938fe1ac94829a5b0c7414544ef818619dc0009138835306a427783f28c0f08ec10d44ef9d8e) (ReplayFast.packedGroup 6 0x18c43178123012a276c14c92e10e221c4c96e86012d9d276e01d803d007e3d8c3008f6693a31acc34b8039007a00fc142962b058e125c26395b92ee5261e38786f3134e5fcc4d646a98d520282387c42b0e1e1bcc4bb470f885625ec53694331206459c17280a10d661b840338039007a01ac4c3836304921c3a4c3c42b1cf51aae39987370e6a1aac524494f8856019c01c803d00d61acc12c870f85c20a22050c9d1071a261c536842b0de61c3c4d4894f122a48043a780a11401253ea628a6c8e1f1bcc38789150f6648e4c1f89ac8e1f261c53686970d721da4900870f0e9e253c51d96d514c648e448584472fea22fc0b99830929f253c4c349d1885625f44c380a12daa29c24c3c42b13a225f44bd86f312ee39ec1728a6d0856260c39b86970ef259844cc898715422654c02982b2db625fa4e8ca6d0d2e2aac4e8838d14da275c91c8903228e242c45587370d2e1de49008b230e9e276c16695b723c218d420489d293a329b434b89d115570e3c5554a7194da1ae421589871c5e2632536ca7114d92ade365980095570934c2d4a6d94da294a547c7372ff529b65368a718eee0006353800094df1d34af34a6d885626749ac8903228e459caf3874f14de1bcc4e28a69014227c2534c38f106927d601f87a502422ada4f6d1f52ee5250e0a2834690bf2464455979a88571bcc21546ab807a00fc355861690231a6c39b964c8f37073c7da442b9286217c534842b00761e6c40889c515aa38c44b3838b02460e7c7f4481184aa10ac01c803d0d7227d41a58a6d0d6220444f68289134e0b1c1c58a4094db10ac35c8a6d0f2a38a4c064a6d9232245446788ab0f66383a4f6c69508561ae412a885f0e7600ec01c803d007e1ac44088289058e29041c589ed126a1e5409189191f963fac45586011c6d29068a4925093db10ac3a687130d72217c1c3838b126a27b49d6965f24f527d621586b9148223848a3926f0f2a60343a78387071627d43a0881113b627b472c875e94831a5421586b904aa217c01c803d15862b2c71b8a6d058e2aac14486b3142a13e445d9253228e3bdc5208a8f0e9e167c5384e0f8d2a095442f842b007200f45658e371c1e6212561c255085600e401e86b10512460416386351c6d250e534877b0f3609544819147121622ac34d885f0856250c9378e57158650bc92686351c4660acbcc8a129caf10ac93786b9301a0e1c1c5927b129e2c8a711c85f0e762a2cbfe8e229cab271409189669c6f1ae43744e298e9e0e2c4faca7104c627d270bc6b12fb52a0635197da94d329a455089bc94d3217c215873f1542385c12a86b91c522aec408895b13d60e2c172966114d2494448a91612f2a16dc5404e2988561ae4a1986971216240c455914724de494471b8ab69c4361248c24b9da1aa11b47a24aa1807a00fc5504acb8c6a18dc7104a6d807200f437386e909ae0b1c4e48a14948310ac937879515961ae440f8ad4928710ac48589031156451c937894314821ae4c06838714af095493d4a41802e580c40f842b14de1d3c3cc8387071638a44f84943885629b43cd97511585217e42f8a570de626b439c842b04aa1e6c52986b90d2e182c97a890b12061d344559147149e38dc928485f885600e401e8e55128627fc34e82550f361ac4408828914a6275c16386b90716494448c88ab0dd218d431b885e928738cc72b8a3b173a275c520876f08560034a3e894314363976c2497d29cb305143d34e579caa38cc52086f3135a1cf42f787410ede10ac3b48013002e14dc3a785170a4e1e6c5299751122e4a9c171800d0e6139562af8a489ca7080c0904e47858e42da71dc6490eb538de1c3927a9c671abc01c803f08ae163c24d4e31902227c2717c447259938ae02192189c53097cc224e238f3628ba710d42f1595387e2f792b89c2f1e6c55c4ddd9bba461a70ac1cf1bba5f52707c2c71391382e34f9278885723742154dbda9fe15da44dc697301122567dd8f31204d10ae52e86f311364dac3cd842b0d620e044fc8a952fb625c42af8abd00d2019c2c6858f1562076c0e7889493f327e44b8803b002600442b98d2d82f206347d5489b913625c2550c74326292726359828891371bcc52e8adf139a4d644819253024600ec7ee8ff7070a4ef40b9858326862a5244acad91562019c01f806d1432142c1eb84d720f521ee7848fb103223e8a431c3f923bd21864f5855f13e9217ea178a4e90230e04215480b888237a23f7c07f01a24ffcbee46398e7618e23d3d42f04321d641a346a98d561d0c82b45e98996446a2f3c2552bc917763a282ef226d157e3a386a8885709543588e4687ff0134025872f06910fa602680490d1e1a0c162405b8776016c430940f07f5082e075820a841b10ac1f4415f83060bfc9d04095896e057c066862d08b20254348420b885a12dc282415f81d610b425b952b0819014e06b9592801f003c58d815f0b7e2c5a007c00f163e014c2a98b1880a7014c594820b164a5d4448a87b30e821d0c5938b192f7e2c82105c05316521d3c0af8b170d9e1d043a1820b164e2c645908b230a1e5efc978980082bf057c58d805316521d043a18b2716322c84bb197be8417014c59487410e862c9c58c8b2124de06868fa97be82bf1ccc3a08743164e2c6459097fd0b6e2c72029cb19001e1d143a08385164e))) (q (ReplayFast.packedGroup 6 0x25fa00ac36d00220004517842b12fe0b340338001085601ac170836d0002019c03684670a0a4362008c42b000200444ce84cb0d76004c4cf869f0886019c036836d08ce141401780a1002a00f4035829d307e242c43a88ab094a1b9c1f8863505265b8c10d89990c3e423a14ec03f22390a4e215803d007e18d430096948023157c000801109922a942d8802e80230004009855f15aa1a7c05087390ece1b24033806d06da119c282802f002210ac066806b053a38d48e1890b12065a84bae82e113e23dec1cb82931f090a762af800100262b5434f80a10e721d9c033806d06da119c28285e905320a7433988d51206182a339c0010856019c03582e11d5517a6000801315aa1a7c033806d06da119c282802f014257cc4f8839d2221157e033806d00020db423385050996157a2d4c69905320a748f088d511c1157e000842b00ce01ac17082cd21b114c6347849686db170c017c02f00022b640098adf0856268c0509433121622acadb863500ce01ac170803d007e0db430a8abc86db00bc21589a300262b7ca19890b115656dc1668313807a00fca7440a1805e27342e18001138a10ac4bb8013138e1a5c4d580a1136e1344b6e88e30f665a344d640a1805e16c44e64069870a5902000c013000100ee16690c8802f12742ca4013802610ac0338039007a01ac1d194990f420b8433a87d0802700bc52e802f0abe2af400b8a951c6602843798013156201a4033803b007e25c40ed936b0f35005e379802f0b51004e01787412b6a0c4c00986a32fb616341b6801714322a54232c5d71dee1d6c45286353051005e00986a32fb61634a7095b50ede004400b86cd0b5a17642328701001a23621b6c02f0b622972009c3132b6a1d042af802f00ce005c035806d06da29744ff8a530b4616b40098a1b0a0a293c206865b099618dc849912307f228ea1b6c02f06da385c2c68a950a6216a6a64936b13f10db618995b50e82157c215806b00da168c2d680130cb61d6c2a885a906da25f4956898c8b5327f49568a2486db01ac2af806d0e82168c009865b00ce56d42d68505062600fc364836d140a2a2c54283d70bd1004e2d68013002e01b436992910b52149c205919b067618ca1b6c511062656d43a0855f00d601b432d875b212615449568a13140223f450843138abe00bc034806700d601b42d892a286071d14a4942078ed619ca050c02f14320f5c52e4095871e0934b80402f8856019c035802f05c21aa42af82070d8e0e3405082cd012a09342988847076a0ec4189830313790c4e10380a1059a10ac033806b005e0b8401e803f012a09341c686c70f2e238434a94e92165081634a860121650256379820701420b341c6842b00ce01ac01782e10d521b1c04a8039007a1ac4b2090cb05120c4c43082490d0a24d4355869516464c9c42583b5040a0ec2189c20701420b34215806700d600bc170803b0072269c4988fd11e8a3dfc0c9836d20610286215806700d600bc17086a9007a028486589f081431aa42af802f15721d0410386c70de6271439e953d05ca20ec41c92870c62233c4428827123a1c444b38a531caa4eb4189834b014213e45098e33250a2a2a355c695071a1b1c934920724791aa6354802f0856019c01e806b0d560b8484a46ab812a00bc56a82cd040d1aa604a802f15aa081c1668095005e2b54103842b00ce00ec01e803f00d60b841c68fd10de6271c18483b11542212c55d88ab0d2a53a471b468d832640c2318c2e527e10c0e102895a805f00bca708000805f00bc0004205807607241d68a3103e30c247e8402f87021bcc351876f040e00e401e806d0e825f6c256802f1646269c49a874d071a579c48a891b123a489c3da87b703e20b1c1448685040a0ecc0e789e50b1a5e1c4eb89df146a274a102c2c70e02131c1a583ad0ebe1544a2d85d513c907c6103874d2bce24743db8915012a218439e838d0be2213c1d881c9039e28c44f283030b1a275cb0c89de805f01b43b786a30e825f6c25686f30abe00e401e803f0d520a246268635005e5b2c318402f840e0e3c363824d0f2e22ec00a806b0856086c346802f0e9a27d450884f9149d00be103838f0d8e09349fa8797117600bc9d893f112321c3417288cb1352247c4de89c3089211143048623040a07c2354c207049a0e3c036876f0d461d04bed84ad001a157c3638039007e09a435486cf2d961a44346844127e91aa61638207049a0e3c351855f0ede1b1c318868d27ea110434886f5040e0e3c363824d108e24e48c0468d802a01ac215821b040e1a3417293f10e9a27d434e8a108d1b26a434e89bc8c63081c1c786c71c66494448a922722c220d44d689ab146a26c2256c6cb0c921814090980129da09a43ad91b90bc612b423d9832840f1bcc10345318856019c035838305c25902103c42b12ee00ec10389830c623f72103c42b012a267c1c089830856019c036806b00d2081c4bd8977012a267c2af89950076004c008803f02463fac1eb897d1c6634b44c640a18c6a18043b085510a61025653686e10142253c04a4631824624a204ac70f014229b434b8aab13ae025422b845313be2a3c4e9409594da028435586b92ee6242c45586a90d2e1c3c4c38aab13d6275c359842b00ce00e401e803f092e131c37386ed0c6a18dc1638b23051217d43468685126a) (q (ReplayFast.packedGroup 6 0x7e42db8a8285271ccc5168709159e00dc01985530526568c440473383f216ec541470992c207e45418477159200c401b80330b462a7c83a8a0f0b7228b4264847110da20040e7819c83f307e44b0460d8e320da20fcc0310066183452687f7164607e439f87fb1382066c0b9963883f318343fb8b2308ee2b24526873b156a1c3438487070e661dbc4918037034e00cc4428293141a270444c8a0f2b6a2a7c2a98a6b06fe0bc453989d72dde507428f81f9030e00b23fbc70d0e1600c4019817903361ef43fb4899949a00c4019939702e605e4b1c8b228c1b00c4019860d03361fec4428a4d0a225a1a306c17302f22c8c23b93c1159114ce1c6985888ef258423b8a9f006200cc0e7819d1002226223bc4771646183455a933f13821ce401a803700664c8cb6789090e3222142998a4c9133243c9ac8a4c88ef11dc51685a51506112c4b08031006605e40cd87f71002494c487857b0e161df2306c69b0ef622643064477806200dc23b8a0f0d3e265c5ce8a82932f293423b8a0f0d3e00dc01987370c16242444296270b6629aa23bcad5150611dc56086cf006e069c8d2899723262c8c52685c32fe62b3a56aca4d0e6e1444b4388852d25183601a80370e6a183223bcad5141e11dc5418697006200dc3bf890b10d211c426b85a1153d2b5601b81a70dc22b7c5918ad915061dcc34b947d15aa265a56fcbb712162b7cbb94bb795be233c34b8037006a183455a933f13821a5c01a8037006629344b092dd0e325b3a23bc697006200dc223847710d2242c3058adf8e6e293256ccac115b2265c5608697006200dc56f8a0f173b111c3bf920d08ed2b7e5608037034e51f43b88acf0d720e2cbf68a4c95b31a5c56ac5c315562b3a47ec035008a3ae447e4acba63e02e2563c10323321f94750951e95871d441fc86c10896145c88584a4800300048d449638002258a55ec0011c8127ee00089fa835300040d44abb800261ca55cc0012b192ac600098748c8300043204aa58002309a550c00126712a5600093fa830b00040c24a8b800244e2542c0012c5113ce00084f293ef00044fb42f380020bca4dfc001137d099600082648137000404d4a7380024cd2538c001211523fe00088fe94db000484b4a6380023caa52ec0011da9294e0008f1c949f00049634a498002491a462c001118923ee00088fa92270004489445b8002116a51dc001244527fe00092128e5300048cf402d800200b203dc00100f50bfe36389fe85fb000439482ff05fa096499c4a31a3de485cb7b4a2fa36215da512c6630cd660643054a1bb0325dca50cc6c50e9e1e548ab97e08da71b6c369821a942b2374c254a13829a04da508c07f01a2504a32fc7670cbd05763a2815c933b011c4ce4a0d8ed64bca1b5c74f06d5281634e96a894031cecbfe49ff8e9e4b524dec76b2d3d255634a89bc9253011c494486192aa21824fec7270d5119ce265867293f31dd498540538082014a4fac5f930c520fe363883e93e31cecb4749ab8e7e26aa092c149024927ae20b8ea888bf063c76e409d88be027210fc21f2b2d2796069951e93bf1ae467249db81a25f720a1c2fb0285275e3a29302864f1d14193432d8e8a0cb24e9c16702d21d8a4e8c73b2cdd0576177815c939b1a94a2249c78d065dc24e2c76b2665270e356951a937b1adc93449b78e8a29ca4d8c6bb2f2d26b63b396a093570b949d649a98e7257da3d1c6a10f45269e21d9480864700dc19149a38d3259fa4cfc001087a0914923412581fa04921e1c3c32add267607091d4933311b43874995a0e20ea4870498d8f664584172932d0cc60d8a4c3c74f2ef5224643a889093070dfc1c9466f8ce219bc3b5851125e65d1a4bfc73f277125f6390854e92f73bdca5784f886571d141954977958e158a4b8d28b11d5259e00091cf24a9256e24d8499086603ac284494f8a2e5342235c64d08d524d60008bb692630b84148943e92531074156491f8062557a1fdc0d32535001e3eb885b0172001c1fd48fd844e0a54acb48d5883e00dc07081570f7521860b484350ae21d5c3ac95890636517428f959c909702c413e80908ecb05142a746218c421d9425247d1868e4d4c1a1479b81961b74846470f81b24b6a379c03300623c0a354c16928711a3e1be93808ce7110c35d84a48c9705e41b4461584325794c2345e99fba06547a8455f804a00a40c645358a5a41dc1d390688a5b0eb487344f581d65082215c42107b10db60a7814d21d90c4e359825b015a0a22156c035275103260a78138813b0984064809c853b135c2658c9c852714d4385852c850b20f49439231121e15ec050c6610efd01b635882850516078c100406b800201ec4df82450eb901a600080f7013626fc3ae40678d421944428403f86860ab41a2403d8002012c965402f8e6e465cb1040138d4a1b2c27a864b0df5004633a86850519000637980130c6a004401e803f00d2000430a8a0c800300440348001142610ac4be82cd0026019c03582e10625004e0008011002601a45094013805e0044050801300722854034c42b00ce01ac00082e10026253c034403999c650ca017c42b000200441b680a10026267c4ce897f12fa1ce435d894f070a274200acf95222e0a7c8604011800210ac0338039007e01ac00a801105c22e72008c36d00220004517842b059a) (ReplayFast.packedGroup 6 0x240c72a515787164c228a6d849261927be1c489eea293528c372873282b7056c1d9814b02b214f23fac2e502461fd4c205139aea2220c9db51238aa64514ba8511b8dba5f7a885c5bd1741408e5be92d3166d3e960bc83692526227a78fcfa52046065478f4fb3832606447d950ed8b923fc2873c6b92efd432e025804d068d430645685ce8477013411d807a8f7b0b9428881790f7a338a85bc60d122a49ba84bd0fb07de440240cc50f1032589a426c1792c2e213273bc869244e1ed473b50938e7645fcb1a508fa28a6032846d18d0b29422e39d873f18ed41ee60284cb17a141a626b84c91695415e5bf8b3309962d12813c73b0c110a7614e937919ad0a7614e8c8b09a2320a7e5d03120821b948234fc785321fba7e1c1792ea93ed62f194d69f631cf4172869d09f20f5c45d94ab22ce19c41b14fa38f86338a7c2c1791ccd3dfeaaa955703193d9e22386bf259918368b0922702f257c42bb86710c193d8e330870b0ae93cd648d87b522853cc626b93c69e57073c984463d8e7e18f273bc4470d32135c73b85789e3b28344514f098e8a0d543ae4f058e6e4c3a752c8ab10ea1344bdd82cf094e129420e8ea4911f1744447877e9e070b1c5204e1589a2385276ed4a111493b563a0918c9da30bbc1aa832a9d7322149c94ead8e7e0b94b304eab8482091c1954ea98d3e52748c34ea388b60854af249ed93da5d42750c6bf12013a760a08b229d2f451cba84e8f8c6a080c43b414184320502744c38b23fe458c9394e838d7e1ae49974e818122565273fc14f0ac64b140644e7b81ba55c273bc5d103225a42332c6690cca5d223e7d56108da1f3a73ac10302fd39ce2f987430e61395e3a7874d04c60e5472b96f11b85399e97180129caf1d3c3a68263072a0bdc12c96a31cae0dea72fd72900253966c2b81232d05395e0b98dab145f1c1c3888a2e9cab1dfc3be865d0e0e4982720c0130f32494491893849c6725ec9b792ac90a31ab4428481585de0c9a002c221289e1f5405b8003000a2052202c1692ac5050636a8633080a032c1cf82c504c2097454a802d028259ea718c38f2761004e48d87991236004c9284e0f8c8e2b3e3a1875c80272b3c009839f22292b3e48d980d26fa2b3c36286c70e9e38ca672c42d096e5702567c91b21d22b3a5f2c8750a292b3e5f28acf123648f46b5881f1c1d2f965f285bf159e246c672864927166092672c5bf159e246c7aa879897cb246c9b24acf80262a02426c17919c9004e5f28acf1c621e1c009891b247a21343cc92510e2219a435a857524a622b46968b591c6b1d04324860529da5a648c0875b087205bc0344be59236004c5f24e31959e004c48d94e117cb171c91e980d0f265214874879924a234f43a78be5249a35e2672c91b107a0d9438c8ce49b3b1c641b24d2d839e5fc2567c91b301a24346968e3121d21e6492887070cba1b1c3058d9d159e35bc9268dc69c63246c9c54e23956e19241f8875b0aa214ea6cecc1717ae3efc5f94d2d9236494448d890d0cba34b49bd87989a5b246c91e8d9d0027171c2b980130b2d2b3e3638649304a3efc40f903280272b3c00994e0959f246c009890d159e34b4c0685c7247a1e4ca42851121d21e64928874f0cd21b1c2ba8e23309238c2719cbd50b7e2fc2714c39f286134b62e3923d301a1e4ca4290e90f3249446b7874f0d8e4d846e34acfafda19743c14013802624349ac8d2d02e6246cc06923d107a4f8c3cc92510e9e38a47198b23103e2b3a719c5c70ae64ef471983811e6938ce2ca86b50bea48ea714c6c7093e603491e85c70f26521471a8e291771004e48d980d107a004c71a93e326bd004e6968173123648f441e857327c643a492886c71c66390400993bd17a5004e2b985c700261652720cb23103e609a719c5c70b2d34b62e385731a5a165a707d03324a134b67078d2d070238ca71ac5c70ae60e042cb4e33923648f4591980d21d21e64928874f159e207c7144acf8d8e609c5d78fbf1771004e0098ace9c1f34b448d8e0f301a43a43cc92510e9e197436398031c4638c46618bbb249a3292718ce3129c22ee2718d4e11c53328c9268cc09c471b1c2e385730b2e0e4ca70826317e1383e48d923d0b8e15cc3c992510d725214a7085969a5b246c41e936712364942672d60d1b79338e44088250e7e048c4d5949b0a5d309eb359646976f05e48c84b9d888e534c8e14adf8e1a5dca560c38915812b66732859495ab08d4b454acf8d461dbc3a094e1095a2a02326d1792ab5084e109864d1d3927be1da89ef10692b2621d850a8bcf08641cf85e68f5f01143d7821e8fb327943ec8208958311e412687670d2e1af4166877f1216240c48791d3115622fc8b387b72b660a84b6e90b32cee0ed41d880d709420894b424ab58ed65f3a54fc45507952a0e0188035006e00cc7e38f05091e3f0a539c697277e5d42535c6510df529363308574945b159c7eb4a0f80ce19447eb896103fa294a4e0c4330a0924061c591ff122a45843d9877d0e1a24024cbc55126d9258627f82df0e05248e3538f651576453244cc35505de07fc1a28105065511ce018803708861a64265847290db1d0c3ad47f783ae076403d4733a9aa485c85a44778ca254e2149c34b0ec507e623b8ac903f22a0c1498a9f0e13163470b42938e1229ac1498a4c8e13)))) (q (q (ReplayFast.packedGroup 6 0x23742de86e1093a10d42b8816f274646041995393821e4e4c0de87a10cea23742de86e128a247ac9d45393821e06f43d086830cea170c2de93930dc251448b993a92766164c78853a98b2a5f6c1994f11a10e3d7c8978f111fed4e4e0d2810ea23b1b9488e410f8b621b848b9810f25a3170ca7952a9815a045c30f4ffda6ae165a7cac6e51f292bd60c7903c8c3f1acc138869087cb187c86f410fa752504c15494510dc223748b982e1275a40442de87710d524aa43ac816f0eae15c455c83e5082a4b449c283a3021d0cce2cb93cc821f46747e581c7021e0ce4199852707723ff416683ab15e6604457a4ffda1ae437c8578f7d1ffa43629c2d19d1f964e140c79392a55323749d49413055240442de83a3255112461388490a5531e840e381630ae210d4954859722b1197e39b865ea8274ea41d1945125221e8424e8435282615c29b3d0610752431278bc49528ca1acc9b3828908aa502c9e64a6d8e3e1cb43958a6c861306541848f16a61f037c987543fa01e0b0c81e543983263d429efd29127bd5086359828aa82f0654792541382c605bc9ef531fa03a401437290168c3f42bc30f90d69df73bec98f53718e824dc2a07c32f0eb94ea62d893a8a7ff1d043c653a98b7a23742e186e122e64ee4a2893ff0ee20b849d686a927514ffe2ef82a89e9f3d3c83653fb81de01aa9facf451ec21b947ad53df91ba1f429edcfd11ff21b947f853d78e8a0c7c3ae53cda25e43743729134a78f3bc435453b98872142a9d9c2e10db64d129d7c2cd2b654eb637085f50be65514ae653a98b2a1b84280938b26d644ba9cec0e900d54e5e5f683f917a14e4e7e886e51ff138467de83ad1fa522567088894a083420c7f8818f20814e2e7fb9087031e41129c2cfcb233a063c7f853139fa2063c818519da33a4182872c1ff1da114c633e8530a187125401284592625419e01585269fff419c87290c29e9f3d3c0c8903a9e43063c0ca8f209f5319dc3438492822f1cb439581169f434f5c73c4f1b85e646da788c19526d53bbe02380431ffd384e0f086d291b309ec46c4e119dde3ea40c88f109c1b1a5ca4f46039e3606547d044ef8c06384c2778e0d031e38429bece691d090ef61de84c4a6f704acb7e8384a6f309ac13e86909a4733d46ae8cf50996348a7ccd5ad0161054e7cc8152a6d71b8482b906909a22caa140c42f082109b613682809e5f064c79750e5875a0eac87253678d661262971d2e30fb9259e17c89669bfb17bc2f88dfc860f1ae418342838506566a9b2c67b2d2d27be16689eea6bf5b7c376509f8d2e4ecca194f0d806600dc0188f0c9f5f55b4a0b935e85830cc4398868905813bfe77f909e82a7054c7cb814d1f5d3bfe06f8efea13f3bfc07180db1e5d0b06160909ea023170c1fa49ff9fc650448084117822e27fa77dc0df1df54c7e98f8efa9f3305447cc504b844e08b4825531f81c64c7a9b0c0cf0a163bfa9afc5f90e614d4e0db854e9ffb187c1fe415382a605440a48ffca673038486c50999eb642647c75335819e3be4024807aa66740c47a2899921a94336026807aa0bb040c4174f739ee644c420e91249ee7109c20c912a9e873df4a008f449dff3bfc06c80e11e853bfe79480dd20b91bc63788f6f01a23ca277cceff1ee6037406b8ef89ee73cbc0688f729dff036407080d31dfd430e86183a921994a5e9569296a6633fec80b8f6b2b16405270cce190fa93e660ab814b1f313dee02480e500f53bee9ef93db1ef51bc606c80d31df51bbe378865d0ddd4cbe33c868b093143ae87583ad210540060a89000a0f71b84a78907b178d4c7e06a8f72a61f035406d8ef8a6174ffcaad500182aa05248004f9b829605647cd4e91808e3a42981c6ad25e71d0c8bd5065808600cc3d887e520ca15c2978c8d3276a506a964c03725914b8e3f29514a5b73bcc3b9876f0b2d4b5633b8687092d1f6e251958b0fb627aa969c0dd0f6213848cc87cb2ab613240534e1984625aba4d0c3bb1c3121ee6108c5f071e2e7a238c09f08e10a5e4d0887a800b0a5c00252b98322063c78947cf829605247d642a9a2e63c9a005c2a90a52000c00587ce8c1f591439840178b621d0400b87890cea4b1a00bd2b90c1e005a963c1b10f41183e95c8741258e1d6c21b816b03b603b407983a31dd24a443d092990cea1a143078288a5973df425190d6a58f10d42e0917883d307a453852b98e821d7c1d192910f421b6c79381ab00e21f42956cf6909463fb27e3d0d91eb63e3c88898691f8d4a8e114822d21294a868bc929b8b6e165294bcfd31ed23eac7e48f9c8d1b1a347a240178b7a512c07a9725002e52e293ccd4b059a2f32934c76d049a1af4b0a96dca4ab2adc591524791ca5eea911c4330a150f2e1e5802ca42f145c94b97d4954b1d0c5524ea585a23a924fccabd13f1484e34c88ab10d211bcbda86e6a3eb1cfc9ce51d58e8a17d4a0c51c39476481249ac16b01ea24d28dcc6d72689235e3b584d7088e1bb447192272f42235a4b1c04912c546a608184251cfd1316343867f09890ff6251958b0fb60ff28cfc0f1086655920f2c60f03ca466e1e18730a32f1724950450581ee1be421d850484ef0784869804d086e183c13b8a3b2aa1464e07e8932a32314e48bfc0fd113945e60b68570a2c71d9cb9c498785ca1ce44c34e55a5d6) (q (ReplayFast.packedGroup 6 0x4c7c0a4804329d2119c01985370c4e1b94898912b1422138416580bb2e191b96987904727b6052401985370dca08bc8928e910fd6234a313cf951f1d000e2a2800287a73d5c0ca8fea844f3fb40ca8f588007030482385690dc214dc001919d2006282ca7884850de6010c7998fbd2112418483e814911a608bc06d89208007089c06086e10c4e53c4244848525e615a450590470ad614dc1e980030296010c7e88f4521be435446980d9032a108c3f593fd055a41941809095044a472485740038ad2411c2b5853701be119c3708a0b00063d847fc88d3032a1f9c95b80aa8007037c0a580430dc2282c2428f0d08ce08bc5668f191e263fac21187bb0f624adc3f28139000602a278cc14b0086234c0ca87eb2b323d5a2d9c5b30b292b3611780df0296010c3708a0b08ce121478c8f131fd6108c5664f19845e037c0a588d320ca1f9c21192b701563d5a1e9cf15200a411c81282cd07561fbc80981b91ed5089e82393db263e052c021853711a61fac11383d321b2437c0708427055a268613f909487a7089c98f8537208e4f6c46987e51006052c3138eff25a2075486c84d109ae06ec7a14227a63e14dc060904727b6234c3f387df256e1fac019814b0c4e15ac2b480df07a64c7c02189a12262089c2c18594844f123c8909593044e09fc85649a1845e1b947489263224a108c88e848f2acd0f4e06f93db01fa052c9fa9461059e0f4c83246278182411c2b585690a6e268480186e1233a282c3138f29203e3eb446987e70fd64adc3eb885b1e32033c378936129e6121424f84b720b227ac82d4f19aae2119c9dc850101d6127c9ee8f6e8c4f40a479980db0de63ccc7de908911a6052411787e70fd6419474892b708464204ab8862720f926863708569018215ac8238fcb141614dc80e80cf01b2037c37894f30a163c5478c849f096e12140818f4113423cfa80ec0c1208e1b842b4856b1f96282c80e52b9900620143f292b72a9a04e27e5d38527b63f2c06f93389f974c7c29b88d30fd61f5c0a580431f960304a6b880727ea4ae4a948f7b091e087488e90652b26108c89852b9a57243647be84d127b94ae60a582cf059a41944f284db1f1d411e9eb93c2a03b4ae42b5856901821b8429b946329e2119c80e94ab206215ac2b49046a03b3fec783901ca9e316542d98500a8c73c547a28f2502961b8408189330fd61f5c16782cd1e263d8483289e5083a3c04a318f58a08f052c37082cf059a411c7d590650fde10747b69463207d407638787c723321f2c01886e1203a40141179437059a40544ed8f6b28c712dca5143d3a8c63dcc1e984672ace4472a6bd19d0a6e3f2c98f94ab8296040c09c87e7256e5442a39c8d31b2a55c29e6c10312654f1e6fd8cd918e60b6c6f953278976528a98cc3ad21dd464e54a834285fb1cb417e4a1b8d72286a825c76b2da538d63518e349f371a5cbdd4f17829251ca4aec0ed12b919560a88f9a87c711541f141fd8caa07f2709c2351c2521e634c887893931af49934069887201a248fc0332631188636086208fa7036448f47579aca132c69444b1832238920f8d09527fa07c486240c181821d643ab93cd018205bc37094a3096203ac25e93b912c6479c1ad823f070a1f4c12c89c88eaf03043ab92ab0eb24f323abc0c1295652bc7798ef10eae15041974f0f828a406a060c0c128765c2a3e9cef31de2187a060c0c11de64f1a15fc76f0d5106b614491c9057d03062df80c1209606b40608f16835b44bc787936a81830304955896a8183412ca6b86e10a6e1f4c0d680c1037e4ee4233901b208a421c7fb8f5f2326365438747d3a096535c955849f112a1bc482290871f261f4c86e54d78dc2535cb8554e981ce3c9aa6bc43929a703d428454c584ae29c2a57c545038d0dbe11d82bc83d314d4a5441878eea061c1b8836f13f607a4a3f504ba956068c82554ab837a25aaa54d0d925963d0a9b3c53526ce433a9fed00527fa3f42a51c0eb29e547ae3b7838123d6063299dc77526755286a1b87d4a93b234c3f392b72e1941ee166907aa93714d48305493a9ee0b341d683fb20694476890911d21a939d60438e748fa7021c9ee87d3075a4adc0528f48a0ab0e9c88a504ba22a43bc1d390dc916f22dc3045049a09641241149054a9030e341c58ba8a8e31a54c265207a402481c71b546985ae0b5403d54658ede0034354545d9fb241b40c7903aa8b71d3c31841fd83fa2142a2bd0871ebe0644822495d92ba51c2a27d31320c151163918344a82f0e1413f832a8c2f07dc30b541381ae038c7be530f81b6037486c45e98bd241c2968d2d123391efe3df92b9a572505c7d55091a9520e12812cf15032a3e727dbc6970d322cea7d3c22904464242567c66d28162b3a378d30f0de13cbe8b994f29e43178c2804f0782a2052c7ce46038c0606440c78f069e1f41147fb81931ebd0cce1998fa71e424092199c3331e42064478743339e5e3eda087c333020e043a9d9c2f306594eb646e821aa75343bc1d49086a5a34fd40ca93da866716c419947d182de15c2199c6e1066645cc96843338666043c0de8759036e4a4446e94510fa14e4e0ca8f44a71b41847ba9003000a414a8f5c00d28390cce08781bd11ba16f49c9808f0f4219fc3b883330e824e34b2843338dc251448f58332a7274e4c08781bd0f42) (ReplayFast.packedGroup 6 0x7249298e4126860e1c1c5948102e65da474e8c82924314444908e210b7e33e2490c5bf1949201655b86cb0c92084c55c84fb0dfd200e4018dd3198e1cdc1c589010efa1c4c3a689031b9e459c40f97b117ed200e51a86e5309233623f2c7c7298e1b2cbd147c7946a141cc24874d16451e9e51a8cdd24624d6c69940bb9bce376c69080bb26b11e1e1c497b08f0b1a9c37e4757893a1c02379c77b0d3626f4485435b86b601ea378ccd119d64d7451a427b8d46194455d84fb015e09ec04546e5a45248ac3be468da28e45d2345c3870cf30514a454585a60e43a219dc5b70b0a0cec13181f18ede1aa43a0935703e118ee97588ac83e3000c0f88b7f19ae363c6e887bd18e107c600181f116b632cc6c284e98c1a0e2c24a41f1800613a41c581f1039e0b5463381231f7a06c47f441f196ea612451a81f089d333342df84e88b0b000c2c286038b6e37922c2c2630006368c5ca833b0e8233a43de935718fd0cee2db800304c60cec29ac5bf08fd14b69ac81cf25fd13a66518a350a0e48c43a680130f5605141c387a70a6111fe1de8da31a7a32cc6c2844b307661242ba43bd88fe13a41de838b19990ef61c58511077a328a274c47f0e6e13a46668d5726b21b145128a7689d314b42748cd688ff11fc6f2453187160e345dc452d8a2211fc2748d613092456a274c8f7092b2454720447f8a2235c41ded4cd26b10cee7048da119ce378c288984922b616fc6b74309af9a1c0427d8aba85ab14447c242bf96062c645ac82db15d50ade9e38c06856728dc4e7863d0b6e2a6213dc49d0d0a54cc14441f18b7e2d2a089c63918ed02ee90697ca81571944ae48aba8007044c05581a7079a000c1398ecd1dca069c1e685f30bea1c7c37085690ad603348b683bd15a6348a055c5bf0b8202ac05d800304f65f6a0eac38d07122ca2055c5b7000609cc05d838104f216543c3878510921dbc08986e10ad215ac06680ab295e5bb4035855f093a0b5c336959d0c8e1b7a055c003109209e4089856b0ad202ec3c280cd1df209cc2ca84670ede1aa48de85430a8a150429b81bd01560ccca07856b0ad203343ac84670a6e0cec31392970c0640940c780fd06123e9c417415383e21262066c049273902ee2df80cc81573be43138f0702a61bcc3e381d5015602ea066c2b7019a1674001827902260b5c79382b2856f000c370943d019a167413c811305673c4477986a881cf039c3ab84d119f5033608980030dc20afc0748f27019a0acc15b8279234a165c24a97d927524452066c0e92baa0fd406694bf21850afe0018113297e119c37082bf04f20b5416b8f271ebe3e4c77c8930857f000c08994bf08ce1b84a1e8279265e1aa48978f5f1f265c0ca0084a30a8644a2115c5dd070907c622a965881574264055841909a23c4c78a82cb1e0101ae3b7856b0e82507403580190319044e3708003087216fc9cd40c18d2e56e4a4640038182000c08995cd0872411c3708a0b034e00dc29b92ab0a8a002477a8e631c9e3a2c11584230086052ca02411380061b8421e95093112076c31d40e789ae1d5a002cf53052a0a647bc4003800a0694060929b0226000c3708005018205b4a5f81db310e039c02f876f0ea615042a191bd07c656a454a411380060014060843d25420304002800302da07c40ed80e7019e017ca1d92ab0f0e1dbc3ac8e0f0c321d4c15f853708ce051429885bf0a8646f4296866d08fe0ee4089986909d23db47d58ffb293a3c92274c4e91f3a3f4c7b492ad1f91044ea5491b91f8e044c2688eca8a6306c4002452d8a6212744b344e983263d6478083fd88320ff225ec68d1fa107c6a5f80c0830f19e4345849682a73c1c8cc87e5266204e446981031f5500160a2800482270b3457440db81d64ee205dd03f1fda55c47ac400580061d4c0608005017615042db933b011e165c089876f0b0902ee060929b01b6000c3ac80c1000a041c370853708ce054c0de80bb0a5a1b920a9d4a3087a15ac274823b09121d4c02494bf12c612f43b785b70482061cb7640db80061d6400281070ad610f406d8eff02a607c40dc80f904764e340f48e11075a06547a441f1a93614d40f4d3931fa1036e060800500064a6c3ac84670a8606f40dd81e8800b030494d86e1000610f406081f11416036c3a982bf0eb214dc2db85970ede150c8de827f1506123c0a99041000a41848018eef20f2412407191fb100500160a9931301be24840e3833b000907c6060929b0182000c15f80db0eb21b8429b8805264e1bc423381f0900b119c3ac85371dfe07c679c862681b7030494d80c100060afc3ac856b0a6e036c245848f0a8609fc3ac81f1124220147ba90832052284683e87db210120163ac8153087a037c402892121d60b3c708949309b64192490c1c50a69036e23385371242418479980db0c4d248649090051e8a52ac8184921900a0eb47a494ab206920161d690069007234c09c81031f3d1bce40188050fca4adc379959f25723daa379cf1311a63c52372d0c50752433a002d297031e3fec7b6800520550afe35482bf1539189e7de8f33205251cc80140bb9f7a3ccc801949d1ee9000e00192ab01824a6c2a28003017650ec9fa40bb8006150c7b9931f29d2411c9ed8537261e02ec86c92cb21ae3df4165c8d3000e1faa05dd30f0006150c7b9904727b6))) (q (ReplayFast.packedGroup 6 0x1c3c6ca813886df09547f386d106dd12b66fd84d91bdd11fe21e84390dfd0ef621e84390e050b760d38423082e3b62108c211068d07c6352875680d701ac00685b70b2e3bc4035c5b700d502eec0988f70cd22454928406b84c6150c0f88ab700d616fc2e083bd0176275453f8a2b148e2a042ca84670e820b7427840bb83e202ec2b585690a690ef60f8806b017615ac2b485970a6a006400d8959031a09e4096927111290d9694395ae85bb0e2c1b241f18b8201ac00182dd03e237e216ec06b0006363c6fb85c10b7e0ef2159c511229501ae131806a819b05e4613406b8b8216dc2b4856b017611fc29a804b0c061dbc54086a30e8212b416f82d9070609e413482dd0566212406686a90a6e165403584672b7e52bc2a0940f29f24cd431381cf127e25443e382be856711fc30180bb0ad615a42a883830a6a25d452f85bf0565180e23f80bb0ad615a42db86030dfa14d44ea8a450142296237ec5690ad602ec23f85b70c060b7416c82df0a6a2ae44ea8ab707161bf49ac80a11206263c543914714dd1bf65488e5f0f8e285c4ec8a328de33efc591460388fe02ec2b585690c06297c29a460388fe02ec2b585690c060b64a5e8535157e27544d28a9915c225d439d8389049a2eda301c2d90a6a27544d28ae1139e0e244d4453585ba0b7c03d447f800611fc29a86031b4514d629a847f0c0716dc0f8453588fe000c674874107062e5463f87bd0c0511fe001847f1b46368465980a10b6e361223fc5b7000611fc29a8de288ff000c2df847f1c12339c6b7863bb09228d205dc5c1017517361d186788b2754f49498a348a5b1a7c264888e8177098c05d433b8efe3d8c3be43098e72312216ad23d180502ee2db80ba84f71da43a692b124dd02fe36880bf269102ee19d80bb0d46181454082d504f60c246568d7f1b1a0e2c2968ad91a7114b63a69063122a489cbe98b5486131a8c3028a810aa20c242ca8e651a6e34ec64b90b7167d0c26351860506120e2cc2490e912361ed42e785cb039e131c5a98b590e02456c3a686d10e324fc457543098b9a2c6213dc2d5067602ec54087410ad618ec13d85951cca2d146a88c9d0f7a0e0c61f427b8d46181454087410b2a119c2c9838b06ca2dbc53f83090da22fdc1c1827b0a5a318231ec34b13210c26351830886cb144451a94d111521c4c3a6928706ca05e481145938d4618145408cc7164614443a694d1071a164c5d9463b85aa0cec05d86a30c0a2a043a0876f0aa218f42ca8e650c760e2c3788d5516861d3491e81cf1232246c48e88cb0f6a1edc2ea83b3098e0d2c38187010c6a1b4443b8bcf040620349f846f1871614447209849122a15d48b0867106c60b8c8de463b99362c5c59185110e9a18ec8fb463d8d4618143a0876f0aa21bc431e838b21d2246c3da85cf0b96073c2638b730e021d343688aef237a0b8c9f8463d963a173659181cf260e49ba16ac33b01762a04351855105aa32dc6c98d890b2a2d7c2e68e651a8117360bc81cf2fa6183445488af250e1734b3b84c724ba2fa2278ccdb1baa1d045c187bd070631d216ac33b01762a043a0856b0aa20b542ca8e65169e356c65387bd0706310a16aca810e82165416a83830b2613c454c8c6b16f22ffc13d852d82461cfca5d899089e328d429688a9250e13c22c9c6a30da24d142c2c47b0e0114b65d387bd15f513c6b3b953d02f22c4a16accd1165218f4115c383185902ee19d80bb04560b541c294bd09e2362c5aa8cad1b2235fc0bc92d689e313c49c7852d014216fc69b40a1b0760e2c7209849122a15d43d980a08a5b32ac64b8fbf1cca2c8c642920324dd13c636284f10dca32ac1c5890121d21c1c389934f122913c62a88cb51b0e0e2cc24801322b61ed4388871922aa172c9f88d09098e2f9c352925c85ab32dc6d28d89070a2d7ca5e8d990ef6240c92997d30b7e350205dc22b067615ac2b485511f820e14a5e80bb05aa14b42c284f11ba635446638dcd1f7e0e2c4928dce8b0b154449085930e6e4d644848903110a451c37e838b307648f4498852a8a5b0cec1c294bd017616fc29642d58ad61544732852d100a0b546ac8c9b1aa65fcc1c58bcf124a207c6aa42d585aa23dc93f8915039e39041c58b1685ab2d3434582d5194914b66b38d5b194e35cc5a7877b12061a2cb4d40bb870a52f435385690aa2161429680bb1706336c6ea8def1a5205e484940bb8f4e02ea2c2c6c510061bc42c29359120624348a387b521d2173c1c581cf163916165bb868b039e1612378c7c70c921f92296c385297a14b46fd8b8319b637546f7817908961a6c017452d870a52f435385970aa21bc45128de70a5a2de2512ca35115248c49298801121a22b45129359172d28960e781790b9a0664263809f02a513c628884f10e6e4d644848903110a451c29583cd0f4a27441c5923d144a3efc6924a2599e60f5c6ae49d1adea322a278cd2719b22ab46b186cf1f7e37cc2f886bf0e9a27446f686a10ca207f437f84f100f52746288873b07ae1a7484989d10a560d8455a8886900b1a947328d63193a4d641c58903228e48f44028d5e926324c47df8cf107ae354a498cd1b07ae375a37ec5bf1935164e2c989210ad6356468f86fd0d425b8491a8dd88dfb1b3c54886fd1c3a2aea490c55112424d6497488f7262249fc481874d122a) (q (ReplayFast.packedGroup 6 0x14bc08c8123112a51747a48c7489d7364c2878dfb0e6e165c3b9857f09d6159432187f5ac66336a321c7370ef637bc03394bd03d61fd463a44eb8a1e030c27545659bf2165c2bf87731b2637ec287873701865a34275c909110a14bc0918d1f18e9138ea6a8df4880b109c321887d09c50f2e7658405079617142758a8129c21dbc00685951cca09a4adf44eb880a0f2c2e285970d9e063415486a722e60074275857102d22254a2e82791cca6184258d6a71d0912be74284b11cd50f2e20284af0b7645cc3a091b315023ed435194ed0c060a042bf858129c2499c3b9818d05520034a3293572c0a39442b28ef51e16070c0e2832f2b42460439882f92b4e1944a5383ca9deb5c24b8945658b7616043b996052e2245cc7da857f04f23bd41de870319c215c431a947f02c60b8c0e3838723fe246448a88cf119645842b293972f6232b464584f919a539465918c030c6231ba257c2a9031a10148b984af2142499c7288f59112a517478c95c71e5939469e1838528b912be2ce857f22e6499c2dd8405031a0aa47288f59095e123c7b644af8ee612ba7b6c6a5091602b4a768281153e0bcc7968f1b27661d6413a87029eb305a455d8f089e5b505c13c83bd06b539469e18bb7870a28aa57ac6d105b2584a515cfdd15ea41c2301c74f0e9a36d2257c4ef1a3d10167288405031a0aa4a6485972c764f0c9c54405880a39440c682a928ca1dbc00685c5095e51f4a28917305c23d4c30182cd289d12be00686b10ede45cc2ca8bb71ea61aa47968895205e58bc1c582cd0dba12ba202ce510b8a51448b9818d0552165c51584532716515c202958f015a3e62728ce511d970634b194e519eb216ec0c682a920ea3e747a085511d9639447b64f9da14245dc4fe938a9ca33b2c48a87b3122e4a3c3b9857f291a36e46b18e5107f247546f94f6d8aa23db2765cecb1ede1d3cbcc8d771b7232ecbf98bec9ca336e47288d909edf3b2c937874f1b693db648a87b3122e2214a468db91b2231cc28791409eb345cc0c682a91eb253245154f59855206348b985bb14563d642dd8f2f2ed60aa49ab93c320820a74b98838b05ca2a6c1cf9077031e3fa27b5cf4b20c13d66a28917305c228ac79793572786513c820829d20f65cc46db945b180928ae2ce9457271602c40b492768c072ecc5fb914d17d912be5d98bf7114e2fb21e4c6031b6d0dae35c939885fb4984630418d831a2e0c4ac8b6307920bf458f8775031627ec2e28b6f16aa603c5c094e115020dc4adf859485fb0f240c68b8316c606dc0de817305fa28ac1c58b8106d62a042c18b6e85fb0b9417e43c9831a2e0c5b1817316fe1ae47ac818d163e2e0c35c8b630e9e06dc0de81731d120bf6a458b08831b06dc0de817324ce3dbc2e2818d0792364c6ea9343114622a44138801250e3e7417e8cda8793499c7b785c5031a3dac17ec9fb03061dd436786a705fa46b41e4947f095d3dae7b785c5031a1b3c0dd855f1ed62a0471a8595197e114c27397a49ed706f40c68f6f037605cc8718f6b1ed93e76a458c751ef30b9472c9272831b041c0de82a9031a3de27cac3810f193de6b81910504f225aa0c6cf6f2ae653242af85c50b2a114cab986af0e821dbca28917324ce00346f482e1283a5bb40c684b9011e0c4c0c3940b086a29748c04f6f836e06f42c1818b1c2e3dba54dc38b153649427b7d10529160e127b6ccc719765d5c5d94f6ba2be36e46e991e3180d3da6918890d29193d8e3a786b92eaa1e547948dd29ec31d647844f2d8b2a3cb444a4f539b6e37e4301cdd119ae180c4534f2d84f2517278fcb6317061d3c5a290b5122e4a3c8ef83f11ea53c2e78f8fb31e5a063c7854f5b932a43e27acc18b2eaa2dba7abc741011e47aa7a9cab707f22df2515c98725ae28aa7a4c27f1da13d0e6c68df52fe6300a341c5f1254e592c3a68dba8cf719ec34186fa9d9b3b346bb4f419bf236dc6fb8d611b1e3cfeaf090b48e431c843ae4f3987f2485a794c697277d3c966ea817919b53c663b9867b0d06115cb174f15a196464a789c65520023ee2788c1a7079a4b52786cf330b923d6a783c6490c0d3c06a22875e959303dc37c8ac89dff31442a98c5c9df3617c8644ef58ee616042dd960507e93bbe03f930a9db32454b7b4ecd8246315a765d76b0f2938767178d268c2f1ab430b4e118a2e375e22594da9b2b14e41654201a60608023d3d36b0f4d34ee35796d690bf217cc064d3181e2501a692c0e70ead348e629855318bd02160428083117d347e3a2941898971cdc39a873918953376741925097cf145cbb38d76976f331c65d8c8b19ae32b456cc6b90e9e487a566c6b92ea615ea55fd2df1b3d2ad6921956b276d23c617288f0953b211c1da8a91839e2cba543c6b92ea92a0e2a9912c94ef135c8914a6f81ce37e252cc73716a9291634d92f4946f4db463a4a338e6e4bd2515cb09144b52f45bd46fda3f21bf21adc35d06b5285e55d875a93ab01dcbe04931837a24860db948a84af095c01648f7845e498a447c77324b121260fa96ee901b48a4a6e480583d6019a401c73525e902ae32b80aa8fcb1a9c91f4187830e1274b7647c7a8521c0227dc0af09f607c23d3d06916711d5e69884c91ae11bfe0a296568dfb2aac5ef4627adfe31ca301ccd7071637e2278d01b210e41147af814b0206) (ReplayFast.packedGroup 6 0x315a0e6c74f2e2a0dac0bb81cd0b1e47fc48a844517be143c2b2953b174511163a7836b2e2a163c8ff891d0f6e24548b0891923a60934b8e953b2e2a160416691d90762080c1a58efc839b1d3cb8a836b02ee04648ff8919122a233c0e68bdf178e143c2b28ba307060bbc1aa96b324d618d427c8c00839b00340e682ebaa7615fc3a441cdae2a0dac126874f0c6247fc63889b9136a30d448c82cd27e24fcc423869911560ed417582ed2f220ec490396dd039a072c2248445046213547c44895aef2338a3d4c3f90c41056e66d874f0d721e5448e87b7122a489c48b928f123222ac8e9851713c6279c5d99715059a4be40ad8a41039a15d433886610896113c15196dd2166386405c40bf8da20e7c16c90e3017e032cb09975f1fcd19ae0bc8fa50cd65d5237ec1792f1253ea313c36b0c4d192e0bc96368c4f2fdc7e18bec86df0e7c16c80bf06dd12b684893fe88a336dc62b8da70d7205e474443d1873e09547518de8856f315c8a68c6082ef05dc66d8cbb19b232b4c079359198e240c8a390b50b7632720bbc2b7023205dc6dc8dfb1b22143c3a783d1073e207c6f986bf071647fc48c89151196159463996b31d1e50c21e8c74f180e0e3c9d8891522c2189cb5986350c9237cc45387331ba616ec6b141778eda0adc08c864b1b762abc55986fd070e364c9ac84791216240c46591672d360e7c6049677049a1e1c4d4817702ea0bac63a96b30c6a194432484ad1bde37d41eb83d10d361b0ca6a87a908a222fa37ec64b1b760adc08c86fd1bea17c43a88d930f9e0b8c1728c7529165acc1aa81050c6a19444db8dee8dfb192c15b8119103e192460497152d6626a463a464b912a192c301839f1d423d0a325c895056e04641c393f3073e1bf432497f32d66192a44ac11926da0adc44a881f0c060e2c18488df0cc61974bf291f891bf57d497082e50d7e31ba44ac8df056e046444a948b28625acc78381e1020a3b4244acf430dfa17c444a48df856e046432497152d664fcc37e8895afe6192e5f6874f2fe61f3c1728ba2856f046415b864b19b60e7c6fc8dfb0d2e0e1c60495f3146d192e15b83870c96335c65d8cd90d721d3c8ff89150f665dcc39b8cac8c970adc1c3864b1bee36e43a79201122a458408c839f070e4db4313464b8c960adc1cf8db702324db42c0464b856e0e1c34b8aab073e192a427cd8d1aee34e48a4884e8c972fb4321d48d0e9e60f448142b782320adc6dd8cdb0c8637d43a8889518ea37e435b8dfb0c96231c3d993591b2522566fa8df905ca2252321c11926da0adc6fc8cdb1bf631d417294331206459c3218cdb0cd61aec1b48d650b763c92321cdf91bf631d4a19890b11561a5c52b8cdb1bf631d4a19890322ce3024b8a8834856f04643218603056e335c65d8cd916461ae4ba88919122a232c3d994330c96309215bc6430c060adc6fb94850d7e49846e885bb1e810ade321860302321ae43ca89191196237c6f982b70c971d143ad94310c6a59ca15bc64311be37cc6dc86030d721e5448c88ab1196046463982b705ca254c6f6874325ce1e5448a91611232232c39986231ac6080c2dd95e51ba6092432549538c6e602c34a86e91ac60b1c065978c91bf180c35c8795122a1ecc48c88cb023250cc9ac8c490d725acca1886350406188c6c646438232190c66b8cbb19b25d4448a87b32866200e9b68c248c8704643218db71bee1d3c46f96b32862191c10c8deb06d61a6c40148df8e9e2a9c63885810e7256c40a08deb2ed62912321c11926da1ae43218db9155a31cc3a786310f2a301c48c913b028221d41f885c51ac619ccbcc8d268c871ae434b8aab11be56c4321838b1435237e5d18bed0e72610a44acdfb1b265af4484968c90fb143ca0f47f58e72458a3e7c7670e6e143c990935886131cdc18446438e721cd463645819bf2335c602945b18e114f63a194a4879711e48c141198aa2046408785c30b7a526446e8b7f1b6e35846e88c050896145c1e5839d252237c4275c7511e710f2e66b8179066709340c6c3890af9046608c8b8316c61d3c1e59173031a1a8c540876f001a53249ab8b1f161218c457886d105b2581423f88df2c2506362a8811916c62d542878b830e9e2dfc35c83cb0f2a245c947853d28a245cc0c682a928ca0ccc5c18b630e9e2dfc35c8795122a2d54287838b09d654ec58485658e7e23c2275cb83071600345b1874f16fe1ae43ca89191156474c5aa876f12ae254c27585c516de165424f947d243e4b3457882e10ce2198416690b323b25b74ad987cf084e089406b887e89d72dfc35c8795123222ac43485bb0b1e2d14599905708861a64b6e879d0fde11d21e5c1190aa22e045aa83cb16c62e0cc078f1f0b762dba1e5cb8116aa1cdc5c18b6313da2dfa199d633163d046608c86b129925f6c08c94650d620f2c6dd8d930a1e45cc3b780c3031a0aa466d876d09d616ec2c0858f06663ed4b028c0926ae53b463a8df505ca1cfca9e8683107113ae66d8d93018617142ca8dd51e4a51f49a18c0911524a1cb3b43339bf21d043b780c31b7616ec2c0857f0b1e359479780e71a52110c1998699013e11d4432916710de19cc1fc8df523721cc460482e30f0d04661e58dbb031a0aa42a884eb1b2637ec2b287f50a1e1cdc08c86428acb143c6fd87371bf25a3408cc909110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc175c00d05d50dae04b8b1f16122e0c5bf8b630e9e0e2c9008915088a2d5215bc09717022e0c5b1874f056e2dbc9748b54856f0dacb6282b686d7025c58f82b717022d8c5c1836b0716495c48a87b30ef628921b5c097163e2e045c18b630e9e2dfc35c869714b260b215bc36b2c660ada1b5c09716c60adc0c58b6f0a2e25644fd87750c4a05cc5c1825906d656fc6eb8b4486d71acc5c08b090e722e0c3a78b7f06d61a5c97a4625812e2e04584873916c62ccc15b818b234e2dba15bc09717022c245c18b63130e2c7a0adc38129c1025e0ad94c9012e37ec15b80c31b76056c3ba82590d66189463a9639267e0df48168173031637bc6048dd50d361cd4305890b120622ac92987052faa11046b292050d9e46ac6fc95ff1be918960ad8259012e5b549088dbb1baa145c6fd81730aee180e918973a856f180c31282b70c4f1654540460382b6099415bc15b2daa166415b80971b76056c69496d51baa145c6fd825918ea180cc1f462582b6532404b815b2daa37546948dbb1bf6145c6fc869904b21dfc301c90324a614f638e963089c7112c8f497d488c71ce47054097812e58ec0ad44519b72374cb1b8d62856f0df488241cd8d8e38ba04bc15b2992025a0bbc5992209025e04b8177056e056c12c82fd039a36e46038dd307831b1c38e975485fb1a9c12c8775157a057c1cc86d105b25814bc58fe1147607843e38288839b07346d38bed0f72607a0e6c74f08a2240c3bf93230cba0bf204bc17702b60adc04b83c11b72301c6e9874f0d8e07321e0c46309c6240a04bc6a704b21dd455e839905b2581447c90e32f16025ca9483c105121e948e444e3a28e494c2288da71a1e2fb4af38711230911b6184877c88c74e1c9918c3488c304d49e244518e9e451c3ca86c717ee145c97543e9ac4a0d221b5d76b06d60f2622989f8856f0adca64815a85ab118c23082d484cb0e5454594c107fe099216ac3e900590ade08c936d056e3b340ad82592daa165c7fb92b324210ade0ad8259056e37dc6c7980f2d46374215bc15b2daa0adc9de81731ec50ade0ad96d50b2e1ae412c8395242244540b9838d2eaa2fda0e6d2611c3905deb6a815b823205dc0e68cdb19761d3c0ad82b71502163c66387411c762c8c2f88cad13d21dbc0069357184a1d7c3ad8fd706960d6432b975b0a6a285c171919b09f50ade65687410a1e200c645875b1fae18d466989d109f247348fa415b839a05dc66b82b7198e336c65d86b9259a112c64e84411bd2056a15bc177001a0bac0e68cad184a1cfc0bb800d19ae336c3a08cbb0a1e1d3c3b79681056e1ac40068cdb19761d3c3b483872e2a0954b2e8615193a3dbc59183f9122e592c312928f05c65ada15bc1230d621d049008919122e24544558885104e1fe48fa83cd056e163c22b879109363f9413c839f1f9e0b345d942b7879a048c39f87411916274434c931523da07ac31a83151c6e5e6c1d6846d0339073615b81cd02ee04649b68d931baa1d043de8c74856f07340bb81190e820adc71d860307160b546bb8da71b6a5d9c0bc86bf2cca24548ff42d587161d0471d8603114e35fc6e785f126da5d9c3b684e318c10ade0e682b71b6e35dc6d3838b2ece05e4b32891530190ade0bb800d079207343b7874f056e0e0c1c58f53114e0b54a3e85c485ab0e2c900891923a61ae45fb82cd23e24e0417783550406525215bcf5305aa0ada1e4c177039a16541e4953b056e0b545338d771b4e114468786032ce2189c0a0984685ab0e2c35c874f24023a2448a8179088a35fa0e6c177023207346dd8d930e82143c16a8e3b1bea17c43a88a370eda138e172873f1f450b560e68dbb1b2605dc08c8df909c6163c6dd850f0e82030c3b6876f2a7631d4172873f05aa3024bcc947d1bea35942f887510f861f1441288cb135658b4a6a42d585ca1db4a75953d05aa0d2c41c86950d0637bc29e8df489c7030c17586b11b2634a42878741018631d439f81230ebe1d6c671834b0c6a222c4d5899110523024467825509f259746f78d650c8e138a16ad4eb2c5a61320e6c177039a0b54224c58f15010b560e6817705aa35dc9ab8c571d9a1cfc9ab8c570e82046405f875f0c7a2fb216ac1cd02ee046405f971526ae1d3c224874f0e8238ec16a875b1fae18d43a442d5abce0b523a4c919122a233c2228c3509f231b2224cbdf0c6231220e6c177039a11246db8d770d721d242c7838b2f3254ec3018c571d120b9439f81732e3614348bb47498e8236dc1c5876f1a1e003435882552cba351428084cb0e920e0c1cf90f28e930e2c766839f2d023f8a224c1cd02ee1d04224879107161d223ecc67122911d263a7800d234a1ad48ff8919119624542c7953b0ede51f4bcc84570d5e0e7c3a4844518e231bc61f91ef30161ccc1018c6d0c6a47f4139827f12b60aea3a4c74f23fe24548b0891910ea0a446c78d39189236343998a311d1248841fc82250ce2094425587d9109d1606172873f07165982224c1770d6200340e682552cba0e7cc23844909ab0d541c1815c88930e2cbb5874f23fe245426a84450892363a26acc6f186a5cc4c358c3e8893340469c8d8d099661aa222c50f0ac907360bb811906d65c543a081cd1b6e2fb4166824d108e1e5c1d888e106961d8431a86e90d321a546878db30b1e191ca9d86030c62) (q (ReplayFast.packedGroup 6 0x242c17288cb18fe53541aa8d1f0c6a1c824a9c957194e2c8c1fc8697196e1cdc305890b1196602ca6a895319bd255e2d2869712ae527c6f085f10ea24f446c487f526b231ac48588cb309e3c224abc697060e35b46ad85f10ea2145c0bc87f5291a0a14621890b1206232c9298555070e50c4101862321e218d49958d6692a718d43a18f090eb60e1414090fc8c870464321895319ce35bc70183f9216a1ccc48b8635251e0e2c3a78da123be3ab42a896b318f9254e3218119012e0c1c4a98ca50b4a61946674953860e16943a787951232245446592270e9e0e2c9868ddf1ab21cccc0586351bb24cac6c3844518d11b4e9b686a92701190e08c86d316461afc3a786430d2e254c1fc90b50e664bd448b86350e161cdc39c928f183e5b0429d49538d2e2c8c35f874f1466325a369c1190da5213e6ab91e317a91b4e369874f0716213c46fc6c51201213e69e8d690d7e57f2369c74f07161b4a08cc097023216944278cc51b6205e46a7844b1b96372434b888b805e35f2427c84f111636ba44fc915244e5a746bd488b9986353431d8d7a909f213c6d686e51a95213e34b884f197248b464c484f8d2e2aac42786b90d2e0e7c10c95b12862312c305890b11565b0c12493ee909f1a5c5e6922d17d51f1e12496c28233025c08c87c71ae633ac70486bb0b4a379c225864b114a22a443a92872cfa306c36b839f2276086412a83f12e6a0b12401d16707125ae4bae47c78f8e329c6748697293e169466847c78b4a200c3e38de502f25f548ca92312cfa243460c877b2d8d1f1e34b86bb293e2a4c54b8d892d1a2b0448587c717fd200e2d28d711ab61a5c28b81790efe240c92985768f8f22ac347c39f14ad046604b81190e9e1a3c6528cb50d8a1e5448a9227146a1694667468f8e9e16941c5868f2dee246448a922722c2192cb5c8d871bc6111463487c31bb21a542508bfd043238a2347c8a71ab112861c588ab23a6093416696dd2f221284ad941198d1e04623a4c7b30efd046608c864399463cfc65941198c861ae434b874f071a4bd439b81192b622eb2347c0970d1e1d3c1c587490b4a1f1c6c28d570d8a57f23e3c6970d724b8439b87350f8636023e2c21928611f0e0ff987e8e931d3c0bc93288d1f16941c5868f0e9e1d2485a89150f6626343b4d359188d1d263a495f505ca439cafe8c388e931cdc39c8c388de731a43188bfc8da73ca4900468f8e9e05e47e1915121cd18962f786f282331cdc39a8cae812f025c2e1830916c6025c312811929c62d1434787490ed22df2347cb450b7a2dbc5c0868f16fd189604b949906122d145b18097023218945be83a30da61da63a085bd0eb62dbc31a86038c065352369c30916fe189458f830917021a5c5b18b7d0ea217c45a28b550e6e143cbb9916312162c24b0594308d1f1a5c5478b548613025c184868f02321d043ad875f048e0e743d0867f0b7a4dd417b94c1030606dc1a490670da51a3e04b85c3012e04642de868f1976369c6a28179089632ec9b688dd18ae2fb498e953c8d1f025c18486250b7a046446e868e8e2b232c94786828d1f1a3c38a8b23193a112c28b87410eb615d431a97f88e2b1a3c0bc85170e821d6c31a8577114a22a446592872cfa300ca6a8bd08d1f331c6e78d5117ee1d043ad936d0c6a3184a6a92b52a7918f616683b08c4b025c1d19291012d11b68d8846c8c074714bea45559b3a598a236c1790c7a19842bc43098612526404b43338a2e180c8ad4309812e0ccc2de839d0b860c246fb8dd11b1e358451a9231121a1c52184c097066616f42e18769061236e45548dd31b224f946b18df30d7628d4225875107f222944519217231e21d4465928f0aaa12944d891ef29aa14fc37182252ba6412c3ea8089053602da184c333012e0e743b882f7151624148df868f012e0bdc34b87690b7a170c1ce83092dfa182c0b9890324a611b45f3857688db0c2434b860b1206494c312890b1196369c6bf8d511b9e11b4287980b0c6a4b746e683cd26051da604b8749873a4a4238ad32325f631c2341d6b723dd11b66d38c611aa2373c721932c88a30fd40dd81af0f7d0cce2288097023211b41d185c305de5acca458355066618d4082832b136e07fc6d98deb1b9a38346ae44518b7a025a199ccd91ba605e46dc83a30b8650c46b184510666080c10c88a526d237ca31ec60b1206494c0bc85790aee19c438c871488db025c2de846d19b231cc6c88dd302f20b946dc85170b8611446de88a31152209c4008e5888db025c2de846d1206494c2e1863d198e32b451a8c9c8c7b025c2de846d1206494c2e183a30b2e1a0c1c2863d21e91a0e330869723f2453c6e8463d88da240c92986251212209c31e812313563f641d496aa8c7b35dc6bf949f1a711896b7d8c4889bf0b941b5c50f0e7e592c41c953c85071acc1418496866736e466c8dd3180e358c15bc1790a2e112c1994097856e532404b811926d9025e04b8b1f16120b941b58b8316c61d3c3b4838b2e3218c457886d109be2dbc28b8e1f16f60b64aac44df812e2c245c18b1f16c61d3c15b836b0c622bc4006971f017d0dae04b8b1f056e2d8c5c18b7f06d60e2c3128b6f0a2e1d3c9008915244e246445591d30ede0034a9d889f2faa15d42ca8b450ce21984223947d15e20b34b6e90b32b66109c26f462586d6) (ReplayFast.packedGroup 6 0x110c0068d750e821ae43b7812307ee06344148919135648f41a58e0f1b550fde6868d751b525a041eb8ff107de3faa103c38b0e9e42d410388a7122a30cc2228cfe87970e2c1e58d351876350c67794fb2526594a1e5c38b0e9e229c9008d37187a111448a42ed8b1a0c1a13dc5f104f5081e34c838b2e5a094412984cb08861ae43a790b50f3a2464020886908e6081c0ba82ed15350c1e3a084ac85ff355c6a58c4107161bf2168c179089611e2109d13b2c060f1c8ea4207a16a246445588750e9e132c33991e10f3a0fdc168921d016d06362659212819b26e4066818d17b22ffc5f4969d02f2228c454882710024a1c7bc9357174d06360c682070c760e2c4ad420797d62f3c1c5874f2dee24542229357174106365e58bdd0c7e2f6a066c9b9040e0334ada821305fe0634b3886c92f8637946d886a32f5e0e24126876d05ca1cfca9e883b1072474cb2588d11bc10bfe4268cfa842735046be8d890c9622a4943967d1b110336ada820713720e3c12682ff0afa03341838dad1a1a084c9ab8c5484270b94a9e883b10725e4c41382131b510c1e1c7874f0a1e229c318838f2dee24643a083072f265eb49ab89b318c63aec1e54307922e4a3c3a78d1d1866388c1aa83071a3515f617f838f049a2694450850f109e229c3a08895187a4db478485510c6a194431c8d5285ff0e3c12682ff0dd633f46ba844302f220fc2be46eb871e1d3c45386310dd526966a1966d19dd0bfe1c78d3705fe34d2103d5b5040d1bae9ab8c46840f26e44ef8741040e1bac5fa8bc917fe2fa49e8965324a64d5c6718ba68dd7063434c82cd109a132c40188e10dd618d44018865049a56ec1e691ed134a59c45028dda934b36244d88d98909b356cb388d40840f081c9ab838b12b6269422189d1109a2faa4e8c38b0e9e42d4453891517ba11145d0495b979a229c5e7420793be09341c782cd0f2e23849ab820723c2256c68680cd19f9081e9f989d10d32081c69b8c3d1d5a350a4e8c95b19dd236e2f788da937316344dac7412a7612b24d8c5ef040d06361268cfb1a4234640bc8517089606324d6d7d12db926965e1895b914242d448a922722c2192c5e28a691865255e3a7925a92a741c47a8819120790d6e3a2835a92230e148824907a746026a355cbfd1bce37646f186ab1bbd2406166869913910bfe0bc82fe91eb09341c493ae86b70d6c3af46f394a61d6a369c74f0a2e3952202c5af012d04667559544812b025c2d780970b620464202809488c344ec23093888a67095416c978b2c46080c8f78e0688f36124c1b8a9a880b02d41c296070ca23f9a15bc17930760e2c14288f523ae155205ac2ef073e3c24482865706dd025604b85a5016a02546758cc3194a333c2998bba812b02d404b85a5012a306c6e58d73056e379a04ac119080a05e423c8d4d17e6112c41f809488f31d3c23c863f8c9648c448d853b87165bda23cd0f717ad10166d78bfd0e9e1bcc6ac874f1c6224548b08917251e24644658745071e5ec438c8f091c4618d4a6a8dde83af47bc14f933c816b025c08c85a50dc2075c23c8bbd19a2331465386c908965f54452923110ea232c486877b19be1e9496c8ab7164617c41fc94d523de4cf42528225053602d44d6840488f3075c2d2847919721b9464c447983ae609c2d2847930ca1d3c5d8838d2bfa32aa23ccc9b17560e343dc925683af169429d81d717ea353c6d8824d02f20e246138d7c83af18fc0eb81790c964654918890d0ef659f44d28a0f181d0f2e3288fd703e3258452941d78186007454c8bff07124f446c48737079611e469086a509ee05c46f08751120e075c1718c6b1e124db41aa8d1f0ca2195c2b786a907861b4ca0b853503e118fe6ad8bd92cfa05e441e92872462243c7828d408a77169429d863f0dca2facbf98d748c7f18fc5e6453b8e9e14ec362838b130e47fc37295fd122a311c3d98f090ef619446c0453b8e9e39c429d48a18e9e33c487b8bbe913f0f5c402c6d10d4e0b647f387010c6a131c8e34213900a61020ebc76d05ca1cfc7b8417184261924a7689f711f60d6409f81d713a605c2445cc850e6e24443be47cf879a0f5c3d28c9e8e43232c371d7a729a9190e31a8f088c7f5fcc69a453b8e9e2f2c1c589872bfa2e6c35f8f090c922f4a183c3f923b507b68d784108233025c2d881190a760c1c6e48dcb198a353c34b81ed1b6205e4225888a83db372c6628d7d14f229d46e480c315821f3c5fa8c5f070a0e7c17281ed024643e41a58fdd29622652183c53b0232025c1838d4d1b861694661926f113e36ba183c53b02320c1c04b453f9206451c93743078b4a0c1c6608c99114232e2183c5a5060e352c6e086c50e9a2402183c3070c7e1d3429f86e52fc635d231fcdab0dca352229fd7e31a6914ee08c86430e42381c6b98add19d6382426789531bcd133e1fc86c10ea217c428b844b0c962294451887511964a3c25584a51362535429d853f0dc6133c31f95d3137a412c3ea8253016d254e2d280968f9f1dcc1aa8d1f1e124db4177852313fa3b447558acf262e5512390c0970232190c4a98d711c0a0fe4360875115ae2b6c3908de50a2e112cbea918f242e2294451923110ea232c947890d094a53548f7853f0ef6109c06b8225029e4f52390c7731c0a1d442f88ce91ae2030c6d193590f9e))) (q (ReplayFast.packedGroup 6 0x229446583cf0e724cb434b8dff0e864a7c6d19627079a151cad8863506e1072e62184991ae250cc48192530a2e4ef40b98576815305c404286e50da602549de817305ee30ec991890d0ffe28841cc8905015204ac69a8d4702461ab43088fe90336065ca34809f075607a2054c69b121a1ffc48488850e724ef40b98d350a22048c96e8811005e14bc0cd819707aa113c06c80a903961f342b14171812a58ec0428095012e05c417a83331a9e096453d84610ef6283c6df4333812a025c1998c432faa48c4486877b18ee273c50743338666126628b8499265a1dec5268d6711461e9444283cd23ea350224cc6a704b2145c481890d24a61ffc526849909ee48446a0817302464b74b10819b079a11049bf44999206494c28b853d19f50bd604a808502e20bd462f8d4f1b92096423cd43308c3240c92996cd1af90bd617a8c43079f383463f42f586660bd21b8d4d51c090bd65ec8d71286624244138885007218d434b87390a2e350409192dd0a5e0f342a893030ec6359c1a58601062905c6042809705ea1b4c3728c3b14422f3439c93bb0e9a3524353817085eb02143728095010a1b4c61d8a1f143a2f346a582f505ff05ccb1941d787f2075a042c095012e0214b1d85a51b5e356417f8de70e9e42d448c891711964a3c9de82f707324f942308ddf036e5ad48f742ff8b4a1dd41ca8a8b05ee379c5fe838d18d22414097976d1b0d0bb627b86a50931060e36083f910ea232c255974523dd021604a963b010a025404b85a51ab60bfc1ca82f72dfa060c0b98c6b0e722a646d88d8927a204c49ac8123121224347ee8fe9110a209c3ff837123ea066c0cb86b3079a027c1d482ed120a3f4c139824309e63fc424b81bb255a28ec18c90aa879718d401c42ff98d60e5417b96fd030611e46c44085812a021404b42e987f2242c38a8908810b0e5404285a505fe0ba462a932304b248440c18c551aea04c40918fe9071a2fac17383ca85d302142d290b5122a1ecc174876885ff096404285a505fe3154908859b25665c5c6ba42ffa16a24543d982e9270e30ca174c3cf2169021612c96a3187a350c256846705fe2f3c1738399010a355a173c2d90da25f1a042c15f1452288c51382590ece1a5c35c94331216242448688ab0ffe0bdc9229169277a49ec0b98d550be234dc10a81232d7a00b40cd819705d20b9c1dc80d9010a5052256c74f187a1ce49dd8bcf02be34dc23cc59b02625c5a109c4792a4e084c7aa4479922a489c51a8d7a888b3534baa86bf042635aa1fbc6c504b248440b98d7b146a228c4549231104e200448d952724a21c4c72c42f58d2e4c8c48787b7121622ac39c86e5071a4eec16696dd21660bd41da8711084e03840ab834d173a21fa1e7c9150f664c8a1e5c3990d8a096448589031156451c85a8dad0d2e49ec29f8daa85ff1d3c39c93ba85db027c0ca937305110856b07821504e6457415d422b8bce2c8a103c6b912ad025604b85af012903362af94b4816b093431887970e22338a04ac0970b62033404a8097040e02d46538ce9198a32dc28785a519a228d445188852b6a538464a822b19be1e941e691f526ae30b2115c3d723ea08aa05ac207019a025404b87412b6a0bfc05a8cc1193227746548c870d4628d4918891b02e238cc5918cbd0e9a2a94af386d1175d02d6ada82ed1962145c3a78c971946320c3e79185114648c4442891b23ea579c60e80b517550bfe1e783cb19820bfc65c43cb87961d044dc8ccd07ee332432889e103fa258437943f7ab6a322422194e10a1e1d3c39d83d7070620146118bb123ea220caf343cf99660bfc65543cb9946326c17fc58d1501081e0668095040e025a176c44b088e320a103d5b5040e329c64a8cc5196e132c3848cd1146a229443488751346281433983cd05fe337a103c2ed040d0bfe1fc986d23d90bb635c95b50e820bb422592cd1952321c51a88a5031a38cc65e42ed85da169465c42ed8d7256d485a89191c2e21a42c68cab1912110c265818d140a3322103c6b92b6a326464185a51c5e326a066c0970b620254066809682eb4db4a4585512dcd03369ab80cd02ea0bb410342518cd634da103c7412b6a081c128820705fe314c63f8c4318d61b4471a969d18f61c8445242ff840e1d043b682e505a2048c39f87bd1bca34843688e351bc20b642f887512ab220ac40c42d1a7a236246a08da30c9605e422586d11c6a22946de8d9f10ea0e1c3608514840f081c16882ff18b630ec62a86d11c6a0e2c2888f8b18b10bfe3a087bd1b5a34341c586d105b23f9cb0995590c6a131c7d88da885a30b4417f838b114e5bdc63389190da238d446586e318c90bfe8a68c3c85a3081c287874f05a20e2c2b28ed885a3081c17f86d10716229c16c8fe719e2584caac8635098e3ec46a94207840e34d472e8d74840f081c1c588a72dee361448c86d11c6a232c7f3984f1b05081e8a68d3682eb033410382ed0e8256d40ba82519afa36c43de8c5e82eb1d0416883cb02ea272c63584cf308e31ea0bac74127a20f2c35d82910f7a2a4c69086990886611c6f083f90ea21cfc172876d2c9620e43fd85f10246553c38d8819296620b41e7825304a23de4c2081750f5d0f2e6ad87bd18850b466c48d4114b6133cc238d9e840f033417686b9052256d41e5838b040e0b4462a8d0d0996) (q (ReplayFast.packedGroup 6 0x7360e781ed04a207341548ce9192a0e4c26b92748553073c154860d0a2a22bc2e88da309ae342a154c1cf1a42379426b85651b1106b6434869909ae37a42208475013e22ac12a86b12f3a484c16381ac839b09440f685c7039e1d3c15482d30a2e4bac45685d1053a0d340e68c90869b1ae497c84f3259a202c5d442d3999a13cc64442a9839e1d3c172914d071618c4a5b8845115a0ed41d9834b069e0d342e885cf0552038c2ab8a89151a0b4a154c00d0e821dbc27984d119e22f1450383d1073e473a128c1ed039e0944154852e87834d7c2e842a9801a1dbc154436382f2183411988af1152174440084c70332027cb1f4315a3e6198492342a9839e0aa4a3e830b13de15f2185c51517d10aa60e785151b12368c70a8d4084a307b4006876f039e0944154947d07824be428a8bac85530aa485a975119450aa648b8915110a489c4bf8cab2faa325a128c74f05ca45341c586311d5a1e64aef94b71b0a2f7448a884511c21ae412a947d2d8645841da82511b061f641b141ed839e0c542c7830b03da171c65b8479055107b62e383150616163c00686b10e82073c3b7847903da0aa62a981231f760aa47f941ed85ca115c6d189ef17d20954b2e97991a8207b426897991b3e0fe48d286b514be0e7c25481730312162441c88730a7e0da22c4ca5f23e617f4c0587311b320f8c54a44a987f2115c2c485230a4a17f443988e5094a12a433080b30dda56a4163961d005917f6397850d07f21d4494791f30d050c2e3a08791039e0c2c28a800d0d6232cc35c92f92ea22eb448c82552cba5e641cf88751196325c59184d107f21cccc0591ef095218d46578203016647f413982ba8617073c3a784570b1e0b941c58799296e24544229161076649cc0b9858908f21434b8d830b0a8f3eec0d88fe4862b073c18a854719d2325426b8565196d151e18a85bb039e151c2bec5151b45151e0e789ef0a8d15964bf85532dc9151e2e380e70a2a17446858d4117d222cc34c84430d7621d445597bb094a239c31a83f1157d14fe33884a4862b073c18a8515190a13cc6594315839e1d3c172838b0c6252dc7568845115a0ed41d9822d069e17442e780e30aae14fc26b83152f52133a29fca5514a20b4a18ac4d709a20c5229ec1cf0e9e14f46118c1f0a2e154c97590c08a7b073c8a6838b2612311a299c5330aa64c242e7838b115a3a5c6144533989e13cc617452f996e14564bf85531d7107360e689f31c5e050435f87aa89e73cc4ba8431599ee33b418a8cfa89cf139c67784d71a95139e26893aa899f342c3188bc0895b134489144998d9638d223cd2b3026214948bb44619e3a28d2222ccf71d52355a1b2c38f06ca5ec21eac4c91a5d0f3e62a8c21173e21ec0bc883f1ccd0f063a783cf0a2e4bac1e0888112fe32ca1e7cccd0c622fea1e0c74f05ca18c43358bfa839b333464881cd17710e4e8a392532e8232521b8c6cf08a61dbca70800d11b23992063c4e713b21b3c22994c92476069c4fd8f11079a031c05785971f310d0631a875c86675d546c3431582461cfc89c42f58d4229aa159c919122a39dc48d429b977a306c5ff8ba7183252340bc8517145e0b9439c89c484271a5445b4205887a15c2063c0c72b51075e0fb86172c8a21420e5c90324a648440b982328337145c5664197834a48420b8c095299202120afcbfd0d56377c166838d2bce1d0c0fe891d0f6e0ec41a583410406086c0f098530c6a51aa054c56d137d021604b85af012e16c404a8097010a02a40b88399032e4bec6b98dcb0732057c70482e70a2e34cc8c288a5119614ca0afcdcb1ae632040e58d330d76112c28b8ae10732057c55e82f7277a0e4c0b9857b114a228c4548da51f8a085443a888510021cfcb1391c303360f3436b809f1c0e12741fc929c8397145c8c288a510ea19cc1f883f92276381a0cbc171012a021405481970eea072c1098d4c83970bc49d081730a2e375c17893a102e61dd422241978152021404a817107322af43ba8097032e072c6a6844b0d8a0b9cbc58fe705b2438cb028515040618d4a94936510e647248f9974310ee370a0e5c5170732072c22586c52faa2f9445241cb87322af43ba86e105ce5e2c7f382d921c6581467c82030c6a54a49b2918523922294c3d8644832f02a404281971a9a31741fb8094832f0214054809502e24a246b786b924365d520b8c0952c7602a40428095012e05c46e58c1b032e35ccbea88a51146221446588750d92145c640876b0d4e072c27b8da523ea0f34a7687a51c0e38046fe83f929aa47bc2fe933d0536138a0e5cd732faa228c442844b190234cc6d28fc50e7e0acc4f885511fae38020cbcd7304b2306c70482cd1902372c22585172faa229445188a910ea232c4558885104e20040e58d330d6636947e2873f056647d42a883cd072a45a490881732566065c17a81d70752381cbeb831504e60814c3f8e0085eb3f947e6944d0bb206ec8da8e8c8397328470441718152021404a81711a9a0fdc62e4171810a02a404a903330ca09641e08bd6815302540b8963d012e025404281710152072c6a78c5f07322af43ba82f51b920b9cbc58fe705b2438cb0286512a5247249b242f584be11e20e5c39903965f54918890d114a21d422582f50a2a3f9c32e86c10c924cb463d42f5afaa48c448688a3110a) (ReplayFast.packedGroup 6 0x46e0cb811b013e02140af8c5d18aa1ee4372926f1c8230ec62c838d0bce2e7a0cbc09f010a046c0af81cf032e1b4c9808c46832f1d3c04f80850236057c634851725d622b477f91f682bf5b5408d809f02be31746108c4502ef608c9ac415f813e021408d85bb0e9e073c0af9301183e237c61c415f9856455c628411b813e021408d825902ee057c0e785c70b32065c843415f82ee046c04f80850b8e057c06381cd04b2484417e817304664c8c4819253228e48545f5981d1a8508ce6d783f71a9907362e380c7039e14543a7825924220bf40e686d326461ce448193bb046507360b990330665057e04f8085039e1acc0bb811b04b21dd40af8251079246ac0e693231206451c66e926f071a2fba0e6cbf325f2371a0afc09f0d6605dc08d82590eea1d3c0e683c923563a0c3ca89150f664c8c741874f04b20e5417b921102e65d540af8de2839b027c04285c70b8a05deb6a811b813e0e1404285c7023605dc08d809f010a07341548385039e171c2cb84530d9e127c76196f91d8241b40d281ab035e02bc9bc943b207640347c0944b218e0db4b9042a98236027c04282518b8e17120e6c09f070a02140e785c720e23b2476385c528fa50f486481cd04a20b345f584e9175d07360e79071036243e41c6838b0a6229cc5dd41818d4e587a08dc09f070a02140e790710ae6171ca588fdd023644148389573035606c40d7903d201e43e47c195150716021c0c087e6813f027c0b8411380be561205ac5c70b29027ea64809f055202d40e640bf80ce09ccaac40b5816a02fc04f82a9186e317c3b794e1093231ec6298d230a1e044c62188e711220662089c0c308ba1b3c447826d11b231340338635022502fe15480b5013e171c3a08499017e0acc6628d1917ea35f4172953d0e7e048c41d88391322233c413834b308207ac033875d2fd636fa159c2b3196e3254591897f110e21d447385bb194d0ace2dd82b305a225fc2a9888122ce2174a9e819918290b466858d9f17d2239cbe4953c85670b943b68bd91a820dac6b642a9816a027c16d82a918be30b4635851702f215dc45492872cee06b45d342a985b602d41548db1198a1d043de8d7c8553027c05a82db0dc20dc415441ad8da24d1416c81ac85534f440e7852f0a2a0b946c482d102f20c2c1c48dbc816b532405a809f05660aa41a682d3039e0d3c6108c31173e09343638797115a450c2dd8c3a869f0b4c3a78799123a1edc48d87b50d46073c69693090ba21b3c61784c918710aa615982a8869b14f41e742db8892027a169c38d07162e62159c09f016a11241598c2109d23152159c09f016a112429e41cd8b8e189a05ac09f016a07342e382650c4d02d60e6809f0b8e02d431342a98552027a05ac09f039a0aa40e78741093216ec15982d30d8a02d426493c9071a0e2c5d740b5990e33f4a4080b517850b4e64c8d4905b62f32159c74f0a2a0b4c1598f3521690b4e2678c848567325c3188bca8553171c05f4233ab462f3a0e6c09f0b8e2a041b8858f0b8906b635185851501067626b8ddc831b135c1e0414187325bc204fd4c9039e027c0c6819d18be29ec6e48cc51b6227bc0bc8bf5039a05046e286b7046634640d687fd105220ec7bc8d7c8467030c3b7947c839b36c46a7860d09a2493a0cec18d013e094435c819d039a30846188c5505664a120e6c1cf039a277465c8c8705664be40f6926f175e3a7464c41cd8d72073c172838b039a08cc6864251998213a46d6419d831a027c35c819d184231543068915250906760c6809f039e067465c92f9175e07b464c84531bd107b626885d1115e22b4913868c833b1ae40c6809f039e0b944f7819d08a607346f48bea839b05e454d419d839e27bc1c582e50d722a6c92881791232245448e8a6514c2350c8b087b724420ecc0ce83b4831b027c0e781cd03da317c6e48cc513de2fd4bd48dc91a9e317c0e78d1909ae35f40c68829116626ac2ea834b0aa24d520c6c6bb088621a40c697cb1b7d08ce26b93c883db073404f81cf03da3304643869909ae08cc5d797a91932450c4569147308e61ba119c38d285907b60e6809f039e0e2c0f685bb09ce352c36293c883db1ae40e7838b279216ec27341cd813e073c2e3876f0b1e00340e68c5f1b9233144f78bf528fa353c26884791afa048c7dd8fef01ea292a0e6c00d013e073c3b781cd18b630841c586b925f24f245cf84d128fa30ea0e6c5c70b1e003422b809f039e1dbc0e68cc1195211e409181ed1f760e1c1c695a5175e1cbca3e89051932076c26880f51fdd07360e7838b03da07346bc41ed8b1e048c23c8546839b27bc35c838b05ca603454d8919122a24748b087b70b7648841d983b51a6a28f451c819d8cc619c41a78ea4813f073c3b7800d039a027c29e8c7f185a31ac70a81790c1a310c11988af1152174494384d72cfa30dca3e8ba6813f073400686b1039e027c63f819d186e1a6426b8d230baa22cc43a88ab2dba2e9c12a965d308e310c4738c7a833b30b463f81cf18a606742dd8c42833b154c2e788b111724a3c3db819918f65e645d383892fdd06663a88862813f073c299800d0d62027c1c6838b173230a412a965d183e12b460e409f8b1e1d3c0e787992612245448d891d0ff21ed43db85d10b9e0ed41d984c701c6155c1168d3b013e06640ce89af123d)))) (q (q (ReplayFast.packedGroup 6 0x47e626973c80db0894748403b807616dc0ce94c9060e16ac2df806d001a1ac4a6f806b0b2a1d043ad91eb0ede5bb4bf3855f023e06f40a1831321a653e492081870e5e55bc9a9987f21a1050e01d85b7033a532418385ab0b7e01b41b690a7001a1ac4a6f806b0b2a119c3a0875b036e069411097e70ede047c29b8e5b03ca17ec0e583730246050c81282270276105c1dd88ee8287400c842975907ba420208fc03b00da16dc0ce876f299200343a0823280db00ec2d585b706da098c13881af03620d5ca258e9f022603d40769505023e1dbc358806d0e820c1c08a806b0b2a050cad482db13ea1d945588a3b077e125a16dc72f14e2079c920411faa0a03b41c28ec9022a047a036d18b00d909c617e803b0b6e098c1c98bb7060e16ac2e085bf0d62537c03585950e821d6c1b6835906ae00343b787bf258209fc138848f015e120c05690410d221ca43b282db00ca193c538960f0dbd0b6e1b6835906ae00ec3ad87290f7e098c2d585b70a6e3dec16d8a5c85fb00ec1318393176e1d042d586b129be01ac3ad86570b6e0c1c2df8595035a0db41ac83570a6e1efc228848f015e122c52e872920820b6e16d82fd13d226ec52387bd14fd0e4e91b836d86da00ec1b5819c8723086c957437387a641f21b6c03b033a1ac41b1436b8ace4d521b1c74129be01ac3af434f81c2564a1a6c8c106e50aa628982a8833b00ec2d5819d007652fc8824333ab9617a2185c14d1c550ace15990d885fb1724ba6904285b740a45088f74800b001486790af053e3df2169cf0d1eb90b4679b854e8567435c7be90d50fb640c20f3c1e72db10aa63158606853703c474042979e224cec0c342218caa0882149ca3b2b5909468968fef0a5244620cec19d007508cea0e965a84434004789814f1f2d057e835815f207107362b5856900f5072e32392f2833b098c1c2419781d646820c0ce691cf1057e0c88f4c825f17248d441238abe103421690d1030e59a478840c79a4a29ba04fc42d0a1100ee01d85bd0076031c01d94990076170c0e7815f025e027c1d188dd030241dc1c496f1024506065d28b9f174238545cd415f8076005c097c0850b8e04bc0e78597210d04be0978385007606949ba412f810a027c01d85c3034a06c477493a7024643e481e838902f2237488541239852308460e8e151845047e08f903c82370594936411582ca04ba04fc03b013e1dc42d88309039e04543668ee9258e0e740de811b070a39e4091812f02ce05a44e9904f0df241ca091c6cd0d4a1dc4a2e829709060244a8593790e01046e01d81151dd21b34963809f0ee23b548f38741001a5a0408d4115807616c446e8771074652e433f8115002e0694a1e9375070a43e4864903d074e4384a25816b01da04bc08fd4391fb9045601d83a30b620c240e7809f08ce1e4c08a907120ee0e141af82f72c6624149bd81bb036e3ef47ba90032a2a1fb43f38841256e0e44b8682991e6609e48304115807652e433f83a3252216c418481cf0b7a23742e1809f0ee23b548f387412d02045483b8fbd08a2048c08f8f7502be1d7c3ad835706b20604bf3855f036e5894209905325760a7c5ed4181a0ee1efc0e3848b04f202bc13f848f0672513c77d872920a241e4829822111f9057e0878f2f05024b3c69e41158e820e8c2de916f26ea0bdc08a8527036e00ac1f4834282371dc43cf81bd09221efa04fc03b013e031e2d88308816b34742648d56813f00ec2de809f007602d406340e78b8e14042739082818f0c1cbed839d2bf5027e01d85bd013e02142e380c70a02073c2cc811b01ce0e1487f84e707aa35646b7819d19f1046e04285c70b32027c0638501039e4c8c481890d24a61ed4073838521fe41b427381a5035e06ac2e7811b20763e04806855909a2137416140e7810a171c2cc80e68237111429697d51a39039e04294252c65031e01d85bd010a171c2cc891129c600ea04fc5c30077027c04281cf023600ec62f8c812602314a01dc11b013e02140e780e7007636c46e593230e72243448787b50f6e11b42e785d1198a15440af8d19018e37242688d4f0eea030ca3e8bf500720b3431a8293076d031e08d803b013e039c6d88dcb26461ce42368cc51206494c0638d4f05fe53f2063c11b0076027c04280e71b62372c39c846d198a057c68c85c7018d057e6e582ff08c500ee04f80850236039c0e7815f0a2a00ec12c8d8903964c8a01dc09f070a021408d80e7039e171c0c09323121a1ed42e785d10ab2094424f803b0b3241b40d781a503563e0481d900d01ae0b0a01dc09f010a046c0738385039e14540c0932304a2240c8b38197039a0e140e785c7053641c4a9e943d007633a20cbc09f010a046c0738385039e0604991890d0f6a09442e881970b9d073635285c70b2e14bc1b18d88832f032c24f8559070a41c47c181a50356035ca1f41819bce33ac0bc9071034a40f2073d6d5013e021408d80e71b964c8c48687b5039e1744481916701863314a9e8bf50b76353c29684d11a325c7c6e440e7adaa16ec04f808502be4c8c48687b5039e1744484888512fe240c8b3811b032e039c0c0852d192a54f45e44181994e54f45ec40e7813e021408d9323121a1ed40e785d10b8e039c3ab83850301065e0618d41196e1344a9e8da32e3e2fa20afc11b013e02140e785151b49) (q (ReplayFast.packedGroup 6 0x1aa08bd203191e497a02dc03700b5044e02092d2821b1a6446b40fb82b225da061c6670cc9023e12a861480d70e248ec40698ea2253a028cd03124a3412005c5831efd002607b8439137d00060058001011e069c1e680510bb617847d4800880a3002c0898000801701ac00080512556002a028ce930002002c07a8050801701ac034800b00021c7c2f280fb0186267c3ae40c3801601a400085e50d1219dc06140fb80023a7c33b80010d12030ea1d828a80d31c7c3af806900d7002c760406980d21c7c3ad8001288e06a2034c5db0001002e00080692556002a034c71f00d21d74034800b01f600041ee943b24e208ca034c00b000219fc2f986770bea267c38095451de200042f2950280174db40c0400180023b1a004c1a70be6030a000cef10016003438f800102d238fc0868008801b159c03540098ae210f43ae40018e3e000400680091d5e1d72006c00d0e3e00043ae400d8016000421e8009034e0f34343867704f2125c034800d034e0f34343867704f25fda034cec50016023c0d385f30ade030c29a400987e60006005808f0be617d42fb871f02de1d6407d81170232178c21c800100d63a6465f82dd047201a4025896512be25640048e951cc205ec0e890651c9908e6ae5875901f608ce344867705110466005875901f6023c0d383cd0cfe1a1c2f986770bea17e42fb86fb021a01ac08c8cbf04662e145c38e6f2b9a589495282792ba2125c67a8ee48467069c7538e9a822f002c08b85e300d6059e21c87d082331d6407d808f0231045e08685f50bee002c0358cbf0eb203ec04781a7079a17cc08b827904e239bc5698b848233069c1e685f315a62dea08bc00b0eb219fc33b86fb011e1cac39285f50bf21c7cae68b8d12d239bc19c82392c4a0b040628116821b175c005ce932a32002a07dc1a7079a1cac39285f30e3e08fc18e8fae80173bc400580fb052e1c7c3ad8eaf046503eea80800b011e069c1e683af16a9002e749800b0bb2043438f875b01f60f54757824706ba23fa086c71f0ebe0cd4005816701f7131c04785f30cee17d438f875b22e218d4757824725321e0427b89f712ca530c4a6893f12761d441fc84430c41030e4af894707ae24ea005c71f0ebe0fa407d85c701860ca404781a71d7e3af470d800b1c8903ee810867f0be619dc2fa8335021a03ec13a870102324a6207dc0c30b8e1cb419680fa866b171c74581a708d23bb2160c33505810ca60d3841f08423b7a138c725009a4a9419c8a6c84670d5c1aa88fe81871c7c3af80c30466024c9f6827906f108ce9b680c30b8e09cc07dc08f034e00dc1e685f31dda0ebc7458e9b1c9e10840aa8b03128a2d5c07d81ef0f81030e9b6871f0ebe48dc061418195165c1a061c08f001a069c1e6867f0be617d41c2937701860ebc7458eb316b22d5c5ae83ab124904667ed8415011e069c1e68eed075e3b6c72791911cc5023e0c0808f02324f4c33b83b7011e0604938867f0e3e1c041e7875d31123c9a08cc11903024aac1db411983020edc04792710cfe1cb42f986770bea1c7c380803b079e04643ae4181876e08cc138818104e20ca404782971d8109c61db823302d20ca421c808f00d615c2119c329046609c47d095cb1d8108ce1db808f065210e403583930fa208cc396827f065600ea1c9c39309de0ed60de81b7291600ea1c9c08f052e0ca20c0c10703010ca601d8f0906520edc3ac808f034e0f3434386770726125c1da836300d616741e0937c876b0edc1948169087a023c2b84393876e05a421e8759011e19fc39685f30cee17d438f8393076a15c49fd806b0e020c9c120954486530edc3ac867f0e5a17cc33b85f500763aac195954506521c021bcc71f0eb6091c18f92810036059c33b88ff1a563abc9de837929060fda1e7c35500750ede9b6803a86f319fc38f875b0116622214bc00d27ed04ae2e38084811f0edc047812b0bae0f3c257412b8e3e1d7c14b816706f24db409543798e3e1d7c1bc829687ef622417042978e3e023c1e983b7034e0f34395867704e208cc27785830bb20a5c2cd94e50075023e1e9808f07ee4f0c083963887ef023c1e0871f0ebe023c1bcc3d30d121cb471f8378811f023c1eec5d71de1023e00683b7011e0f742ec83d307ee10362d2859a87ef1c7c3af875b0cfe19dc344872d06f20dec13c870111e619fc3438725066e4aa2047c3d30d121cb41a683b707aa023ca85871f0eb60f4c33f867704f21c0447989fa87d34db491b43dd8cfe17cc2fa871f0eb617ac3af843b048e3abc07892992f8e20248dd84b087ab19fc2f985f50e3e1d6c2f5875f08763abc69897c725310f4e2e385ab01290f3e11983c18e3e041c95f875e876f069c1e686870e561c7c2ed85df0bc240843af8fa9048e05ac1db83c101da2574ab495290e5260542628e6b1dc23bac7248ed71c7214a42518d3702f2325a1e0c5df0e3e1d7c2ed85e107823b021dbc5db034e0f342f08fa90bbe1a2439683b7069a0f0671f8e7d1cd638940c98e48876f55a4b1c803a876b006c030812c87671fac06443a7a8ea510441143738bba16521b6d1110b92444a189d3b51e2d0bf608281c684e3477473c423394fa3a12011c0f52341006601180190042096c5504225ad5a1e22110c4330a0507962458a08839712e4a69419d8006043a0a1d1af0819) (ReplayFast.packedGroup 6 0x22ac9138a4d2db90d06180803a81cf17dc597803b01ce58ec64340e7965e00ec1a080e7073e50c410182191a26190cc294341870e0e2c2f940e786be139c5e183411a2a538424c80e71a2634643a683830c6230c21a0c741059a0d0468c810f26da1d7c618834b292d0d0616687410bf2343c1a0869329be1e242c68cfd07062cbc68687bd186117e635e82cd0712093454e43418e821af41c4824d108e1e5c1d888e106960d0485944e7990e2f0c68b84e71a221a6c55585f781ce3462273cd17190e2f0c50187430bee139c1668d15265619046188d190c621d343d18d1289cf17dc1c484e706960d54a4b8c308bef18d43288d152b6e238c2fad1610f662b7c3c344e78e8609343b084e71a322aac34b932b1a2a17d45348c308beb1b1c41d928723a6247491e82a11ca6344a273ca030c82043c68a40e78b62343c2de8d0d01ce1b3477492c7073a06f46438b2f039e05e481440e78b8616c468788dd1786345428084e7021e0b3486c944d01e62a4407345f3a5f6321a102c2ef26da3c2448282048bd317c43a8887d29a917962f28af90bd2240ca6c45e995ca1664c108afa8bcb113457785e50bd257b457345e98b322bec1ba8af1089a2bbc2f2852d15da1d3c572838b0f32245c44282ef29220e0c575850f2466516457945e595c61134577859915f62b94575949107160b94b3085b715d911362f28ae50b322bec1c5837515e2004c9188aed15d628d422645e595ca166457d838b06ea2bc400988931112524428b874f0f3224544788ab515d517768d885748b3316f4a4c837515e22bac5778af70b822bb42a985c315d21344a63437586ea24ac57294910b622bec3a7983b07165c6c2cc85a515dd1666389859915d64ba449545998b622bea05ac0b509ae134467841f583ea0ed60d8803b0356522a0fac5e329c207d42ee859883eb1794a9496d1076a3b0ca2e803b0e8a15941778355269a14bc77e876103ea3c1a2f2c5e50bba17a22f2c5e329c200ec2cc85e48bd300ec2f2c9311e9d178e01d83d329ce0cd22eec7730afe17662b2803a89471d3c90785172099066e38e819a84af096c12b400781ae128c003459b92e62b022c8cb9516d22d6cc078b7488cb175c1b14373a8622b549a6436f9582010447a43638b620c7606183730b1a0edc5bc8b5329922c749b68b0707163ab42d58b60818716c41db83730b221764061831d0b5e1d0424c85ab06c61444232875b0ebe3f5c32b835907160dbc89f86c70b362cac7c58b368b3738cc4ab8b6488cb126458d8b1716461d3c36294d107f2463c1c3838d0166438c89f436396322cfc5ac8b51071601a218ecb3d16be1d042cd40c386c617641db83730b2216343a0936d0ebe0d2c23285ab01862c54597858115fd030e2ee873f063a2da4592874f07160b94061431d8e7e144435c8ad9063a53ac1c582e5227e138eb8d808f0e9a2d9a232cb5b165a1ae422392cd0b562d421b1c3730b220edc59e8b950d322d7c2ec8b290e820d8c9b68b1308ca1d6c3238b910d6e16bc2d58b4f0be21dac5b687510cde138a2eecb0f15b22c12061c5110186496a2ecd4c906e511965af8465171517563a387a28b373f5c7198b8a86670ccc51545898ea21ea22c2c52d00750c5e3a2875f062e13ca1b9c5d90781000600083728033000400c429b80020a6a08ac0010229046e000811a85070004141457d800221222b5c00126f115a600087e4830f00040c345658002347a2acc0010c3d155600088d884db0004136454780025bb229fc00112cd14f6000860e84ef000413b45338002212a297c00113f914b600085dc8a2b000435445138002618227dc001156113ce000913689df0004b4044cf80025c7a04cc0010131131600091a489730004a3e44b180025972257c0012c0912a600095be892300044eb40918002024223cc0012a7d0aae00082aa88d30004a0e44638002554a197c001065d0c6e000831a88bb0004ac44451800246fa088c00102211116000946e882b0004a21430380020c0a084c00102111036000920487ef00048d143f3800246f21f4c0010d210f76000873087ab1a5cbcd43cf87565d621e0c40d0b160cd41e08b770b62162c5a98b79079e05dc58e43cfa6b2240c8a385af168642d41318b60878316c419a83c1079d00fe1aa803e879f2e5c2d78b4d251216ac5b543c1881a0cd41e083d5079e1a94a7685af25d21d347eb8b4914022e121e7c5ab301e0f3c5b443d58dca16bc59f43c1866a10345af83d516520f0435294ed17220d8c32f87510b562db21eac40d066a2d7c39b83d50b4e2d3c51a9231121a0f74516877b17150f76bb98b9487ab2d7c5b683c10d4a53b45c885af0ea22d3c32f8a8f05c61a6c5c5825900ce3384139834c87832e5434b83c0879f1a5cc07922d0b5e2d021e0c5af151e2d3a14bc635052d0ebe35294ec872700043ba947c86f31e54937874f16cd0d961c6838b15c90d8e172936d16250d5e33e86850df50cd62e385ab010900fe1778344804f009c01f432d82f21552194c6b93032523218ecb1d162a38bc58d42df87360c1216ec0012bb10b069049642852f080cc29428b800245ba138c737160508e63638364811f0e7c04741cb8bc2072a119c36b06c506a637c890683230644a0041a781a23bba0c0c145238105ee16f84fa82330534a29406b8d7a))) (q (ReplayFast.packedGroup 6 0x79620f81f0829b01d4038832f029a076c830414d808e0cbc67290d92a523d1410e81c1200a0794ac14047808e016e1ba9060808f0824818804721ae0f9c1a5821d00ea01c403180790392016c7a28f4b06463df41f590d90832560c0a6900487d701e4031807100ea08741f390d7008e0824818805b1e8a3d2c1918f7d065e570a191c0d90062055c19783eb21b2140c191849f2afe437a1f5c41902010c8e1978abb0a15016e86e832300f20cbc75a80190b6e436404b85c900b50c8e023832f0b29082610481a520c108260de81c9037f0f9c1a59366829b06fc9b34047808e437202dd45121b5011e86b804707ce087402d8f450062082483081ab200a053419190d9261e106493181a50fd640c40818a1286470f9c1049061035640140a6805b1e8a00c486b848521aa06948188103064603440d78f7c8647105c023821d065e498c3f594230272436c29b94508413016c7a2846721ae011c1f3834b043a01d419781c902ae036410490d9090a435420b83230fa640c4a0697d728a20f96006904e8413435c02384190fa6519c81891990412556c11ac1bb1ef908260dd92ca80b7119c86b804707ce0874245848f21b2435420f803707d641840ab80e10412016c3d89095093e4b2c4078241046a0fd485783e50522083a1f5d0d707ce06ac802814d0476016c0d79412847706bc9654209a1ae0eec01b841f008e0f9c10e807500e201e40ab80e111aa1ec4429880f2d62437c11d90af03be016c24f92cb07ea0a44104405b808e107c01b821d0f622164191807500f20cbcaae887f00b65ffa104c21d04110f9e862807100c601e452e4153865e467c55186cf02a50f4e83081e91ed6024c86443c1837640c21d7c00d0fa10dd6197950282670cbc75a813309790d362338594836b08c474841b3a00a06d40d99366865f0cbc86d85d721b90cbe86e855106c505960b290a30e8a0442176c079043a102c1dc92c885cf549496c8f7d28265642123d0d703e3559c86a41b3866e0ce40d990cf215e3df415d829f0bc907962128419083e436c86b90d50982150c96c41539d6a03c424385128267437400cd50b1416079435380188257091c39440eda1da3fd2055c1791f0a004c3888719246257c433886692ec102a61c58f2a811713fc045401f8ca21e943a1801b1fae0f9c75d801f03e1006e00d80a90cae194427b86a52b6a03b405582e681db006c05486510bae2732055c5db02a5006e07680ab015213dc00e812b0bd604cc2c585ab0eaa018402f801b003e195c32c8527065e0a2c0059768825703b44ec804d003e012c05486510c6a13dc1d795b50ace1d643368345306a0b8c17b8fdf025625b44a6896512be251c49f87350bd103b605495b509ee02ac32c80ed05ce1d4c07797c70ca200743ac846522b20f0c2b2828b2122413a173c3c10bd503b6ada8a6314a60f02055c0a90cae19643fb85db0152018417382ed2f8e03b427b80ab22b10bb605486570cb20bb452786f52b6a00742b5844108ae52e42f1837512da25d44a88947071a604a176c0a90cae19643a987550fee04ce025804d1e0102a627b86a52efa19ec2fb82ed092602a4032801f07d609d43a1959c81535df427b867b0bee0bb407780a90e4617e4784813304f21a9437d86d10d6a1a1416381b1069a0f4c0d58375001e0d241c4820323e220748b08fd5201220d4ab540a98eb602a43ae45f9aefa13dc33d85f705da1a9424985eb0bf2007c336827500cd17e6bbe84f70bee17ac2b7856d0a6917de2eb84f72b6a0f02089c6db0f41040603f804101b200c408981008943159c087444d89664f62189c31311a506060c08cad16aa098c184432785e25c8a0c0c1810c6a11347848c488303113462482ef06aa0604b7580968303113462483550942363c8fc8d9307160c9c2fb8e37240e238c389874f22c21e1c6bb818117bd17de2508d8f089a31241668bdf070606040428b54864f364c2268c4906aa12846c78327059a2f7c0aec39f02b90c9e2268c4905de0c9c0f584a11b1e0e2c8fc8e37240e239438388570c1249ac6c545f38a2a46da2bdcf0927024db432b9486894357bc250844d189247e45558bdf0716207c6c689252bd512862268c491b221a8ca6f860f012d113618085f886c3170404b42d184c6025a13dc5bf0b560b442db85f7094209ec6b08e5d16fd09ee1c5976b0c1a2decbb5838b0c1a603448a922704f61c2c39d85f30ae909ee34a85ef2ed62d141c5980d12321db422589bd117e09241c5980d122a489c48c88ab16aa1134288857b06c209ecb618b7c894316ac2db85bf05a217dc6e88dcd0716603448a87b30942374c39a9772894316ac2db82d11ba20e2cc0689190b7e17dc6e685ef1aa21a542508bf71156233cbb58615070609543588d7f0c0e5b0c6e746078d2a1d3431b92072912409a2fbc5f70c0e185601d8b6e8c0f181c307c00d26d9181e0ff934c8bef5dac2fb868b0c0e18369288915244e4584196460796fe2d141c5980d122a489c51a8b548bef00ec5bf8b090716603448a91612a7a2d542f282e50a221cfc13d95b116f90b462d585c10bee16ac2e085b70b7e05146b28dd5155e2acca45839f18120b446fd8ac10c4a37e4a5e8dee85a30bbc1aa87450ede0fdc1f982d08bf300ec5aa45f780762e0a2f9c44b1a71139e2e588b3115e) (q (ReplayFast.packedGroup 6 0xcbc2c180b902163d147ab9572817301d481881bd21ba160c09a80930166011c197849f0b8a4a4414092cb21b2059c9ef409380ea40c40de805520c23be403a903100aa437405c90d9037a06dc802858300820cbc9b380931fa25044beb84850b29042e1a69400820f06f477c40b980aa418486d804101a60cbc2e4842501f6014e29b8096808301d48188041036e4012020c041218a014c86d8f610075014e03a903100aa418486e8041218a0f4cae590d9065e02e2020c05520c2052c01d90dd00ea40c40698041065e014c08390db017243648648325212a4a8c08587eb0276073c099c5370611042ea13952108364354a0490d68173052c2e48425061214dc09d92c50ac5014e03a903100aa41840a590dd1fa207a401995152b9643243f590d900a609fc9514053808226740a68053048d027e09087f280eb01d405c810b013e4312085c075060204cc802810300aa02e41a5904f064a4a8c4174075865e0154830813d0266401401d80750296034c1d1807105861f9c24f87f10b8a15cc73a4075807601540999005020641840a5813d070e02e403a808701a614dc2e093cd100e4fa4bdb87e70fe205f40b6810b08961b2402a90611d6a06fc0a9845d07c906fe438928b244e45840098a352a7a314a0b6c1310171054e86d87650b921d2a09ec0b902e602cc02a82fc817302e4802813380ea070c02a90cf26ce0a7c19c90ae81733f4407f805520c205440b9944f00ea021c06981330faa1fcc05c817d02fe04f43f387df28be164cb44413d80aa01c4830413380aa4184090c7e900e101d602a906113ca1f543f4807500e2401205ec27f2a223d1204fc31f219101d603a8055013e0ce49b3409f867e01d60598075073e0aea03ad0af00aa41844f287d51026087c84a85e502e60154830803b26260c94864407182964f8202ac1ab200a06940d781b120623df4867810300e242bc15d829f00aa1f543f488131426545410f90c51fa24254190805b8076179202ac1ab200a06bc0d290310362433c02d8071215e015486d816d1efa0a7c15d8087008e0cbca8f89db017a033ca098f45093e2ae486c90d7087214241fc95750242266a02acf7d053e14dc0a7853927c2435c3f687eb102e1f5ca8f80552826083c86c86192bb501c604f8071027a436a038c09f00e2016c29b81ab200a06948188103035e053c29c90d7043204dc20887eb0fae01d204fc0710522016c0d59005034a40c408181af1efa027c86d814f0a72435c21690d9282655da04fc073065e3c9a038c1af1efa0694818804700e2436c099821b0c3204f421c8435085e027a09ec05b0a6e0cbc8bc413380e2436c02d8537035640140d29031020606bc7be8043065e00ac0ee81e1212a00d410b8cbf21ae45e40438439086a436486a958b0776487204fd0d721b243541dd83fc80e3069481881ab200a040c0a7828f00b614dc0d590050a72435c0a781a5206206bc7be8047065e3ad43eb8075288e040c0d880710436285409b87e70fe2102c2e283c70ae6475401d8e7480eb3df424f84b327ba504c86c40718056085c207405b834a40c40d78f7d010e06ac80281030362433c03890db01921fac3eb805b21b2504cac595472a3e02e486b90af0522127c03a809f0552069481881ab200a040c03890db01921fac3eb81af1efa016c86c958b21ae504c0d890cf010e551c857951f052201d42a485c1235202e42688eb521be1c0ca98909515aa098c8ea8531020300ec5ca409f8862100c86f8ad52a62425203ac1a5206206ac802810300e2436c06487e7065e016c86c91a9035e3df43f587d7010e504c05c84c9093e562c86b885305ce511c86a90db1d6a102c1dc83c708561594a5897d680b70694818807100b6436a038c1ab200a069481881030362433c0d78f7d0392011c1978eb50aa205b403a8071098e03d403d90cd215e0aec14f899313162b1c09e85d30b6e16fc2a087dd219649042b287ed1162263c4c0834b05c600ec4bc8817104e531ca0d821f061901c60b68047065e01c455c854322e501c60d790d9282606ac80281a52062040c7be832f1d6a435c159823b083201c416587eb1fa2284c43090c480eb10e421a842f056501c63eb885b2ab6562c4f58f4521b2054c86a405b8356401408180c90fce1f7c07a81730aa20cbc0ed944b288e4f4c86281331fa2506ca9b90dd2fae4254242922327ce27543678784808f0cbc038807503b606fc02381bd2061011e02d809f0202011c0c8c48b21b9011e023819121b20cbc2e490db0a8651420c8c1911efa011c19780970b6e079486e8ffd0075079629b80d3100e08220c8c3e70392027c080804706963ad40f2819107ea130c2ac904e83cb120c86e41918196011c1f3834b00f23ad420a84450dae1bfc2084157811a11f40cb84af09e90536245848f21b20d3c86a409f87ce0d2c04f8375038a4d9a04fc05b1efa0cf47a2810108ce011c1f3821d00e20cbc0ab81910f921f4c24f84cd21b2027c352846b21a24354211842121be269c86d4101808e0f9c0388079065e053419e8f7d06ea0404259850282034184069815702e6087403a807100f243640f28101016207c4010849f27ba1f542708033025a3f42080d0611e8a3dac08041f1a0c202c4012840b0a6e07c4104c54d200907c6069810312661faca1389a12191) (ReplayFast.packedGroup 6 0x2d4c0e785970362421a1a6c5ab0b8e0ec40aec34d02b90d3e1c1803a869b0e0c1ad415d87a20df46558777069a36241ba8c4702ba1a6c1b68d8082bb05741be8cab07162aac5ee82d904aa523c6c089252cce360a0aec37d1956361434b834d1b122aac5ee8375188e0d540ae434d8b620ebc6c2834d078236221a6c34d122a0df4655877707160d3c555923d17ba207c6c1434d8eee1ecc1a643af83020f4c5218a3f06fa32ac5608bdd0dc20e2c1d78d8887a7290c51f837d19562b04b998bdc87a34dc46c343c1a6e2361c1be8cab0ee20eec774821f070e360439a869b0ef6242c467961117ba26a4bba8c4705c64db43a283f30af50eee1be8cab147e290c6c28ac111ba2f721bed22516a60df401d43b1810a2d4a1d7cd850b8634dc35d8771075e1b6c12a948d0182242c1638875074a4d2415e80b3094e3e1c220844519fd0ebe26b84d119fe12e469b43a18e721a7c970437586020d6a1b6c36d0b8e068a1b6c36d17ba0dd41af809516a50dd61cf82ef028a49049c482030716360cb24985286db361c555834f9b0e1a6c1a78d80834706042cb8b5306da32acb1c837d25f6068c94a436db0460d321a7c34f06b700ec5a9434f869a240c8b39147267e606c655434d9b0e1dec6c09323291a311ca5e8d84867f18d4a1785e486670e2c1318b18865f1b1cc0b432385ca08e2129c79512361ed426885d12f06056448a9161123222ac43a82e52442074caef867104a605fcbdd879d094a02dc16794a086430b34020431f82124a020b6c1592729002e005816c82a7002c0a9413d801604f212bc00b04ad00260058008863b002c1ad430f801624d216dc00b05b5073600581cc8527002c14941a9801606a2186c00b0fed0bf600583d085e7002cbb742e78016285a165c00b0a690ace0059468855b002cb0d42a9801614fa147c00b15490a2e005926484f7002c491425b801655d2123c00b133d08ee0058aba846b002c27d421f8016190210bc00b1529083e0058612830b002c0c24209801627da0f8c00b05e507a600595408137002c04d41e5801629c20eec00b14b9076e0058a52837f002c52741b38016292203dc00b1189019600588fa80c7002c48940618016116a02fc00b147500b6005802c80ab002c03d404fa032400c2e49016807f0ccc882400b801600fc01d404da28a1e52025c74d0a0d012648c96f68017002c1cf85e5074625d4024893700c2017c027804d0096018c032805512d22adc4b2874d037e0d1417781b2837f002c1d18975009e01544b48ab712ca1d341cf85e5009224dc030805f00c601941aa81b38c620c3a02ac049126e002c1cf85e5049a0e8c4ba86c7070e013402582cd108e0ec41a5834505c608e2024c395001500fe026804b007d002e024805500c2017c03180650016545cbb44049809225b402a804b29160c1a02ac04912da1d041ff828a809306fc4b4804900aa1792024c04902e606cc49b818b12a206fc4b48697009a1e6c49f8a8f128d06ce0d9915f12e901260d98975037e25a435c8697009a01240259633126e0e2c555892d073e595c15d834b1e0506fe0d98975037e16bc2d2893f12a2006c917893a837f06fc49f81db03b906fe0d98975037e2594937891513b216ec49d986712a107764a68959036625d40df896524de245c947874d07f245ac4a341db836625d42db86e512a106fe027804d0d9618ca0d9c5b100c2017c0ed81b307465da20d9c1b312d206f477441b380aa237449640558dc2017c0318291059a01520c8caab0bc906367cd89710ce505fe35d979e82df4c0492181cf2ad5059e229816682db1d1417983dc82cf1acc1f441538d660fa412d94c4827b1d1412d813d04ad05360e79249291904f60848f1a82771a6426b89ad2a7904de39f96ba82431aec22184cb094d042e34c86bd059a0632083c5d7063902f641d891927c502e611682310dd102761b690768123024404e408d812e0d840c08b83017209ec04640b989322df43a680b90b6e2dba05cc5070b7e2d12049c34b29d502361318b1e80eb538435186511fae18441d7918080e30e843e2405585c20102029c00d22e501160229282808f04843e54021aa1600640109534808301047be83c100823df404690d901d6015483080531e8a036403892b7008e436c03a90050296010c19781030e1e119c67290d70836508c3f581c509763be4baf90df055a024a046c05300e24adc02390db00ea40140208f7d00aa418405c9031266604bc29b85392a4a435a029c04721b60154830808d21b21724029408d808202347be4053865e014c0208f7d2a52011c86d805520c201d480280b9206204bc0c890d88173010411a40718fce01548308075200a01047be80710781011e02a906100ea40140a580411efa06ec8188103008e1f9c09b40479d6a145442987f10fbe4adc03a900500823df402a9061017243640dd90310206071486785511fa2513ca2f845f07521cfc862875921be011c7a280811cf626648a9817e808f015483080411efa071486783a9218a05bc02380e51ef62ae421a90d721aa0eec77c952904fe119cb589094817301540208f7d008e258c0b79367008207147be4093817a4252046c08d2a16437203ac04103823df2020c04100ea40c402a810720c10106049800d008201d48188055036601d481890dd0082))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca4a9e883905ca1db409b8b5e827b1d04066811116261dbc25c8afb0d621e445af8b790a221dac09e8b9102be0b8c17b8b292a7a20e409b821282bf1cfc25c8afb08a60f740af868523ca2ca4a9e82e51072592c109c5bf16d9057e20681531652137c5b6413d89722bec16691ab0daa092412c8b292a7a0e2441d883d139248c452641118ede12e40668afb0d7a114c370874507060bbc9c0851506aa4d342b28b5f2d66118c93581eb0c6a0f0ca838b8b0daa1cec14184c704250336370876f097256d409e86b100761d14a9d838305de4e042c7851509aa0d549a685652d660444231839524d64e8ca8385bf23560334137815f1e7a0b34125855317e904f62df80968173532412787410d72114c3b784b90dc21ac405c803b060254ec1c182ef06aa4e049a685650b1e49ac2f981050222118c0f596b3028e4e8ca838635078646ac36a813d04de151c14183b902be3d1c79e84c7045a0d444188853054210841ed842b0e76084a150d00b20ba40da05cc76f097217941c682cd054216ec3b784b90bca56d4046849f05d617941c682cd0e820afc72080b9123a15443db89390ec10bae58382a386462c7205cc38d0026390491887b51112172c48c89150b9e137426d91d3115645840e882cd0d720a9452080ab0a220bac2ba96870ce2198422782a301722b2a055c0ab16050afe2f282cd071a18d41788647062e246448a88ab244e458471b8661064e15d428882be864f2c1c41a8b1c862f390491e8b7285e30bc47208b0716e251c458e42f1859a246448a88ab22c238dc34a8b0b106a2c82150c76f097217943a086b90dc21ac41c182ef06aa4e0493585f30ec2041423183452a0e080c8d5824905424744c0642eb8e0e1c3439f93f115f9093e12783552992093c1a5803b167a2bfc58a86b9071653ac2f286dd073e032c7819348849f0bc418b85c7049e0bc4175803a85e30c5c2e3876f05e20ca457f42f185e21ac4a648233162a2cbc1c58ead01090c5e3b78317064e30d4194d53b0aca15fc2ca43278682023218bc31726ae00ec57f4317a9920bc41a08b15071602141b58ead165d0bc659e828da6ae00ea127c5952a7600ea030c0611bd1092e1668be8821b1a6426b96dd11c6489c16686bd088e04348c285790496093c28c851b0f59074e34c86b9259a135c72f8013211e4f2442f923110d60564214856103a615e4b4892bd112d083e83f8ad5051907ee1a981fb1029068e9478198829b1fbc7c340ab906a2c62042c091190a0214a648d088123024468580ab17820e3402882cd010a342435c86e1075e0f0412686e92bf20ec468186471a0a48f4c298915040622648b09221185d02ae0428d0900a2024468586e1029a02ac33195f91a0609540d18c8507160ec43238d05247a24548b09221069a30ba0a6c0851a1201440488d0b0782083a055c14d122a021468480510122342c0d18c8507160ebcbcd86b104aa0cb40c084d119da12c40ae80ab1659068e04281a31a1105360428d09029a083e64281a393060ca20a6c0510122342c35c838b247a1a3c682408586520244685836d190a2cb413180911a160db4642877700a233f4369815d064e2f04166838d029a0212048c0510b82043c0488d0926aa0d2ca648c8511ba01445e094eb26ae30ba048c5c100a2170c676869719fa527c2de815c80a3341ca4c835d01222f0468581a31a0a1b0c3a6838d1a1247fc48a87b306fa30bc1b68c85267e01420d1c3bb1a0d0246194820f190a0244684836d073502460d180911a0e0e7c540858d0409083e19381a38346083c0d1809119fa057468394e70da634220d1c15d012233f464288dd1a160e2c4538b2c8123341c19485ab062e3424178815d012232140d1839b91ba342a048cd070b560c5c684877509221434290851f0122083e1cd8d0a8123341c368835d1a0a1d3497b926f0e6a48a445a8d0319da05cc3508091041d0bc62d583171a121d142da84f31a160bc41b68c84862f1a8ca70800d062e472a1bed3231a110d76683837d1a1616c41be8d0b1dd20e1c24c8d09156e559c3d28d030c920f44642835d185e1a6caf98fe717810d7655b86490e8a38ec3ae854328a245cc1ae8ab887a30df4a718d0a86fb12646848ab72ace1e94681869b0e6a207c5e0838d06fa039c3a7933686fb0df41318c8486fb1264684836d87160f4448a923d1a0a0f4c683836d06fa340a1e9c38b07a2245491e8d0511c60ebc35c86972b6e20dc3e38bc087a30e2c3d9898d0ef630bc68194bd291a341a1e0c38b11c2451cc06432d8d62458491397db0b1a2cb4196815c8763341c35c87410d620ec4bed858d11922cb40ae8fc319f90ec61d78181165a073c01d8383076a41ba1d7c635075e34141d88d070c6e340c995832887630ebc1b683b11a120eeea70838306510ec61c58050875f18d41d783231e1230ba1d7d42f17810df634d8aab103e2f021b6c36d122a0e2c91e95e91a090db61c5836d1a122634a5e8c2e86db0ca42ea8d05071648f448a916107161dbc3a2838326564c5c4e1853d04925c721a6c38313850ca601d8b2c8573111c26b921285530ae415442b7828a59ea0d1c1a302ba0e2c15b832916b5068e0ae80a103021a9c16c8781056e1b9459f415d82ba0d341ad8d8906ea068c623435b86b605741dd8d8686b70d340c0815d1dd2) (q (ReplayFast.packedGroup 6 0x4412041c035172a00b42b98b970b2e1acc01a85fb00be422c34a860b1206494c51a8b4f08a624343da8b130a22020c26c83cd0926131c9c1909e8107114c5c185fb0c6a18dc5c884090daa18bc5b694f52c9e45f201ac05f006a020c052c03b1651020e08a83d7088e044412c80dd114a228c9188885121a020c97e80a5172d037612c96c9022902961c086b1221100d608d81110246180409e8881006a342c59e80838a2247d201ac13d1102219408d81230c0204440f785ff006a0b9439e844700be14449cf91f501f214ac23780dd085225cc3dd92b72a1e029404195e2827b017c088813d24a63bda09ed16724a6342c59e881b0ce25afa091c1230ce204f492981451a165afc59e41459996017a09ec111117604f49a0805e8247048c288805e8247048c08888bb027a4d045af97852526206a09ec82505ca342cc208b3c824704448b3881b167a04448b3881b19962d7a08dc05f12f6045601d8b3c822300ec58940f98a220f5c4f881550a5502ce22381d2813300ec5ad405f80762d7a02dc31d00ee0b9a029cbad01662eec029890326b1014e02d8053175e017c2968bb080bf451c9298bad01322ee40298baf00be2ef451a926f0de22eaa059c05b01322ee40298baf0d460d54119409980b602645d880530a5a2eba04cc053175e02cc5d9805f177a17940e781ed0b7e2eaa029c05f177a02cc5d9809917725d4448d87b50bca073c029409981662ecc2f280991776073c02f8bbd09322c8c937891b0f6a014e02985ce8133179401d805f177a02cc5d98a731772026407c8bac81331dec04c40f98e9e2424481928f228e45ac93783f124a902ce2e380b30ace0edc2f240b3812a179204cd4bd1769017e02f85c31755017e02f85b11765017e2de8bb1175a28d492988ad29322ee426885d1039e1662029c553175900b6ada800380a6000c2c784570d620892001c05308ce02e4066828d011a00b4b7886e126ae1dbc2e2814500060264a2394d3035e56a402f8943068656ac101872f05f60be408d8bf90eca2a145918b7316923b4cc2484d1146a27fa02fd503288e0514358876f02d63a7ca258741022a07a416d95a10eca27d411a805f077e4c6a04cc467017217140a2800300a60a34046802d0d621dbc0e38099015a0fd412a80b326e21d0413f82792c1e07949f583dd046a055c198840129de51e43709299233a02741d58040816705144a183432b560aa204cc02d08ce02e402985c5028a071c00180cd051a023437080990166250c1a182032a461cbc5fc93eb1692065c0af40b3813200b423380b900a617140a281c700061b84358876f0e8202cc9f583dd13ea065c86882fb00be125a059c1450e5e0d24a9181e72c4a031416d4099805a119c05c80530b8a05140e380b30006033414696f10dc21ae43a080990a9e44ec39785e506920e34101980d123224548e99227054e093408e4099811a1dbc0cb83f7080e085c06285e5071a0272029c02d2de2119c05c86b10ede0694029855f0b8a06dc0dd800301f2250c78a83432b5602b404c872f0eca18b409140f9800600b423380b9019a0a343a083592de21dbc234965b0d62151c9ab90a70a6e157c04697db0eb618d407c848529f212d402093530e5e0d24101811122263fa4c29910d1eee443a088c3cf066503e60c3809d05160e3407c82d70bc9018e2688b168007000c9b8405388ce03340b9828d005a5bc402985e51042003c8d940538dc2119c05c80cd036e16dc358858f0f1e161c22b81a502e60a34046802d2de21ae4c2384c5027a018c79187d100a60d0c088850905c62a6c58b815f89a23ffa09ec1b70b6e163c3588467017206ec370878f0b0e00b4c2388e900c60f8c54f83df026e1c8c09e87610422196a09ec35906620acc15d41378ede1d041ee40638312061410b8214805b4d5c01d86e108ce02e49ab86b1026e163c22b878f073e07140de95a922ee018c29285230d0a1b7c016831904fe07dc24d9533138d04de23380b9019a4d5ca648387011a603448a922722c2047409b8327073e179209bc6b9026e25045818b3f0156094c388915a826f144451a8575160219c4910411d963a2c5c51a8b1882231b7c15a82b1068d033605c828d169e1d04ada808d09a22d7c0668b6d0aa6531c8d98b78819b2d7cada8741169e03345c881112a763e545898b290b6e04745bc859315f5047617285f1169e023426886bb0b6e05141cf8b790a22112c51a8461114a494c43a88ab115a129c25285d10166186c0e481c70dde05cc1d58dbc8223033429b8b5f169e56d404684d10e821aec4b786b10b1e2de42258a35298e229445188a924a615442ae855b10ea22ac4139287115a129c25285d101a60fc40e48765028a098c3978521165204441c18b1304661d6c39f82e52a7a0d2c31a85e506221bbc1cf811d07560b3c71590128223098c594814501660444589953d0bca1fbc1cf81c72cb63d42088c76f03f613541aa857d073e0e42066cb5f169e56d404684d10d76385c2c78b790ed6112c51a94c7114a22a42a88875250e12941f8913b0eca098c57d851f0a422ca4126953d04ae1c5c5898b8b07064b0a05cc24f017203340888b130ede12e457d86bd059a04f41c08b292a7a0e24126883b23a647c410185bf16da04dc5c886d51392417c34a8b8a826f1dbc25c8afb0702) (ReplayFast.packedGroup 6 0x2daa085c089020e2d743b880170186128435d869908ce1b8489797bd08a25c9c1e683ef2b761d0c435875b11d6249a083c0170186041c2de835b1c1a17045a841078d761a64c0292391216240c43488ab24a6268c37383cd0c6a28d42de930316e102dea178b0c8113022470b40a3a5be5c12044c0a3020e1ddc04680a3002e110c35d80c30d32042c0448123123221a443a814d08e902262f28777011a110c35d869912de0434432886910d6494c8b3886f116623ac7c38c790ba21b9c0bf80d303a208bc1d5943704aa1f544f280b70af202245bc836716520e641c08376821b1a64add8117021a2e2a08bc6992b760f3422184750eee023435d91ed0c6a5eec470886f0299042e051801701861a6465088e311c2219c8a395bb02460f340868b8b021647b2086c3d716bd042e00b80a3194223848a381230eee0234085810d0bde17c45c58647305d04360518017194223848a3812312e61a6422180c311c6219c2398777011a49a4594810d04ca2de2051c6b10e821ddc00b86bb01861a6423386e10f16028c280808d033a4e449aa8ee71dc618d41a597bb11c223b446e886f0f6e17947c385a90c79028e2508362802f028c5a68117169e119c370814505220b340209807002e4d5ca648b45160204ec58b4145822e04445a7411781861a6435c8123123222ac08b81451691045e06186990d72028c5a68123123222ac37386350dda0b1cb6e85e510d21ac43a097b9168e45ec1e6811707022c5c1c580a3169a030c091891910d21a6445596dd0bca1ae437682c70dce18d43a086b12f722d1c8bd83cd022e0e0458b932b160224548b092210ce2484a08bc6b108e24d2a051c7770186119c37080a3022e14dc0aa85a3021e14045a2859d15062cfa0aac0a3022e2d3c0aa9750822f16dc5a040a381862d0c08b8b4f014617045a040a3a30e469c45287390e6a21a45808b47014656f2061c4cb01862d3c23385b126d5055e0a094328187132c0ab80c282ab24543d981548187132c233936b098e2d3400b8b4f02b64d5c58040178b46005c2508b43018617aa0adc46709962d349b594c9162e2cfc1c582e50e7e59842d5809282af05040aad239167d05064819147024504061cf85bf019604042dd978d058e05546f481570716050476784b882af2c74593980f1631055608086b90882114c0a092cd163905062028123123222ac35c87932f3a2cc412780a11675048e09182f70d72607cc0687950bca0e1cc2e8e568247048c0a041458dce5b7419f4123b01a0e1c1c685e504aa048c062c6d7043244ec15b82c5080e031410b41418d72483c0494123b01a49bc769408d811a2e02090d1d5285e44ec15b85e7078e5802017cb8b005e2de208dc24d0bc9024e05f8b6d0242024c05f8b1b0246179408d8b6a824723745b64093817e2db409188dd01261792091c0bf16da0486a4c8b68822323742cc40bf82022da458d80bf02222dac0808b6916360e2c00d8b6301422d8426785e50d8e09343cb890326b22d42088cb6b01ce04842f2811116ca1cd434f810116d22c6c1c58779103e2d9a090c69f15562c6a088c69f163606440808b69163604441c5965516ce1d341d094bd160904460808b690d7e59545b341018222000c5b18b05163604842f2810116d61b840918b4105ca0e3c12686312f621d3441d8b672b6a1b5448080e6824304445828b1b0716000c5b182e502422dac183858d16c22d44288873f09c504861c586b90d2e1ce43bc898d106e2d9c47187c6817f4d5c3c98b050242179436894e1017e06b49a28b6501ce110439e889f16a104f62f385e482472da40918b63027a000c5b6413d81262da2091c1230b622db2091c793071a0a445b482cd0082127c01680e7300e1a648f084cb1dc62384888975d072a2c6a090c32316d9024e9ab8b05021e53249aa8093163504469ab8b6b02031a5c58d8aab0bca09541c586b916a21cdcb46877912162d9c45596c28007044448a87b3123204842f2800316d61a5c080412182422c6c1ca96f102422c6c1ca8111122a1ecc5b5943325f62c12090c949129604845608b6a8243044448c88ab0d721e4c166979d005a039a088c1113019046e4a4894b158104461b286b906f2023c2f3942f22762dac5a0863507e21a5c916818d16c25e6407340038f26171c088800301cd04563c9802c822322ac35c869904aa5b0c35888ab09ae1a6443a886905221ae45b397b916ca1d1c15c8b610b762d0422181210fde21e2080c78316a1029626b86990d7222b447089030b96174437686e7247210a40ac80df045e4e52041d53d1651017e3b784530d9e1554732403585b20954b9e402f8076017c01a802f0106029448181010ef62e5a080cb2916260dc40d68b4f01f3164c2f240a581062ca4589805f006a00bc28885fb0ae6494c8b3915b2a7a2d3c2f2974f00360dc42cb40838076020c5cb869b00be00bc2fd908b006a09645cb87750a2212a4a678b4e8107056c017c03500be020c0888101005e03e405286b304b2046a07cc0f90229046e01d94331206494c48588ab0eea0c144aa8b9123562d3c17f964681f300d4ada8003020100be017814101060292017c083014a017c07c81150d3600bc01d8b4e805f112c9de8173005d045601d8b9681f30e4c01a4083807600d45ca802d01060d7c1c280dd88ca))) (q (ReplayFast.packedGroup 6 0x64484b405981023e0c00c91030012403c0108fdd093e01642598d9521f9016603e8019220600847ee800900b2403a053c43301b101662ab855b00b24bc2040c07d0032020487e80d3014d036610e80ff02d60152069c01922060024807853901d612ec0d785c7003200847ee8009201e00fc88292f12e1e1214110408180fa171c00c80211fba002480784c10102034c0d7907301d610b42819105090a5c3c97840d3810213042e380192206002480780211fba03f40a485370aa6549487d81270fc2215405380eb085a561c28183b908ce10aa040c0190102029e0d790728103008401f81bb0bc210b401e407d810214dc03e80dd0611020603e80590032440c004900f00423f7407e8e7e80b300648818009201e00847ee80fd0292016421284210852045c88090fb220e00fc18790e102721fb4419808100ba0d42040d549090a441203ec15f0033037400c406d8012403c01092e31fb9011e093834102510116019951324c600ec3f0957880330064004900f00423f740228079086a10bc21e90fd220a545488391010012403c0108fdd029200cc3f387eb0fbe01f4748806d125206d411790b12136438486481e11d3e02040238a2a81030494180820080fb038406b815b20e1011600c91010012403c0108fdd01fa05240198043008a45e429b81390fda1fac419808121c201f408c90b102160104071822d24c61064ac090fc8103002480780211fba0524019804300f61d64020910701c6109c47b407d8602002480780211fba0524019804321c20174086804101c608b49319593084e43ec0839106800f1064003404781f61d1401d4045808a40f488280fb0e8255ca022d10520e200847ee818f00324404004900f008a3d4404681330a6e1f4487083a9008e5eac87c8e7b038a13240aa4045a0e200847ee80192202002480780fd029200cc022853702721fac3eb854321fa562c4ce8f83043a03940e64045a0e200847ee818f0012403c3e8956b209e09d402e401980324aac83840198872011401e809b207a00248078ec9220a00647a88081026614dc8b98047014e119c2ce94e1277100f681e80211fba3b2401e9104808b008402292ab007d0116ae280450a6e41c4069807d01b63d4203ec4670012403c0108fdd01fa052409c87eb10b61f9c95b8ec901b2567c0538f8300fa4414242847b091243ec097918903720aac77c412f893e12dc4f590fc81a7034cb9540dbab964412069c0450a6e002480780211fba03f40a4874127fe53848c695cb1e42036c7a8849f1f06193409c4045887206940de90f90fa22652010c0211d920592010c009201e41c4069812f207a00842e380452a5d0086097903d01a606a488190710012403c7649105011a41cc0108f51026614dc29c90fd096610b420582dd0ebe00a43a2813082674f343f392b70296020438793f908ce15cc2ca412fa57e06f47ad40d381a64acc097846528560cd2097c0d325661d1488280fbaae6160c84640d383523b2481e8953220a0d8c0698021a7ee4d5c01040d3a0e244141b18009201e440c8809073026604ba022c0e1008a440204dc0d9030a3d42022c0df01b2034c02290c91ea23e0c2728186808b3b2406f80d901a643247a88f832a520fd423e848d055500f600c9438801306ac83881b3032e171c004910320e644140c6819d036e0cdc81e90f9038205840ac8f830756432401e809b21f6441c01b81c32a3e1f54022814c801307040db903d20e206cc7c180fb21fa06a47ee803302a2067419b90f90756432400491010832562c3ea87590672441c02290b081f7058c0cb85c701f6071e2178570832f41c40cb819d036e0cdc81e90f903823e0c0e381511fba0d5485241c787f6070e14f814c83533b2428a415f838e441207fd0e10452057c84d40fb833a06a47ee85452206153487e841b20e214dc0d98197036e070c81e90f901f603fc1d59073219200f4b87889c838f0d8c04641b381a607047c141a98a963b242b290a4833b070c7ad4197820a06dc5154191a31616720c6c4210852106c08b90fb220e43f4242820d0966113456497430a010626081804301c251da0c3c0e51d9209d4135827d213611e41fa850505220b6415791071382082c85890fb21fa077c0f9940328d9061676480e101be034c88090c91f0654a4359847d04d611e415583f482bf43847648223045a08c485890c9220e55ec13b415b835e3e0a0aad55b1f05053619c90b0828b06a456484b929f1045e20d842121fa0efc87d410d847a06ca01ec243086603dc01e410b846e06ca083c435048e573c120802b03c6096ca10954881770b346b0408d83020b4458f83611706030c5b7808d071602ea061c5b7012d02960e7838b2791028e197883f2e95005e08380c30246028c0448017122a489c3d99239021616dc052410b946a2dda052c91b0f6a24543d980a30112005c91c8b6b2fc2169404640a38112005c5ae8123123222ac05280a319421792052d22f16a625144a08537228e02942cf818081870224061810b002d028e00b84430d76030c48c891510ea22ac3d984a507aa48e41f886350145042e34c8b9716be601491c810b1716242c31a88692eee4c0a085c699058248e2083c4670112041c232859c820f022406184670dc2041c5ae810b0a0204340ce90fe821b023489685530b82) (q (ReplayFast.packedGroup 6 0x2d1a07dc0ff0186011c1c5874f0f32246c3da85bb0932014405e8b3f0076265c8fb40bd87160d7c36284c9017a029443a80bf18f22864b8240519502163c24c804701fe0e2c06185bb0122039c984874f0aa6073c07d8799166e068c48b404784ca112402380c301fe16ec58b8b15163228642db80be808f112406181cf007616ec083804712361ed4028810b0b9e154c64b4051820e011c48d87b50076030c0e786e1228614b407385cf0aa60142023c76f01fe00ec937981f008d042e2968c98820f00ec1bf81f48187037406140ff81ba030c14685bd0b7603fc59e8017172a2d7c5a780dd020e14b45b68cd500ea2e2a083c28d0b7a0994594876d0b7603fc59e8017172a2d7c5a7844309920374067873f093201d45c88b8b0d821a7446d889f023503fe14685bd089203365ca8467019903f6592858116b503ee06e8cf3039e2caa07acb5b002e0212072c573007600ba070c2e51b790376a6484651369036e1c5838d00a50366113908081af12645b94081946a0202069c77d0efe1c2c3868663050a0da205cc69b170d02ce22583f91dba1c12058c6851c26548c144404780a6011c59140a789722d2a044c0891695028e2df8092813f1e9c04640879662005c5ba405580aa0adc89d825d04c20bec54240818d2e112c35d8f9b09a205fcbea84a7094a172c2e8822f01aa10740b64067910222148a3890925d9009601d804c802300443b186570cb20c32008c0870022076436784ed02d608ec040401188ca021c0ec808702d6007400d85ab0476004428980b10d96009420985e10e0601ec13a843f00ce0fb2008c0870356027c043816b04762a04051824304120d5c0d880a71e1248447eb838523920042053c75b0e460d22051c08702d608ec3818209047e047a04fc1a5010f021c0364011a79600441048080810f13fc27e81dc81031a9c37d406d86c617aa026c081010e2c44ada80d900da2c0458380a716262c0c0268a35161e48c404dc91b0245021e06c8b07010e2c3c036809b1601021e040806d1602036458380a71626006c4068087160902060368aff002e2c3c04080d71609020603680d9160e2c0422580a719622c4a036c0d9160e029c589806d016602342df8b050e9e145c97588ad01022bf458185970b2a154c35785cf07921794363838d2eae4b34009844f1126490c081809f02f902060408aff08a6029c58980d9160e02cc04685bf160a145c3a792eb115a127c4978b030aa6172c2e784c701c202e41f884192236179436380a3071e0cbc00989191126474c921814b03120b0c16493ce8173154c3a7916b0946223433497c48103036458380a7162616fc5828447259a1b1c35f808081671194036c0b315fa01b4a648b1080db09c40368b0f014e2c4c0a09772816701b458780a71626036458380db01a62c441c580b3014e02e2069c27101b22c1c0538b1329ba034a06dc5af011903469df812280db01b40468a8116220364583801b08ee16ac57f8c4b234e2c12036c0d9160e029c58980d124de2c3472080a700da2c4a068c0d115022c4206cc5bb019d034e2df8b04819f033c58880d315fe005c5878a810b1a0132069c0cf1622163c0538a81005a2c3a067c0d3160a033c06bc5ab010d034e0538b13160242d4068d5e11605033e0538b13161e2c04067859f160a1d3c34b86c514662c0a067cb0f16020234581889b0b6e2c12064c777018b0e1400440a7ade6029c05bc5b10119029ea4c8b0f0b822c1426883a30b7a4a445838b0d1586154c581409b8d2e2a3c5814087809a170404385bf1601021e58980870b6e2c1a043c6e516210136a4c8741009a5384006875b0c6a3f5c5858499161a2c0c0468b130e9a017c580850711862c1c8d98afe80bf5384540805f0b65013624c8b0d29c22c0c0468b050aa61d44a4c8b130d7e1e540268917098e2214947819916021b3c02f82f515fe48cc5854081827a2c3203ec56f04f501b630c8649016e0d9202ecb3b002e2e4a02dcad5041e03bc14340598e8a016a02ac39f0189011e1778120808b1c9c0a9403f88ca55ca019c75105d1002e0f8800b0afa0792011c00d0ebd00860c99688803342342cb40098012006404d9070803300240678ec9035e3e0c06b80d101aa44047a890c90bc2008400c94470395006600c853280431bdc289801988fa15aa004c03321c201f400c9103007e154c011907301023e0c2e38009201e00847ee80fd1d3e01040d281b1019240f487c87eb010e0a64b9740338042006401f970f00fa440c2a9802322021094004900f1fba03f4019834b01fe0c2a01fc009201e00847ee80fd029201b4023403da5e20d04189402380fa171c004900f00423f740698023007e5042011c07d0b8e0164069804521fa10b400c91030012403c0108fdd01fa05240218ec901ea008c28186a508ce00f429b855725b2102caed90a921f60ee436582ed25920f641f48055108605ac3f190e1025208b402e8267219100f603e85c701a6002480780211fba4bc403e85c7008a43f421681a50079011602c807d0b8e00648818009201e00847ee80fd0292010c20d853901a6011406c80f5014e43ec06d80dd08ce0d041d340dd83ea140206dc019220600248078539083600848bf8fdc81b300847ee8009201e00fc97840d3898e006488180211fba5c3c2949105090a) (ReplayFast.packedGroup 6 0x1ecad540d59e1e053c29b804101aa0c3c89780e3035e06940d88f93208a445414c978f2bad035687781b120a9010e78781350a6e1d8c3ad897d213a421c0d781a5021a00de0a78043226a447c7c99045008210a401b80d5020608bc90c410d8b8e3a7a085c755063d01760478bfb0e6a1a6ca56400180020172083c001066904160008fb681ff0004a0b40fd800237b207dc001182503e60008bf281cb00046a640e1800237da06ec0011ba5036e0008b7681af00045b540cf80022c9a066c00116b9031e0008b8e818b00045a640c380022cea05fc001172502f60008596816b000463e40ad800237ca055c001172d029e0008d62814b0004603409f80022f5a04dc0011b8d02460008d6e811f000460b408980023822041c00119cd01de0008de280eb000470140698002324a031c001181901860008b8880bf00046d04051800234fa025c0010709011e3b9825505aa155415e40078a72001a022c22f0bd900fe000859c804f000401f4021808a0d549b1802704fe09cc0238147004201dc177813f120a0e7c1a28ad50d962adc854826c804300041aa82ef06021dcc2cb8e4b1d6e3ac4713822d06a220c41d687df1d0e00840cf8e6c808f4db40138355008a4d8c13983bd0ae1011601383250af5009e9b6835505de0cac0b481c7156e01140968105004d01161aa82ef065605a428a86810d4e11fc2b84007800e51ec1d9402d9656005c5a5402580020312009c88d251e489c48b88bd0cd2483a005c10f26d9000e5ca838b16490006009802d02e6002c000800326ae5324012803b01261794031975703aa145c0708b2880274dc41c08383007600940098060805b0a3402893c1008e004e180805f002606b400080930016012c0d680010016000c3b7802d011e029c5ba80691719004e000800b0006037404b85e503aa018c03a8323002648c4016804506e2047203ac30100bf002c02f40478002002c00180dd012e4f0404980610bca07540238063230e22a491892870026020a031c2a316f1018600080930016000c0308b79163a0e2c756837480c30004049808f00c2018c58a8f671645018e28b838b1d5a388404840618002023c049800b167a2ca45c8918705ca17c43a888a3141a2d7a028c28d26ae0132022c00b0089011e59e8323162901165ca83231649002e9ab803b293204440008047021e4d541a580dd011a4d5c02680452992024c9b880030ede53ac1668b1d1632010428b855304d2139c0058062808f4d5c02694c900062dd45928b5b0b86237407c8b4a808b4d5ca64830701ba000c2ca400b8db2059a000c5c100060374023800b001a53842ca802d0001002e2e0800b0e5e1c8c358876500c200b40008fd704661d6ca7a835902f604aa000c5c1008a0004012803b00060142030c0dd00061654023c5bf0b82011400080250076000c06e8a81008e1404016805196ea2e540258050808f16fc005872f0b821c8c3c6800d0eca0bec17c8045000200ec358876f008e0ab414980ad077e08d2023ca8101ba02343b7804709de559c12880f480a301445ad404585ee002e2e0800b0a4204da005c00100061dbc01d8025001601145bc815d0e821cfc1ee850d005a2dd4a6481ad01ae2c7406d874d2e7d0116000803b008a017e0668003005e037403a40458002009401d80452992012c028802d16b5012e1c5804a80a3144406e808d0026390491889150aea45843389221009700b45924045800200ec012804b04c60112025c2e5047206b42f2404581ba2c6424c805f1646012c58b400b81ba000c2ca8a8101ba000c2ca8001004a00ec04686b10ede1e3c1c0874107ba1434022800b172a2ca40728b3d002e04ec2f281d700c1002e0058b1505ca612411c915b0bca0bf4595404581ba000c2ca86b10f1e0e040468b1d16ea021c598813b05fa1792005d1851c4248c404d8b2480030e0ca9d800301ba1dbc0008045001611542ca4045aa76000c06e84590b2900061c1953b0e8a03743b7856506aa0bbc00081fb09aa4e041cf92af008a14bc3b0857d0c52086a023c0dd053a000c06e80b5018e13a404f4003851a011c02880c301fe16dc0014047811200ec29680ff014a0e2c044803b0186073c02880470b76352c874891b0f6a450caf680e6814b022401d8051008e0294b628cc0814b1614044c051008e16dc5b44051851a02240288047018603fc0528b0f2a762d6c2c78a191671029607f804700a2099407e408980a2011c2dd8b4b00760224b628ca28113030c07f80470b7601445a580a91a790146028811501fd0146052808900a203fc061874f24be246c3da80470b7603740e780ab053a1742055c0892d8a00ea052c0ff0186011c2dd84d1014a448c07a40a58b7603fc061874f24be246c3da80a509a2073c2e985530109029600b81cf2285014602880ff0186011c2dd80ab095a0292055c0ff00a2030c02385bb01560292044c0470b76022459540ab94ee02a459540a58d72021407a84d70149014607f85bb00a257b401d80cf07163ab459f405186be03fc061874f24be24548b08919115616ec1c580512bda00ec06780ab05ca48842f295df0ce25e640bf914916b1014607f84ad0185011e2db94e1008e03fc1af8051069e02fa028c5bb01fe030c023849900a202f41c580dd0e9e1e6448b888501f64c2491981cf00ea)))) (q (q (ReplayFast.packedGroup 6 0xcea00cc65307c24bca00bd2270f665fa48ad4011a3ae034a007d54b2a3a0422005cf910b923e3a003c007001e007c05f80250b82002a007c0250002023400380ab001e0e2c008874f0f3224648e988ab003a3c2405f86350032031401180170bc9008e003810101550066268885f0e661a5406387c300c100460008093001b1d149b6835505de14b400685f300323bca000c0250002024c2b3936c8003001c000801b017e00440558123122e221448c88ab23a6233c00780250d66006c05f936d1e1215b42b78635019a143c00b85e504aa0acc011806103fa07fc0ed80af0511008e2a886950e76409c0f596791da1005e03590b304061a5444c80608023001c000801b005a02fa000c007002202ac2d6801f000100460118007018600d406d8773019a004401280bf024624644678f09268e18d400b4035800e00d400880be806b024c007838b000e081c06640238ace03ca00bc4f900c1001e00b8003011a001c01180111729008e00b80070006023401a8b5f0d2e2a3c2d28b78802f003c1c58017004603ac026402380461d1401a86c5001e0e2c5ad873705de012401e8a8f305a2dd43a784f3012501263e1932b11320a5c5c64035802e00d40248b4b024624543d9968d167d0126001808d0b4200d43c98017001e57742f281010b7e164201ec697017100d600b8003011a003c01a85ad12de25cc5ca8ac10bca1b740128f0926da0d5417786350ada15bc23282b31de6120428a89b7171500d65a58b4f005b12840794017800600440464007816e000e003801f0005001e0078697002e001c2f28389059a1af42fa881d11c60a940bf85c3127a2b0200bc00f005a1794003c007019214b400b402d8d2e2aac4b7859a802f171c064839f0409001e00b802d001e002434b80d1291a25bc4b980071216240c4868ac110ea22ac92987b5006a02045a740358bca12e436e80cb1c7a1fbc7168279073e4d2200bc02d0d2e03440038b3d002e3aa4051402d8dc252344819253006a170c0168087146a03d201ac5c30d2e003ca46890b1206474c4559253006a1794166836f02fe24f201ac8ab10ea170c3b88255074a1b6c2e084150126110445e8b430d7613447cd8183094a18d49728b7280072d6c9ac890324a600d48b39147001e2e5400193e2806b170c5a58a350b7a2dd2011c69701a1008605e8ec2803f0044012801d803a1d14010936d05de0d5401185f28023007c2ef8010803f007c276807d00d9007e00f85ab0126006c0078035166a030c595869b0e6a182c4819253228e5f5459885a30a762cf201ac01f0b56024c0078035018a110c03085ef0d3a00f42f2844315ea3f9c26386350c921624063403d8eda093436483890b6222fc02480aa806b003c34f803d006a179455585b1169d00d600e86d1051e2d1c3bd890b119e00d4b048fe6807b1a7c00e800f00121dfc0258903100617943688af5006a3f9c045824100ca0162007c03d011a003c2d88b28801f03dc04980f1162e003c06790b5122a1ecc0338103164a1dec3ae86511641040e0788b1701ee024c067874f0d8a1a5c5198b1880cf03c458b80f70126033c85a89150f66019c592815706aa0132033c03d011a033c00d806681ef00f42d5808c81e74db401240f181e2024c01e808d0b5a2ca40678b19301e168458e40f1807a169c0464067962a48e458c403d80ce00f42e18b2880cf2c5c01e8b29019e019c5928b19113617040494067962e00f459480cf043e16f459085c1163a1a6c39a94ad012500f607980f100ce00f2078cb1901e2024c07980cf0e6e4bbc9748b1d2fc216ec58b40f181e203ce58c80cf01e62c940a0968c81e71d3459180cf103e1794af0981e80cf033c58c873725d22c74078809313da143c2a98067164a14ac26783cd0bca1e943638b210342483a078c00f1632033c9748b1d09e60bbc06440eb931a24549f1927d22c9038e91387b30675035666682e518cd02163b1875f087644f203fc39d25f600ea01ac6d10d4e095457a829b006901a62238f690e0900f601e8c9500fe01a43a785b701cd01a6034803d192a0354445407f99120214034803d192a603c372807f01cd035601e8c950d8a1b1c35f8c830456014a03fc5bf190500f601e85bd191100f603485c101ce145c2e18c8322b648c4486803d1922087c3bd8c8c807b01a401e8c8900fe322c2e080e72dd2385458a407f8b5a320c034803d19121a5c5478084807b00f42d18c8a80df0b34020805781e6513201ec5b9190616d4073889b0109001e5bc8007007a11946ea403d800e171c05e4007800e0f140838dd4800f001c6ea803d0087159c1db403d82e2001e2e3803d017a001c004403d8b8e511c6d880bd02ba45e49464007801a001c899403789d62dd2003c5c71e1e04d429b814f000e072479d85bf00de1d8c3ad874512fa427401d842d006e140c284804305e63fdcb93803c80871a94233987d0ec63bccbc080430c0a050c014831a806f447c07580f7006e429c02b8ff680df3bcc0e48f0f0a6e051402080df01aa01bc07580f11f263d7cc38807f075644540de90450c3a575a06ac041087616fc7798f0f0a6e0c7428184670086042c98c4043839204d47fb803d2e4e25ac8cf81bd09e1001e02190870b8e3c3c09a80d5048a16fc0d781b129f2038c21891291f26001c89740e3837e) (q (ReplayFast.packedGroup 6 0xac023400f80161cdc3be8903228e242444293bd002d00360058737001a003c009877d1212240c4429147002a005e2dd85b7002e607c5f890b517a9005e00580010e6e37249db96c5253d0056029981f19d1004e2de800c801f003400580010b8e1cdc2de877d1206451cb528ce924de52142f38055194642d4660400d80161cdc00697370ef90036666800b00022dd413181cf260236b2000c00d001600042d881710b4a1642000c00d001e098c000400f808600360468309001a00ea005c01301c2003c03b800b017e005404484e904c6020a00ac5c10015004e005856726da00ec05f400f801614743b985d9017d002e00a800b0b860222005c0bf0016020c04d800f0129002e0058013031601da009c09b0a2e00542e18395011202fc3a7803b002605d200ac00b02e6026c04880150112005c7088076802f005c0c5800a802b00542de8076802b024404d85b101c202fc0e797d524a622b400a40178122002c0b9809b0106005c03b844b0e0a22a49189287123614ec0448019016a54f446e808e80330e8c490800a802f020c04d80bf012a16f400780888017005c03b800b0b7a022200bc00b0112005c04180bf0b8602441d1809b00765f5418188a3115217f494380752cfa01c4047401780164dd40444015a74a017a005d6330106026c00580e1017e003e054805e8017171c0b880be800b00142e087a10db21ad40898ee9252216c400a80412baa50d42088019289a015c00780ef002e0cf401282d3001600c400e80e5179a069c560807f193100962d88096803b4b3c26881cf0182035a00cc1131dd2005402093a32baa17042d88570802b00142e087a10db2044c7749279000a3ba42e08015002f026c0898bf10b7a36b400e928716d201fcb3e8cc0802b00142e081130b620b3407c8bed130a262434b85bd17d6005ca468871115e238c01e8902800b17043d086d902263ba42d8803f002a009c01b8045000a13441fc9125286a0c82002c037004a00fc0898ee9000a0b34020800f81d25132002cee902261e8436c85c1007e0114012936d006e005494885b1000a003c889805d0aa60ce43b18051079630e2007c6d90d0a19d43b880191f220a64020944d286a015c11b80ef00b60b4c8428035001e03b40ca81a6803301bc190855304061b6434286750ee25134a1a823701de016c1698035001e0ce40198fed01b2504480a4005804a005401f87a10db2044c77485b1000a50d402b800b013a0a7c00c4037806e00542a980270f421b64774804907f234f2024cee902261e8436c85c1007e01148878015004a00fc2e087a10db2044c77492910b620114024804100ae50d484085c922490116948952d0826104401580792baa4eb40024037804a009c01f85c10f421b640898ee92522444c01b804507f2449ca9684111f2201cc14c944d008101162de8d56806f00949b680270f421b6477484eb00762d2a012c0270b821e8436c8ee90aa2043c2de802526ea06dca45803b006e2d2a012c0250b8216c4102804a804b044c94883730049009e3d086d925223ba42e08027021e005408985b1009e01d4562828103f245cca288d9b29e60b849808f730082037c1d581d1008a445a027cee90b82009c08985b10eb210f4027917926cd013e21e9454806714e402781b7067240ac85d919720a5002e0058f74804f005401f87a10db2044c77492910b6200cc0208057286a027479d83891646009c9ba4033859a01d46cd80330aa6444a019c3ab2601006685e90bb0b92414a00ac5b1252200540568ee91be21a5c3d086d91abe060454785bd1b9d005601f85c10f421b6435a867502263ba494885b100660384053810f07f2005488780190c6a535446388cd23e6489c94588e50092010437486ef0cc21a5426984ab01fa0a7c3a18611061242e43af807b0b7a0ce484080dd202a54bc38240498db219d414a829921723e3480880b0803344ac436863701f900562e08ee90b62038408787a10db219d408992912a5a104c2089449005600643b1962501fa18dc00a4033807e17043d086d90d6a044c77492910b6200cc88a80490c6a01641fc91292a5a104c1408f9300561d8c14f9625217d01263a89135289244a41fc8d61021e1a5c0248623052a4db49058739187d01263a488c6806717043d086d91dd216c40c0850f009218d402c80610066154427585bd1ba100ce77485b110da1d6c6f5872300661dea030c5b11dd21e8436c85c10302012402c86350e6e143c08797730eb61c8c01940598c6a3584087863710da3572024c737007e1e8436c86b51dd216c43b880491ac202ec90540498e6e1d9ca6a8603118e1ecc3bd85e92ee60b8c6e88deb0afe39ca01fc5c10f421b6408992910b6200fc0878049014a300c5e8869700b2535446387b30f06060202cc6350c6e21b460040498b8200fc08781132522012403080590c6a18dc436806311362f82030c0fb11362f8a02cc4d10b120c54a6a40498226012402985c1007e043c3d086d925222f4c02c936d17350176925910e80b31d442f8809f0d2e1fd42878bca80934bec01d82de807f1e8436c81131dd24a446088bd50b7a2fec02e8c0b09d6180c3a1936e807b494c04040358ebe02143b18f3b0e86091432d843704f2127401f402d81c6028448a986e8047038c24a401f84c605c200ec8a9121e) (ReplayFast.packedGroup 5 0x4c2168024800b001c1ca8007000a00c401980ab0d72048c48c88ab005600a408290b30dd2391c2f2402b805a00cc06b802b01b6001c00280ab04b20314225819a805300cc01580db005a001c00280ab0246246445586b901ae00c43ba9289259a031433084b9005100ae0168007000a00cc05580d70b761694062802b011900ce0188007000a4bec026943302ae242c45580330b7616945a78f9b011900ce00392fb009a50cc481925302ae00cc12f871d005a001c0028b7916da1dd401b40338062001c2f2803925f60132018c007000a18d401a8033006200f42f282cd04b24bec020837b009a09cc0c5815710a200ba01ec033006a00b400380050eea5c8c9d0817325f60134a19815712062db45bc9253006f01a459e84b90e0a112c5a74035800e0bdc0168007000a02ac12c80d706f605cc0c58a8701b500ce17b800680634c14003402d84c6001a015c4ad019900a685985e480032b44000401b80360002013c569000100961658000803f538c000401d8476000200ccab70001005e47c8000802b12a40004013a9da0002008c81f0001003e7b28000801b1814000400b8d4e0002004c703000100161cb800480071b040594001801a000c2e38001003e2d6a001c0090002002c00185c31a7a003c659801116b5002600480011b46000c000800b0dca16fc69e4011889605e400895f080130034004800f80fe00045ad400d8006002c0008007196611b40bc870b002215da004c0090006002c36980970006002c01186e50f720e34937800d290900260008da28007000c00480010a5a0262001c003001300040ae40038002000c2de8da2800700046bc800b0ee65b546598987189e0bbc1aa8f0926da18d428a89b721ca365a000c00900161cdc00980150002003c6f2400180160004004835f0e6e11b400140158026005400b88dd17f5005e00a800b00024d64481916712124a3c442801300120d7c39b87872a7a1c4c06a85cd1b5a05bc9db4015801600049ac890322ce494c484928f110a0e8c2e180090e6e14448ad801517aa1e1ca9e967d0e26310455a86791a9500562e1800b0a221dc439b86db0bba110420a9324802716f400480130016000400a8dc9172a073c9804015801600241af852d0191004e0bb800a801f608c3be400d97e2179c6a54009801a16f4004400d8012002c39b800d199a170c3be8ca32f66240a006c00929960032004c00d02e6002c39b877d1206494c8a380092c6600040058737199a33a4288915b29ba00b46518cc1249a0052004c00b00021cdc2e3877d1206451c004800d02e6003c674801524de52141cf82190bce015436b96030052))) (q (ReplayFast.packedGroup 3 0x4a2406b40038f26098c2e240018006001c00496d500020234016800516c2008c071838d122a1794937801116cd002600382592d46001c12c80010eea0014004800b004e005400b84410bca1b1c90792cd122a2cc43d99386801700043698b428013000440690b5122a1ecc9ac815c8007001c00080050b4a006cb1d804d0e7216bc004800316625d945a14009805a00045b080e7245e2d02001c0072c76013439c94dd0003001cb1d800704c60014003801f16da096400582f72daa48441ca8b7902e624140068b91002600940008635003a003c3018b4e800300140048001098e000c5a740138c2200ba006c019001a) (q (ReplayFast.packedGroup 2 0x98c1ca82050075000e002803b05de0ed41aa936d1262001c001400580764e040838004800f4b6c28a4005800a1dcc0104005807614549b6400381fe1efa000c0072daa00040028003003e02aa001c00101b609643ba80050006009c00a84bf01860064063874d0d7e487c06640038002036c06280030b56) (ReplayFast.packedGroup 0 0x100761d1400185c702e2159c9a840038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40768 : (runProg 6 (evenMask 217) (s40768,get4 s40768 0) p40768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40768 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7197,(R u1 Z8 1)⟩,⟨Z914,Z4478,Z914,Z914⟩,⟨Z1793,Z5292,Z1793,Z1793⟩,⟨Z2576,Z5862,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3707,(R (R Z7473 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u86 Z1120 86),Z4626,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1957,Z5417,Z1957,Z1957⟩,⟨(R u117 Z2743 117),Z6326,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3868,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1288,(R Z4788 u78 78),Z1288,Z1288⟩,⟨Z2077,(R Z5665 u106 106),Z2077,Z2077⟩,⟨(R Z2909 u128 128),(R (R Z6730 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z625 u15 15),Z4212,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u86 Z1535 86),(R Z4887 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u111 Z2323 111),(R Z5762 u106 106),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6997 u30 30) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7297 u30 30),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4520,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z5331,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6006,Z2634,Z2634⟩⟩,⟨⟨Z237,Z3735,Z7534,Z237⟩,⟨Z1151,Z4654,Z1151,Z1151⟩,⟨Z1981,Z5537,Z1981,Z1981⟩,⟨(R u117 Z2780 117),(R Z6434 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z456,Z3943,(R (R Z7817 u64 64) u128 128),Z456⟩,⟨Z1328,(R Z4820 u78 78),Z1328,Z1328⟩,⟨(R u121 Z2125 121),Z5686,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z6773,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4248,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 Z1597 91),Z5200,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u111 Z2429 111),(R Z5784 u106 106),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7057,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3611,(R (R Z7387 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4558 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z5369,Z1871,Z1871⟩,⟨(R Z2691 u60 60),Z6106,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u79 Z316 79),Z3780,(R (R Z7632 u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1179,Z4693,Z1179,Z1179⟩,⟨(R u111 Z2021 111),Z5555,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2818 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4009 u78 78) u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z4850 u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u111 Z2216 111),(R Z5716 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6822,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4293,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u65 Z1692 65),(R Z5248 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z5807,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3355,Z7086,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,(R (R Z7433 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),Z4589,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),Z5390,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z6226,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3826,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),Z4732,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2055,Z5577,Z2055,Z2055⟩,⟨Z2859,(R Z6658 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z580 68),(R Z4029 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1464,(R Z4868 u78 78),Z1464,Z1464⟩,⟨(R Z2266 u60 60),Z5734,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z6883 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4392,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z5271 u106 106),Z1741,Z1741⟩,⟨(R u111 Z2489 111),Z5831,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3417,Z7138,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R Z7248 u30 30),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),Z4486,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1808,Z5297,Z1808,Z1808⟩,⟨Z2582,Z5871,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z187 1),Z3713,(R (R Z7488 u64 64) u128 128),(R u1 Z187 1)⟩,⟨(R u86 Z1125 86),Z4633,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1964,Z5524,Z1964,Z1964⟩,⟨(R u117 Z2748 117),Z6342,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,Z7770,(R u65 Z421 65)⟩,⟨Z1302,(R Z4792 u78 78),Z1302,Z1302⟩,⟨Z2081,(R Z5670 u106 106),Z2081,Z2081⟩,⟨(R u57 Z2916 57),(R Z6738 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4219,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1555 32),(R Z4892 u78 78),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2346,(R Z5767 u106 106),Z2346,Z2346⟩,⟨(R Z3205 u128 128),Z7009,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R (R Z7306 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z4524,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5336,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z6022,Z2646,Z2646⟩⟩,⟨⟨(R Z251 u22 22),Z3741,(R (R Z7545 u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1156,Z4665,Z1156,Z1156⟩,⟨(R Z2002 u47 47),(R Z5542 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2784 117),Z6450,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z464,(R Z3982 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),Z464⟩,⟨Z1337,(R Z4825 u78 78),Z1337,Z1337⟩,⟨Z2151,Z5692,Z2151,Z2151⟩,⟨(R u121 Z2941 121),Z6781,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4266,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1612 32),Z5223,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2433 111),Z5790,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3321,(R Z7064 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3616,Z7399,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4566 u106 106),Z1023,Z1023⟩,⟨(R u53 Z1881 53),(R Z5375 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u124 Z2697 124),(R Z6154 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z323,Z3787,(R (R (R Z7651 u30 30) u64 64) u128 128),Z323⟩,⟨(R u32 Z1187 32),Z4701,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2032,Z5560,Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4013 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z4854 u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u111 Z2226 111),Z5720,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2979 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4308,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5257,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z5813,Z2472,Z2472⟩,⟨Z3373,Z7093,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R (R Z7443 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u86 Z1104 86),Z4598,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1925,Z5395,Z1925,Z1925⟩,⟨(R u53 Z2728 53),(R Z6254 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3830,(R (R Z7711 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),(R Z4773 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2060,Z5583,Z2060,Z2060⟩,⟨(R Z2881 u64 64),(R (R Z6672 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4036 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u30 30),(R Z4872 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u124 Z2276 124),Z5743,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6900 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,Z4396,Z859,Z859⟩,⟨Z1761,(R Z5276 u106 106),Z1761,Z1761⟩,⟨Z2498,Z5838,Z2498,Z2498⟩,⟨Z3425,(R (R Z7144 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7259,(R u65 Z20 65)⟩,⟨(R u91 Z948 91),Z4494,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1816,Z5303,Z1816,Z1816⟩,⟨Z2607,Z5966,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z207 65),Z3721,(R (R Z7500 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1129,Z4644,Z1129,Z1129⟩,⟨Z1970,Z5528,Z1970,Z1970⟩,⟨(R u117 Z2752 117),Z6354,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R (R Z7786 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1311 u30 30),(R Z4797 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 Z2089 57),Z5674,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R Z6744 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z654,Z4226,Z654,Z654⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z4897 u78 78),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2388,(R Z5772 u106 106),Z2388,Z2388⟩,⟨Z3209,(R (R Z7030 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3582,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z4546,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z5354,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2661 u123 123),Z6042,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z276 u78 78),Z3760,(R (R (R Z7596 u30 30) u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1162,Z4670,Z1162,Z1162⟩,⟨Z2007,(R Z5546 u106 106),Z2007,Z2007⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6480 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z3986 u78 78),(R (R Z7842 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1369 91),(R Z4841 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2160,Z5704,Z2160,Z2160⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6789 u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4282,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5227,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z5795,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3327,(R Z7072 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,(R (R Z7410 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R Z4573 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1893,(R Z5380 u106 106),Z1893,Z1893⟩,⟨(R u124 Z2703 124),(R (R Z6168 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3795,Z7660,(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),Z4706,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2038,Z5565,Z2038,Z2038⟩,⟨(R u117 Z2836 117),Z6602,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4020 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z4859 u78 78) u106 106),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2242,Z5725,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4374,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1720,Z5261,Z1720,Z1720⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5819,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R (R Z7117 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3682,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u86 Z1110 86),Z4614,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1946 u46 46),Z5399,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2735 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R Z7733 u30 30),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z4777 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2066,Z5655,Z2066,Z2066⟩,⟨(R Z2885 u64 64),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z595,(R Z4046 u78 78),Z595,Z595⟩,⟨Z1481,(R Z4877 u78 78),Z1481,Z1481⟩,⟨(R Z2290 u106 106),Z5749,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6938,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4406,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1765,Z5281,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5843,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3443,(R (R Z7162 u64 64) u128 128),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R (R Z7286 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u91 Z961 91),Z4510,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1825 4),Z5309,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z5982,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z218 65),Z3727,Z7520,(R u65 Z218 65)⟩,⟨Z1137,Z4648,Z1137,Z1137⟩,⟨Z1974,Z5533,Z1974,Z1974⟩,⟨(R u53 Z2756 53),Z6394,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,Z3884,(R Z7804 u46 46),Z440⟩,⟨Z1316,(R (R Z4816 u78 78) u106 106),Z1316,Z1316⟩,⟨(R u57 Z2100 57),Z5679,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),Z6767,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4234,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u79 Z1593 79),Z5194,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2398 u78 78),(R Z5778 u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7042,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,(R Z7357 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4553 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R Z5363 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2669,(R Z6086 u46 46),Z2669,Z2669⟩⟩,⟨⟨(R Z303 u15 15),Z3764,(R (R Z7617 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1174,Z4678,Z1174,Z1174⟩,⟨(R u111 Z2011 111),Z5551,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2808 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4002 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1375 91),(R Z4845 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,(R Z5710 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z6800,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4287,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,Z5231,Z1659,Z1659⟩,⟨(R u111 Z2441 111),Z5800,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3341,Z7077,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3642,Z7426,(R u4 Z157 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4584 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1907 117),Z5385,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2710 124),Z6182,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R (R Z7677 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u86 Z1212 86),Z4718,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2046,Z5570,Z2046,Z2046⟩,⟨(R u117 Z2846 117),Z6646,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4024 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R (R Z4863 u78 78) u106 106),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2249,Z5730,Z2249,Z2249⟩,⟨(R u124 Z3098 124),(R (R Z6868 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4384 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1734,Z5267,Z1734,Z1734⟩,⟨(R u111 Z2482 111),Z5826,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3388,(R (R Z7133 u30 30) u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3689,Z7461,(R u68 Z173 68)⟩,⟨(R u86 Z1116 86),Z4619,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1950 u46 46),Z5408,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2739 117),(R Z6310 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z384,Z3841,(R (R (R Z7740 u30 30) u64 64) u128 128),Z384⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4782 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2071,Z5661,Z2071,Z2071⟩,⟨Z2904,Z6716,Z2904,Z2904⟩⟩,⟨⟨Z609,Z4192,Z609,Z609⟩,⟨Z1498,(R Z4882 u78 78),Z1498,Z1498⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5757 u106 106),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z899,Z4418,Z899,Z899⟩,⟨Z1782,Z5287,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5849,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3452,(R (R Z7172 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3469,(R (R Z7201 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z917,Z4480,Z917,Z917⟩,⟨Z1799,Z5293,Z1799,Z1799⟩,⟨Z2579,Z5864,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z181 1),Z3708,(R (R Z7478 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R u86 Z1121 86),Z4629,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1959,Z5521,Z1959,Z1959⟩,⟨(R u117 Z2744 117),Z6330,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1290,(R (R Z4789 u78 78) u106 106),Z1290,Z1290⟩,⟨Z2078,(R Z5666 u106 106),Z2078,Z2078⟩,⟨(R Z2910 u128 128),Z6733,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4214 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u86 Z1544 86),(R Z4888 u78 78),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u111 Z2325 111),(R Z5763 u106 106),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z7000 u30 30) u64 64) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,Z7298,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z4521,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z5332,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6010,Z2635,Z2635⟩⟩,⟨⟨Z243,Z3737,(R (R Z7538 u64 64) u128 128),Z243⟩,⟨Z1153,Z4656,Z1153,Z1153⟩,⟨Z1984,Z5538,Z1984,Z1984⟩,⟨(R u117 Z2781 117),Z6442,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z459,Z3954,Z7821,Z459⟩,⟨Z1330,(R Z4821 u78 78),Z1330,Z1330⟩,⟨(R u121 Z2126 121),Z5687,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),(R Z6775 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4250,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5201,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u111 Z2430 111),(R Z5785 u106 106),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3317,(R Z7058 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4559 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z5372,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2692 u60 60),Z6110,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z317,Z3782,Z7637,Z317⟩,⟨Z1180,Z4694,Z1180,Z1180⟩,⟨Z2022,Z5557,Z2022,Z2022⟩,⟨(R u53 Z2819 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4010 u78 78) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z4851 u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u111 Z2220 111),Z5717,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6823,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4294,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u65 Z1694 65),Z5249,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z5809,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3357,Z7087,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3665,(R Z7434 u30 30),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z4590,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z5391,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,Z7697,(R u4 Z353 4)⟩,⟨Z1235,(R Z4768 u78 78),Z1235,Z1235⟩,⟨Z2056,Z5579,Z2056,Z2056⟩,⟨Z2871,(R (R Z6669 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z581 68),(R Z4030 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1469 u30 30),(R Z4869 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2267 u60 60),Z5736,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6887,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4393,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5272 u106 106),Z1744,Z1744⟩,⟨Z2491,Z5833,Z2491,Z2491⟩,⟨Z3420,Z7139,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R Z7249 u30 30),(R u1 Z16 1)⟩,⟨Z940,Z4488,Z940,Z940⟩,⟨Z1813,Z5299,Z1813,Z1813⟩,⟨Z2584,Z5954,Z2584,Z2584⟩⟩,⟨⟨(R u1 Z188 1),Z3716,Z7492,(R u1 Z188 1)⟩,⟨(R u86 Z1126 86),Z4634,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1965,Z5525,Z1965,Z1965⟩,⟨(R u117 Z2749 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,Z7771,(R u65 Z422 65)⟩,⟨Z1304,(R Z4793 u78 78),Z1304,Z1304⟩,⟨Z2082,(R Z5671 u106 106),Z2082,Z2082⟩,⟨(R u57 Z2917 57),Z6739,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4220,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1557 32),(R Z4893 u78 78),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2376,(R Z5768 u106 106),Z2376,Z2376⟩,⟨(R Z3206 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R (R Z7331 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z4528,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5338,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,(R (R Z6026 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R Z254 u22 22),Z3756,Z7559,(R Z254 u22 22)⟩,⟨Z1158,Z4666,Z1158,Z1158⟩,⟨(R Z2003 u47 47),(R Z5543 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2785 117),Z6469,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3983 u78 78),(R (R Z7832 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1338,(R Z4838 u78 78),Z1338,Z1338⟩,⟨(R Z2157 u46 46),Z5693,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6783 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4270,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u32 Z1614 32),Z5224,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z5791,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3322,(R (R Z7067 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,Z7400,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4568 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1885 53),(R Z5376 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2698,(R Z6156 u46 46),Z2698,Z2698⟩⟩,⟨⟨(R u79 Z327 79),Z3789,Z7652,(R u79 Z327 79)⟩,⟨Z1189,Z4702,Z1189,Z1189⟩,⟨Z2033,Z5561,Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z6594,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4015 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R Z4855 u78 78),Z1394,Z1394⟩,⟨(R u111 Z2228 111),Z5721,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2981 121),(R Z6842 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u32 Z770 32),Z4309,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1706,(R Z5258 u106 106),Z1706,Z1706⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5816,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R (R Z7094 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,(R Z7448 u30 30),(R u68 Z166 68)⟩,⟨(R u86 Z1105 86),Z4601,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1931,Z5396,Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R Z6278 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3831,(R (R Z7722 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),(R (R Z4774 u78 78) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2062,Z5586,Z2062,Z2062⟩,⟨Z2882,(R Z6674 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z589 68),(R Z4042 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,(R Z4874 u78 78),Z1473,Z1473⟩,⟨(R u124 Z2278 124),Z5745,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z864,Z4398,Z864,Z864⟩,⟨(R Z1762 u106 106),Z5277,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2506 u128 128),Z5839,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3427,(R (R Z7151 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R (R Z7264 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z952 91),Z4498,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,Z5305,Z1817,Z1817⟩,⟨Z2608,Z5970,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z208 65),Z3722,Z7504,(R u65 Z208 65)⟩,⟨Z1131,Z4645,Z1131,Z1131⟩,⟨Z1971,Z5530,Z1971,Z1971⟩,⟨Z2753,Z6370,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R (R Z7790 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1313 u30 30),(R Z4798 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u57 Z2091 57),Z5675,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z657,Z4228,Z657,Z657⟩,⟨(R u91 Z1590 91),(R Z4899 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2395 u106 106),(R Z5773 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3211,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3586,(R Z7343 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨Z992,Z4548,Z992,Z992⟩,⟨(R u68 Z1857 68),Z5355,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2665 u123 123),Z6054,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z281,Z3761,Z7597,Z281⟩,⟨Z1163,Z4671,Z1163,Z1163⟩,⟨(R u111 Z2008 111),(R Z5547 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6490 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z3988 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1370 91),(R Z4842 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2161 u46 46),Z5707,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2946,(R (R Z6792 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z742 79),Z4284,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5228,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u111 Z2438 111),Z5796,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3331,Z7073,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,(R (R Z7422 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R Z4574 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),(R Z5381 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2706 124),Z6170,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3799,Z7661,(R u4 Z339 4)⟩,⟨(R Z1205 u22 22),Z4708,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2040,Z5566,Z2040,Z2040⟩,⟨(R u117 Z2843 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4021 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1422 91),(R (R Z4860 u78 78) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2243,Z5726,Z2243,Z2243⟩,⟨(R u124 Z3092 124),Z6848,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4378,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1723,Z5263,Z1723,Z1723⟩,⟨(R (R Z2479 u47 47) u64 64),Z5821,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3384,(R (R Z7127 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3683,Z7453,(R u68 Z170 68)⟩,⟨(R u86 Z1113 86),Z4616,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1947,Z5401,Z1947,Z1947⟩,⟨(R u53 Z2736 53),Z6294,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R Z7735 u30 30),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R Z4778 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2067,Z5656,Z2067,Z2067⟩,⟨Z2891,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z599,(R Z4047 u78 78),Z599,Z599⟩,⟨Z1495,(R Z4878 u78 78),Z1495,Z1495⟩,⟨Z2295,Z5752,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6940,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4408,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1771,Z5283,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5845,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3445,(R Z7163 u46 46),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z966,(R Z4514 u106 106),Z966,Z966⟩,⟨(R u4 Z1827 4),Z5312,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2621,(R Z5990 u30 30),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z219 65),Z3729,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1141,Z4650,Z1141,Z1141⟩,⟨Z1975,Z5534,Z1975,Z1975⟩,⟨(R u53 Z2758 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z446,Z3885,Z7806,Z446⟩,⟨Z1317,(R Z4817 u78 78),Z1317,Z1317⟩,⟨(R u57 Z2102 57),Z5682,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),Z6768,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4236,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1594,Z5197,Z1594,Z1594⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5779 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7048,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,(R (R Z7358 u30 30) u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4554 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z5364,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,(R (R Z6098 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z304,Z3775,(R (R Z7622 u64 64) u128 128),Z304⟩,⟨Z1176,Z4686,Z1176,Z1176⟩,⟨(R u111 Z2012 111),Z5552,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2809 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4004 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1378 91),(R Z4847 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2210 u47 47),(R Z5712 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2954 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4288,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u1 Z1663 1),Z5233,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z5801,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3351,(R Z7078 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3645,Z7427,(R u4 Z158 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4585 u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1909 117),Z5386,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2715,Z6190,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z346 4),Z3808,(R (R Z7681 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1218,Z4719,Z1218,Z1218⟩,⟨Z2047,Z5571,Z2047,Z2047⟩,⟨(R u117 Z2847 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4026 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),(R (R Z4864 u78 78) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2253,Z5731,Z2253,Z2253⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z6873 u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4386,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1735,(R Z5268 u106 106),Z1735,Z1735⟩,⟨(R u111 Z2484 111),Z5827,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3390,(R Z7135 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3691,Z7462,(R u68 Z174 68)⟩,⟨(R u86 Z1117 86),Z4620,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1952,Z5411,Z1952,Z1952⟩,⟨(R u117 Z2740 117),Z6314,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3854,(R (R (R Z7747 u30 30) u64 64) u128 128),Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4783 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2072,Z5662,Z2072,Z2072⟩,⟨(R Z2906 u128 128),Z6719,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z619,Z4198,Z619,Z619⟩,⟨Z1499,(R Z4883 u78 78),Z1499,Z1499⟩,⟨(R Z2320 u46 46),(R Z5759 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6976,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),Z4420,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1787,Z5288,Z1787,Z1787⟩,⟨Z2560,Z5852,Z2560,Z2560⟩,⟨Z3454,(R (R Z7187 u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3470,(R (R Z7237 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z924,Z4482,Z924,Z924⟩,⟨Z1803,Z5294,Z1803,Z1803⟩,⟨Z2580,Z5865,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z182 1),Z3710,(R (R Z7482 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u86 Z1123 86),Z4630,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1961,(R Z5522 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2745 117),(R Z6334 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1291,(R Z4790 u78 78),Z1291,Z1291⟩,⟨Z2079,(R Z5667 u106 106),Z2079,Z2079⟩,⟨(R Z2911 u128 128),Z6734,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4217,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4889 u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2328,(R Z5764 u106 106),Z2328,Z2328⟩,⟨Z3203,Z7003,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7301,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z4522,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z5333,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z6014 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R Z249 u22 22),Z3738,Z7539,(R Z249 u22 22)⟩,⟨Z1154,Z4658,Z1154,Z1154⟩,⟨(R Z1998 u47 47),Z5540,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2782 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z461,Z3967,(R (R Z7822 u64 64) u128 128),Z461⟩,⟨Z1331,(R Z4822 u78 78),Z1331,Z1331⟩,⟨(R u121 Z2128 121),Z5688,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4252,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u79 Z1599 79),Z5204,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z5788 u106 106),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3318,Z7059,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3614,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4560 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1877 53),(R Z5373 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2693,(R Z6130 u30 30),Z2693,Z2693⟩⟩,⟨⟨(R u79 Z321 79),Z3784,(R (R Z7642 u64 64) u128 128),(R u79 Z321 79)⟩,⟨Z1181,Z4695,Z1181,Z1181⟩,⟨Z2026,Z5558,Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R Z6562 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4011 u78 78) u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z4852 u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u111 Z2222 111),Z5718,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6828 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4298,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u65 Z1698 65),Z5250,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2448 111),Z5810,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3359,Z7088,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,Z7436,(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),Z4591,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1919,Z5392,Z1919,Z1919⟩,⟨(R u53 Z2726 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3828,Z7699,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z4770 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5580,Z2058,Z2058⟩,⟨Z2878,(R (R Z6670 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z583 68),(R Z4032 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1470 u30 30),(R Z4870 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2268 u60 60),Z5737,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3105,Z6892,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z845 65),Z4394,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5273 u106 106),Z1750,Z1750⟩,⟨Z2493,Z5834,Z2493,Z2493⟩,⟨Z3422,(R Z7141 u46 46),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R (R Z7253 u30 30) u46 46),(R u1 Z17 1)⟩,⟨(R Z941 u27 27),Z4490,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1814,Z5301,Z1814,Z1814⟩,⟨Z2585,Z5958,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3718,Z7493,(R u65 Z202 65)⟩,⟨(R u86 Z1127 86),Z4635,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨(R u117 Z2750 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R (R Z7775 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1309 u30 30),(R Z4794 u78 78),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2083,Z5672,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6740,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4222,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1562 32),(R Z4894 u78 78),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2377,(R Z5769 u106 106),Z2377,Z2377⟩,⟨(R Z3207 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R Z7333 u30 30),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),Z4533,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z5339,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2658,(R (R Z6028 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u86 Z264 86),Z3758,(R (R Z7566 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1160,Z4668,Z1160,Z1160⟩,⟨Z2004,(R Z5544 u106 106),Z2004,Z2004⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6470,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3984 u78 78),(R Z7833 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1339,(R (R Z4839 u78 78) u106 106),Z1339,Z1339⟩,⟨(R Z2158 u46 46),Z5697,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2943 121),Z6784,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4274 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1623 32),(R Z5225 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2435 111),Z5792,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3323,Z7070,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3618,Z7402,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4569 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),(R Z5377 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2699,Z6162,Z2699,Z2699⟩⟩,⟨⟨Z330,Z3791,Z7654,Z330⟩,⟨(R u32 Z1191 32),Z4704,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2035,Z5562,Z2035,Z2035⟩,⟨(R u117 Z2834 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4016 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),(R Z4857 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2233 111),Z5723,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3010 57),(R Z6843 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 Z772 32),Z4310,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1712,Z5259,Z1712,Z1712⟩,⟨(R (R Z2476 u46 46) u47 47),Z5817,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3376,Z7109,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3679,(R (R Z7449 u30 30) u46 46),(R u68 Z167 68)⟩,⟨(R u86 Z1107 86),Z4602,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1937,Z5397,Z1937,Z1937⟩,⟨(R u53 Z2731 53),(R Z6280 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3832,(R Z7723 u46 46),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),(R Z4775 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2064,(R Z5653 u106 106),Z2064,Z2064⟩,⟨(R Z2883 u64 64),(R (R Z6686 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4044 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R Z4875 u78 78),Z1476,Z1476⟩,⟨(R u124 Z2285 124),Z5746,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6931 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z873,Z4402,Z873,Z873⟩,⟨(R Z1763 u106 106),Z5278,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3428,(R (R Z7157 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R (R Z7277 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),Z4506,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨Z2609,Z5974,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R (R Z7511 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1134,Z4646,Z1134,Z1134⟩,⟨Z1972,Z5531,Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z6374,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1314 u30 30),(R Z4814 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u57 Z2093 57),Z5676,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2926 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z663,Z4230,Z663,Z663⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z4900 u78 78),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5774 u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,(R (R Z7352 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4550,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z5356,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,Z6077,Z2666,Z2666⟩⟩,⟨⟨Z291,Z3762,(R (R Z7604 u64 64) u128 128),Z291⟩,⟨Z1164,Z4673,Z1164,Z1164⟩,⟨Z2009,(R Z5549 u106 106),Z2009,Z2009⟩,⟨Z2806,(R (R Z6492 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z493,(R Z3994 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),Z493⟩,⟨(R u91 Z1372 91),(R Z4843 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2162 u46 46),(R Z5708 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),Z6797,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4285,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5229,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u111 Z2439 111),Z5797,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3337,Z7074,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3637,Z7423,(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4575 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1903 117),Z5382,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2707 124),Z6174,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R (R Z7666 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u86 Z1209 86),Z4714,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2042,Z5567,Z2042,Z2042⟩,⟨(R u117 Z2844 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4022 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R (R Z4861 u78 78) u106 106),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2244,Z5727,Z2244,Z2244⟩,⟨(R u124 Z3093 124),(R (R Z6855 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z780 u15 15),Z4380,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1726,Z5264,Z1726,Z1726⟩,⟨(R (R Z2480 u46 46) u64 64),Z5822,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3385,(R Z7128 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3684,Z7455,(R u68 Z171 68)⟩,⟨(R u86 Z1114 86),Z4617,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1948 u46 46),Z5402,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2737 117),Z6298,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3839,(R (R Z7737 u30 30) u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z4779 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2068,Z5657,Z2068,Z2068⟩,⟨Z2892,(R (R Z6710 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z605,(R Z4048 u78 78),Z605,Z605⟩,⟨Z1496,(R Z4879 u78 78),Z1496,Z1496⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5753 u106 106),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u86 Z895 86),Z4414,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1773,Z5284,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5846,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3446,(R (R Z7166 u64 64) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R (R Z7292 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z970,Z4517,Z970,Z970⟩,⟨(R u4 Z1828 4),Z5329,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2622,Z5994,Z2622,Z2622⟩⟩,⟨⟨Z225,Z3732,Z7531,Z225⟩,⟨Z1143,Z4652,Z1143,Z1143⟩,⟨Z1976,Z5535,Z1976,Z1976⟩,⟨(R u53 Z2759 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z450,Z3886,(R (R Z7807 u64 64) u128 128),Z450⟩,⟨Z1325,(R Z4818 u78 78),Z1325,Z1325⟩,⟨(R u121 Z2121 121),Z5683,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),(R Z6769 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4238,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u79 Z1595 79),(R Z5198 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5781 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3237 u47 47),(R (R Z7052 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4555 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5365,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2672,(R (R Z6100 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R Z307 u15 15),Z3776,(R (R Z7626 u64 64) u128 128),(R Z307 u15 15)⟩,⟨Z1177,Z4690,Z1177,Z1177⟩,⟨Z2013,Z5553,Z2013,Z2013⟩,⟨(R u53 Z2810 53),(R Z6546 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4005 u78 78),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1381 91),(R Z4848 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2212 u47 47),(R Z5713 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),(R Z6819 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4290,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u1 Z1677 1),Z5234,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z5802,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3352,(R (R Z7081 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3647,Z7428,(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),(R Z4586 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),Z5388,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2721 53),Z6206,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3809,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u86 Z1221 86),Z4729,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2050,Z5575,Z2050,Z2050⟩,⟨(R u117 Z2848 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4027 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1436 124),(R (R Z4866 u78 78) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2255,Z5732,Z2255,Z2255⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z6877 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨Z811,Z4388,Z811,Z811⟩,⟨Z1736,(R Z5269 u106 106),Z1736,Z1736⟩,⟨(R u111 Z2485 111),Z5828,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3412,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z175,Z3694,(R (R Z7467 u64 64) u128 128),Z175⟩,⟨(R u86 Z1118 86),Z4622,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1954,Z5413,Z1954,Z1954⟩,⟨(R u117 Z2741 117),Z6319,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z4785 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2073,(R Z5663 u106 106),Z2073,Z2073⟩,⟨(R Z2907 u128 128),Z6723,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z620 u15 15),Z4206,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u86 Z1531 86),(R Z4884 u78 78),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2321 u47 47),(R Z5760 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6981 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),Z4470,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1788,Z5290,Z1788,Z1788⟩,⟨Z2572,Z5856,Z2572,Z2572⟩,⟨Z3455,Z7191,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R (R Z7247 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z930,Z4484,Z930,Z930⟩,⟨Z1805,Z5296,Z1805,Z1805⟩,⟨Z2581,Z5868,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z186 1),Z3712,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u86 Z1124 86),Z4632,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1963,Z5523,Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z6336 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1296,(R Z4791 u78 78),Z1296,Z1296⟩,⟨Z2080,(R Z5668 u106 106),Z2080,Z2080⟩,⟨(R u57 Z2914 57),Z6737,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4218,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1553,(R Z4890 u78 78),Z1553,Z1553⟩,⟨(R u111 Z2334 111),(R Z5766 u106 106),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3204,(R (R Z7008 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7303 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z4523,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z5335,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,(R Z6016 u46 46),Z2645,Z2645⟩⟩,⟨⟨Z250,Z3739,Z7544,Z250⟩,⟨Z1155,Z4660,Z1155,Z1155⟩,⟨(R Z2001 u47 47),Z5541,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6448 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z462,(R Z3981 u78 78),(R (R Z7826 u64 64) u128 128),Z462⟩,⟨Z1336,(R Z4824 u78 78),Z1336,Z1336⟩,⟨(R Z2131 u106 106),Z5691,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),Z6779,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4258,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1611 32),Z5207,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2432 111),Z5789,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3615,(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4564 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),(R Z5374 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2694 124),Z6134,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u79 Z322 79),Z3786,(R (R Z7648 u30 30) u46 46),(R u79 Z322 79)⟩,⟨Z1182,Z4696,Z1182,Z1182⟩,⟨Z2030,Z5559,Z2030,Z2030⟩,⟨(R u53 Z2821 53),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,(R (R Z4012 u78 78) u106 106),Z546,Z546⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z4853 u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2224,Z5719,Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R Z6829 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4306,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1700 65),Z5251,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z5812,Z2454,Z2454⟩,⟨Z3372,(R Z7091 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3672,Z7438,(R u68 Z164 68)⟩,⟨(R u86 Z1103 86),Z4596,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1924,Z5393,Z1924,Z1924⟩,⟨(R u53 Z2727 53),Z6234,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3829,(R (R Z7704 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),(R Z4772 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2059,Z5582,Z2059,Z2059⟩,⟨(R Z2880 u64 64),(R (R Z6671 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4034 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u30 30),(R Z4871 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u124 Z2274 124),Z5742,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6893,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4395,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u106 106),(R Z5275 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2495,Z5837,Z2495,Z2495⟩,⟨Z3424,Z7143,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R (R Z7256 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z942 u27 27),Z4493,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨Z2602,Z5962,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z206 65),Z3719,Z7495,(R u65 Z206 65)⟩,⟨(R u86 Z1128 86),Z4642,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1968,Z5527,Z1968,Z1968⟩,⟨(R u117 Z2751 117),Z6350,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R (R Z7781 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1310 u30 30),(R Z4795 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 Z2086 57),Z5673,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),Z6742,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z653,Z4224,Z653,Z653⟩,⟨Z1568,(R Z4896 u78 78),Z1568,Z1568⟩,⟨Z2382,(R Z5770 u106 106),Z2382,Z2382⟩,⟨(R Z3208 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z7339 u46 46),Z35⟩,⟨(R u4 Z989 4),Z4538,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z5353 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2660 u123 123),Z6034,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u86 Z270 86),Z3759,(R (R Z7577 u64 64) u128 128),(R u86 Z270 86)⟩,⟨Z1161,Z4669,Z1161,Z1161⟩,⟨(R u111 Z2005 111),(R Z5545 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2787 117),(R Z6478 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3985 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u91 Z1368 91),(R Z4840 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2159 u46 46),Z5703,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2944 121),Z6787,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4275 u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5226,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5794,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3325,Z7071,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,Z7403,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4570 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1891 53),(R Z5378 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2700 124),(R (R Z6166 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z334,Z3794,(R (R Z7659 u64 64) u128 128),Z334⟩,⟨(R u32 Z1200 32),Z4705,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2036,Z5564,Z2036,Z2036⟩,⟨(R u117 Z2835 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4018 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),(R Z4858 u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2239 u123 123),Z5724,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3011 57),(R (R Z6844 u30 30) u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 Z774 32),Z4312,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1717,Z5260,Z1717,Z1717⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5818,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3380,(R Z7114 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3680,(R Z7451 u30 30),(R u68 Z168 68)⟩,⟨(R u86 Z1108 86),Z4606,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1945 u46 46),Z5398,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2732 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4776 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2065,Z5654,Z2065,Z2065⟩,⟨(R Z2884 u64 64),(R (R Z6688 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4045 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R Z4876 u78 78),Z1479,Z1479⟩,⟨(R u124 Z2287 124),Z5748,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6934,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z879,Z4404,Z879,Z879⟩,⟨(R Z1764 u106 106),Z5280,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5842,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7159 u46 46),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R (R Z7282 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),Z4508,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1822 4),Z5308,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,Z5978,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z214 65),Z3726,Z7514,(R u65 Z214 65)⟩,⟨Z1135,Z4647,Z1135,Z1135⟩,⟨Z1973,(R Z5532 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2755 53),(R Z6386 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,Z3883,(R (R Z7796 u64 64) u128 128),Z436⟩,⟨Z1315,(R Z4815 u78 78),Z1315,Z1315⟩,⟨(R u57 Z2095 57),Z5678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6765,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4233,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1592 91),(R Z4903 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5775 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3233 u64 64),Z7038,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,(R Z7354 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4552,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z5362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,Z6078,Z2667,Z2667⟩⟩,⟨⟨(R Z302 u15 15),Z3763,(R (R Z7611 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1165,Z4674,Z1165,Z1165⟩,⟨Z2010,(R Z5550 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R Z6520 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z3996 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1373 91),(R Z4844 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2189,(R Z5709 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z6798,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4286,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5230,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z5798,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3339,Z7076,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R Z7424 u30 30),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4582 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1905 117),Z5383,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2709 124),Z6178,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R (R Z7672 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u86 Z1211 86),Z4717,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2044,Z5568,Z2044,Z2044⟩,⟨(R u117 Z2845 117),(R Z6638 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4023 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R (R Z4862 u78 78) u106 106),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2247,Z5728,Z2247,Z2247⟩,⟨(R u124 Z3094 124),(R (R Z6862 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4382 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1729,Z5266,Z1729,Z1729⟩,⟨(R u111 Z2481 111),Z5823,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3386,(R Z7129 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3686,(R (R Z7460 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u86 Z1115 86),Z4618,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1949 u46 46),Z5407,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),Z6302,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3840,(R Z7739 u30 30),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4780 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2070,Z5659,Z2070,Z2070⟩,⟨Z2895,(R (R Z6712 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z607,Z4190,Z607,Z607⟩,⟨Z1497,(R Z4881 u78 78),Z1497,Z1497⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5754 u106 106),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3158,(R (R Z6958 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u86 Z897 86),Z4416,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1776,Z5285,Z1776,Z1776⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5848,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3451,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7295,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4519,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5330 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z6002,Z2623,Z2623⟩⟩,⟨⟨Z228,Z3733,Z7533,Z228⟩,⟨Z1146,Z4653,Z1146,Z1146⟩,⟨Z1977,Z5536,Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z6418,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z452,Z3911,(R (R (R Z7814 u46 46) u64 64) u128 128),Z452⟩,⟨Z1326,(R Z4819 u78 78),Z1326,Z1326⟩,⟨(R u121 Z2123 121),Z5685,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z6770,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4246,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5199,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u111 Z2428 111),(R Z5782 u106 106),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u111 Z3257 111),Z7053,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,(R (R Z7382 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4557 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,Z5366,Z1865,Z1865⟩,⟨Z2673,Z6102,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z315 79),Z3778,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u79 Z315 79)⟩,⟨Z1178,Z4692,Z1178,Z1178⟩,⟨(R u111 Z2014 111),Z5554,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2817 53),(R Z6550 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4008 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1384 91),(R (R Z4849 u78 78) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2215 u47 47),(R Z5715 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2956 57),Z6821,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4291,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1689 65),Z5247,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z5806,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,(R Z7430 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R Z4588 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),Z5389,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),(R Z6218 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,(R (R Z7687 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u86 Z1224 86),Z4730,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2052,Z5576,Z2052,Z2052⟩,⟨Z2857,Z6654,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z577 68),(R Z4028 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R (R Z4867 u78 78) u106 106),Z1447,Z1447⟩,⟨Z2264,Z5733,Z2264,Z2264⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4390,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5270 u106 106),Z1739,Z1739⟩,⟨(R u111 Z2487 111),Z5830,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3413,Z7137,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3696,Z7468,(R u1 Z176 1)⟩,⟨(R u86 Z1119 86),Z4624,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1955,Z5414,Z1955,Z1955⟩,⟨(R u117 Z2742 117),Z6322,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R (R Z7755 u30 30) u46 46),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z4787 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,(R Z5664 u106 106),Z2076,Z2076⟩,⟨Z2908,Z6725,Z2908,Z2908⟩⟩,⟨⟨(R Z621 u15 15),Z4210,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1533,(R Z4885 u78 78),Z1533,Z1533⟩,⟨(R u111 Z2322 111),(R Z5761 u106 106),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6991 u64 64) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u86 Z908 86),(R Z4474 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1789,Z5291,Z1789,Z1789⟩,⟨Z2573,Z5859,Z2573,Z2573⟩,⟨Z3456,Z7195,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40768 ok40768)
