import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31557 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3473761) (lf 7305739403486046912544) (lf 548899)) (node (lf 2751782949) (lf 8486340038001930223660) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 1144016568389894202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 5903633721598635327502) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 8926167086) (lf 936845484885508144) (lf 13624369291)) (node (lf 11879686313) (lf 102259816349742) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038389123694614) (lf 131948912214094) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 8117459183229922230286) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 1080966174076698682) (lf 7969930296323065118788) (lf 5838675991)) (node (lf 16711622837) (lf 112162266267724) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 1080987063388242016) (lf 6241869909) (lf 6241869909)) (node (lf 8523800639) (lf 8117504222524730900500) (lf 8523800639) (lf 8523800639))) (node (node (lf 10478164982626674442252) (lf 1080983766396960858) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 98531217821732469624815622) (lf 9150503894947532996662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 720652910220017676) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506479) (lf 8560262110191096102934) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 8117450185926272122912) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 963864884029325356) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412361) (lf 1080966172667314234) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 7010456380421731205134) (lf 15906480301) (lf 15906480301))) (node (node (lf 5301985295) (lf 100067638829110) (lf 972878680487854136) (lf 5301985295)) (node (lf 12550824099) (lf 1144026463994478638) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1008923970718318676) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 7969669061156398088212) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 1117004866700378188) (lf 8117540284307098763344) (lf 2214797333)) (node (lf 104466155454618) (lf 117659824472148) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338135) (lf 1022424877485293588) (lf 6510338135) (lf 6510338135)) (node (lf 1729451534196801632) (lf 8191048005539336503318) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 4228079631) (lf 1080990363332509798) (lf 4228079631) (lf 4228079631)) (node (lf 7047028805) (lf 963870382527004726) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 7674638245168773726220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 8560036932408750424090) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3187075) (lf 792723698397610020) (lf 1630343)) (node (lf 33538393350181) (lf 9371927868729675431980) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069898621072) (lf 1008918473160163404) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856913489) (lf 7969714093854136991758) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715087) (lf 131953476018288) (lf 891817184522125372) (lf 10805715087)) (node (lf 34638441930775) (lf 1080987063388209198) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 136347495727188) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781943) (lf 7305631310497920057364) (lf 16577781943) (lf 16577781943))) (node (node (lf 483355) (lf 139646903238734) (lf 483355) (lf 483355)) (node (lf 8523341871) (lf 1035947773143072858) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 5682263784414951669772) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 7674593214670058078230) (lf 3244301) (lf 3244301))) (node (node (lf 15100813465) (lf 94563637510188) (lf 15100813465) (lf 15100813465)) (node (lf 5302231115) (lf 1116992771199893558) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 999876089398919180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359055) (lf 972862187813437466) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384593) (lf 94566926155820) (lf 7674674288259443916838) (lf 1384593)) (node (lf 1062944631225090188) (lf 112162266251310) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133264076869) (lf 8486511192379956658252) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367650955440) (lf 936826793187835918) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403111059) (lf 1080963973643681799) (lf 990910671452045372) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1008906384169500726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 9371954913417183887446) (lf 122610379350219) (lf 122610379350219)) (node (lf 136904835801273) (lf 7010591491709087449108) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111373) (lf 139647037456468) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 1144046258828066928) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 7010438364923710062604) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 936831191234347030) (lf 3490079) (lf 3490079))) (node (node (lf 810742502202318980) (lf 1116991675178090540) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 51132727140365) (lf 102260219166778) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 8117540246923703418892) (lf 893003) (lf 893003)) (node (lf 3473751) (lf 8560226083593100328986) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 855771894291857440) (lf 1335429)) (node (lf 3288670245) (lf 918828887218683948) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 8265123232001670463546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 675618013457858574) (lf 1941613) (lf 1941613))) (node (node (lf 5167521805) (lf 119855693643822) (lf 1044931877553012784) (lf 5167521805)) (node (lf 16174686377) (lf 1008908577555300398) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 1144031961552699470) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 8191291195521168441358) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 1144016568994218042) (lf 8117540277710028996676) (lf 100615582834835)) (node (lf 9150418326558640242840) (lf 1008918478797406284) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510321741) (lf 9150621011627589025888) (lf 6510321741) (lf 6510321741)) (node (lf 140204310257855) (lf 8191345242015231868948) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214813711) (lf 123154228609120) (lf 2214813711) (lf 2214813711)) (node (lf 127008023044291) (lf 1008906378532208694) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 7969714092754625363980) (lf 827491) (lf 827491)) (node (lf 3424567) (lf 720660606801412122) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3285391) (lf 7969930276531855818784) (lf 565253)) (node (lf 1400875) (lf 1080958476085788716) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 9150620990736868098106) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 7969687072256372719630) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597698182) (lf 12080685134) (lf 7674701319752812838968) (lf 9597698182)) (node (lf 101716973625493) (lf 117653516222510) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 1008926169741606996) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800631) (lf 6789095454835348815892) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 8926167118) (lf 8560280156475442823248) (lf 5973155865)) (node (lf 4094124077) (lf 126455917625428) (lf 4094124077) (lf 4094124077)) (node (lf 52232909938767) (lf 972862188551864346) (lf 52232909938767) (lf 52232909938767)) (node (lf 3449251) (lf 720658407778156566) (lf 3449251) (lf 3449251))) (node (node (lf 6375530511) (lf 1144040758115811430) (lf 6375530511) (lf 6375530511)) (node (lf 13490512069) (lf 981884781036519478) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 8560081960708442816524) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 8117360110635189665818) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 3383707) (lf 8191147092427720228900) (lf 598041)) (node (lf 90673421184014633310388236) (lf 9371954890327439704108) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107603027) (lf 1117004865827668044) (lf 6107603027) (lf 6107603027)) (node (lf 7584161841) (lf 6789149494732342476814) (lf 7584161841) (lf 7584161841))) (node (node (lf 11879456909) (lf 139650057355269) (lf 999903577189630012) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 139646433263662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 1144040757645852756) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131097) (lf 8191075026037589147668) (lf 8121131097) (lf 8121131097))) (node (node (lf 120409073868947) (lf 119855693643860) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866551) (lf 123157382725728) (lf 140200551866551) (lf 140200551866551)) (node (lf 139653010940122) (lf 6789068428839538032652) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293461) (lf 792716001816215574) (lf 3293461) (lf 3293461))) (node (node (lf 2885984291) (lf 1116987273641312300) (lf 2885984291) (lf 2885984291)) (node (lf 5302214723) (lf 9372026953419035902006) (lf 5302214723) (lf 5302214723)) (node (lf 136905372803303) (lf 7969849200743446724620) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490127) (lf 7674701303260138422298) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646761) (lf 94566926286892) (lf 990883183661121574) (lf 1646761)) (node (lf 34637904994319) (lf 12080414766) (lf 34637904994319) (lf 34637904994319)) (node (lf 64327135043605) (lf 1035940071327170636) (lf 64327135043605) (lf 64327135043605)) (node (lf 958515) (lf 7674701296663068655630) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 1144014369836744758) (lf 1044957166320730172) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1116992775226589238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1008926170010091610) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531562716496056) (lf 936830091722719252) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6241345549) (lf 117656670470230) (lf 6241345549) (lf 6241345549)) (node (lf 55530505150531) (lf 8043618185729653817398) (lf 55530505150531) (lf 55530505150531)) (node (lf 106389051217826615441096736) (lf 8191029985643268849676) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3309861) (lf 7969849206241004863510) (lf 3309861) (lf 3309861))) (node (node (lf 56628540203047) (lf 819749695819005996) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 102261292908602) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 8560280119092047478796) (lf 909355) (lf 909355)) (node (lf 3211609) (lf 8191345245313766752282) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 990879885126238240) (lf 1335431)) (node (lf 7046832169) (lf 918828888695078956) (lf 7046832169) (lf 7046832169)) (node (lf 52232104501263) (lf 9150566947541339553850) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 7674521152677973508110) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 126452763508782) (lf 7969876242132420296752) (lf 112711552868493)) (node (lf 3959873587) (lf 1116994970222805038) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1144034160575987790) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 8560262105793049591822) (lf 8121131093) (lf 8121131093))) (node (node (lf 7896026202252887867526) (lf 963882479369502796) (lf 8560289157077627813956) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 1117004869854494796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 9372063005305799114848) (lf 14832853197) (lf 14832853197)) (node (lf 140204243140798) (lf 6493947550754970746902) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228128791) (lf 1144037459580928096) (lf 4228128791) (lf 4228128791)) (node (lf 1035945575462789254) (lf 1144014369366589494) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859747) (lf 7969732107153134878732) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 7674566195271317061658) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3391859) (lf 8117540257918819696672) (lf 1613957)) (node (lf 11611234467) (lf 8265105209906579554348) (lf 11611234467) (lf 11611234467)) (node (lf 132505178579145) (lf 9372062984415078187066) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 6125039686479826386958) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 117659824857174) (lf 8117450199120411656248) (lf 3288473615)) (node (lf 828761849185206420) (lf 136347495596078) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103972048106303450790821912) (lf 1117012562409111636) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114800375) (lf 8117261028144852451348) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 119855827861582) (lf 14563877015) (lf 14563877015)) (node (lf 4228341815) (lf 981902378591273046) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 1044942873944719428) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 7674566193072293806102) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844508686) (lf 1117024658043895920) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14027399365) (lf 9371927874227233570870) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 8117396131735627300876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 7010591495007622332442) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 3506559) (lf 972867685371576356) (lf 1253511)) (node (lf 95119232770189) (lf 1144008871808630828) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 8855401037858544992332) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074417) (lf 792711603769704462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 837769595309211702) (lf 990899676335603772) (lf 14027202705)) (node (lf 135802505339063) (lf 1144046255204073518) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 8117306064141126238228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119859250946194) (lf 8926298196) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819243169) (lf 1144037462735044704) (lf 12819243169) (lf 12819243169)) (node (lf 6510338141) (lf 7674512144379207122956) (lf 6510338141) (lf 6510338141)) (node (lf 3277079) (lf 828744798835245078) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 918833291573428268) (lf 11476983971) (lf 11476983971)) (node (lf 14698520779) (lf 7896125300132025040954) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803273) (lf 7674728317161321299980) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260753) (lf 8560145018799807512602) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9597722763) (lf 1144008872278605868) (lf 8191237165519779430438) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 837769590141796398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 8560145012202737745934) (lf 1007715) (lf 1007715))) (node (node (lf 10182981044251920580612) (lf 102263641767994) (lf 8191246185913173721150) (lf 10182981044251920580612)) (node (lf 1405189058262794264) (lf 102266661666874) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 999920078253801626) (lf 9371954915616207143002) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1007675) (lf 1044916484390223892) (lf 1007675) (lf 1007675))) (node (node (lf 6241394709) (lf 1144031962022789206) (lf 6241394709) (lf 6241394709)) (node (lf 918844288368394372) (lf 9150422830154240180278) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 693631312455745548) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 7674728322658879438870) (lf 3375405) (lf 3375405))) (node (node (lf 127005875314855) (lf 8855256905078282829868) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 1144016568389845050) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 5903624714399380570126) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342681) (lf 7969741125347505913888) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597579) (lf 3506535) (lf 7969849211738563002400) (lf 1597579)) (node (lf 12416524455) (lf 94563637772332) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644899552838074382) (lf 8855446063959214129210) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 8559964868217642598414) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891648401540) (lf 136348368306222) (lf 8560262124484747264048) (lf 918828891648401540)) (node (lf 12148170899) (lf 963882476215304238) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 131948912345166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007221) (lf 5903633724897170210836) (lf 2007221) (lf 2007221))) (node (node (lf 1677910037) (lf 112159112331340) (lf 8191327255104513048646) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 123157382692942) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034767) (lf 9150666050922397696102) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523817057) (lf 7305604289999667413014) (lf 8523817057) (lf 8523817057))) (node (node (lf 6375858209) (lf 131950455947364) (lf 6375858209) (lf 6375858209)) (node (lf 5436416071) (lf 1080963973643927606) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 7010510422517748121612) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 8560009910810986151962) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3539315) (lf 8560280130087163756576) (lf 581639)) (node (lf 12550758539) (lf 9371909854331165917228) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898653896) (lf 1117004865827618892) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194343) (lf 7010483402019495477262) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 123157382996064) (lf 8191327247407931654200) (lf 3288604689)) (node (lf 1098977826827436180) (lf 1080983764853276718) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930391) (lf 1117015860944044116) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783975) (lf 6493974571253223391252) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 126452897726542) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 1117010367412633686) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 7010402336126691033100) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 8560009908611962896406) (lf 3260681) (lf 3260681))) (node (node (lf 270361) (lf 98967589601324) (lf 270361) (lf 270361)) (node (lf 15638077641) (lf 9150593966940080570422) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 882782497342455820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440973) (lf 855768595756974106) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253509) (lf 98967590314028) (lf 8191327236412815376420) (lf 1253509)) (node (lf 792728653582860428) (lf 9372026947921477763116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 8855419052257054507084) (lf 14698569923) (lf 14698569923)) (node (lf 132506789224625) (lf 7010591488410552565774) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 100064618643510) (lf 999907975236206652) (lf 10134659219)) (node (lf 105015642841255) (lf 100067638362166) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357895706) (lf 9371927891819419615318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 7674638249566820237332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214813717) (lf 131950455947348) (lf 2214813717) (lf 2214813717)) (node (lf 12752126112) (lf 1080990366486626406) (lf 12752126112) (lf 12752126112)) (node (lf 6510338081) (lf 8559955859918876213260) (lf 6510338081) (lf 6510338081)) (node (lf 3490077) (lf 8191183113528157863958) (lf 3490077) (lf 3490077))) (node (node (lf 6641602578041397330052) (lf 1008905284121002028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 8486421110491804434490) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 8560172032700990390284) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490133) (lf 8191246166121964421146) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10403045515) (lf 100064618266670) (lf 7010591507102250238000) (lf 10403045515)) (node (lf 62125695688749) (lf 1080963973643681838) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641372183) (lf 9372062994310682837068) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 8191237152325639897102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 102263507681338) (lf 8191345265104976052286) (lf 810731505810817156)) (node (lf 12416639145) (lf 1035930180957028410) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 9150666044325327929434) (lf 53332555817045) (lf 53332555817045)) (node (lf 1999068) (lf 8191210134026410508308) (lf 1999068) (lf 1999068))) (node (node (lf 4093812749) (lf 1035947770123173978) (lf 4093812749) (lf 4093812749)) (node (lf 1630279) (lf 8043699250522946633782) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 8191048000041778364428) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359023) (lf 8117504223624242528278) (lf 3359023) (lf 3359023))) (node (node (lf 8486322021408760414342) (lf 837764094328520748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301325) (lf 102261292957754) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 7674512145478718750734) (lf 1941675) (lf 1941675)) (node (lf 3473755) (lf 8117360113933724549152) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7674674284960909033504) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 8855274919476792344620) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 8265105217603160948794) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 6124994650483552600078) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 9060384814) (lf 972874282441343024) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 102260219002926) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110882003) (lf 136347495596110) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 8191246159524894654478) (lf 2023651) (lf 2023651))) (node (node (lf 5838659603) (lf 1080966174210916410) (lf 8117504248913009967172) (lf 5838659603)) (node (lf 136901614280857) (lf 112162266316876) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241869901) (lf 1117015860944076896) (lf 6241869901) (lf 6241869901)) (node (lf 8523735135) (lf 8560226080294565445652) (lf 8523735135) (lf 8523735135))) (node (node (lf 10478164998020239933452) (lf 1117012563281772634) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 98531217821735768226848774) (lf 9371864823832450269238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714698912) (lf 7010483400919983849484) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522863) (lf 8560289131788860375062) (lf 3522863) (lf 3522863)))) (node (node (node (lf 106501) (lf 3457387) (lf 8191237162221244547104) (lf 106501)) (node (lf 12416589993) (lf 981879282807242796) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 1116994970223149114) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 7231817309306648477710) (lf 1957999) (lf 1957999))) (node (node (lf 79174434898054) (lf 102266662068282) (lf 990893079265771576) (lf 79174434898054)) (node (lf 12550824083) (lf 123151745400878) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1080981565829988436) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 8117243013746342936596) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410069) (lf 1117004866834595916) (lf 8191327260602071187536) (lf 3825410069)) (node (lf 104466155389082) (lf 119858847760468) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701903) (lf 972859989528608790) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 8559982887014198624278) (lf 3162371) (lf 3162371))) (node (node (lf 6375563279) (lf 1080990363466727526) (lf 6375563279) (lf 6375563279)) (node (lf 5973352521) (lf 8486466144289054965814) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 7969786150348663422988) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 792718200839471130) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204817) (lf 3219847) (lf 7674638258362913259556) (lf 204817)) (node (lf 26941055082509) (lf 1008900881242652716) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609772716176) (lf 112156897607756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211025) (lf 8117288046444081840142) (lf 7584211025) (lf 7584211025))) (node (node (lf 11879456911) (lf 131953476034672) (lf 936853181466918972) (lf 11879456911)) (node (lf 31339772698647) (lf 1117015860944044078) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 139646433263700) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577650871) (lf 7674566191972782178324) (lf 16577650871) (lf 16577650871))) (node (node (lf 745499) (lf 139647037456462) (lf 745499) (lf 745499)) (node (lf 12819325111) (lf 1080983769416859738) (lf 12819325111) (lf 12819325111)) (node (lf 140202699612375) (lf 5903624713299868942348) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178773) (lf 7969741119849947774998) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 963864884029014060) (lf 15100813457) (lf 15100813457)) (node (lf 5167996995) (lf 1144014369366769718) (lf 5167996995) (lf 5167996995)) (node (lf 66528037642341) (lf 1044912086343712780) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408207) (lf 990876586591354906) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646737) (lf 963864887183458348) (lf 8560118003799113007142) (lf 1646737)) (node (lf 1062946280693858444) (lf 12080283694) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51133264076821) (lf 8855446073854818779212) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085497268139327664) (lf 990869989521588238) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 999917870841004092) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 100067638542390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 9150666042126304673878) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531563521933528) (lf 8191183112428646236180) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4093861909) (lf 981902375437156438) (lf 4093861909) (lf 4093861909)) (node (lf 13624713411) (lf 1144050656874578040) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7674521151578461880332) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522847) (lf 972859988790181910) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 1144013272942362668) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 963872580610670650) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 8191327223218675843084) (lf 892971) (lf 892971)) (node (lf 3490135) (lf 8117540254620284813338) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 882793492458733600) (lf 1597573)) (node (lf 3825541157) (lf 918828887621337132) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784583) (lf 981886980059775034) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194661) (lf 7010438366023221690382) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167751181) (lf 123154228576302) (lf 7969849220534656024624) (lf 5167751181)) (node (lf 16174686353) (lf 102261292744750) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 1008926169741606990) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019663920054450) (lf 8560226076996030562318) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118209782145171) (lf 112159112151116) (lf 8560262135479863541828) (lf 118209782145171)) (node (lf 1531963) (lf 112162266447948) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 9371981940512506298464) (lf 6241820749) (lf 6241820749)) (node (lf 140203773386943) (lf 8560280123490093989908) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128795) (lf 123154362826848) (lf 4228128795) (lf 4228128795)) (node (lf 963880284776317062) (lf 100062269653046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843875) (lf 8117288045344570212364) (lf 843875) (lf 843875)) (node (lf 3473719) (lf 7010483408616565243930) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3482023) (lf 8117504229121800667168) (lf 1155205)) (node (lf 3154485291) (lf 1116987273641623596) (lf 3154485291) (lf 3154485291)) (node (lf 101553901283135817486237712) (lf 9371981919621785370682) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584210991) (lf 8117261024846317568014) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 12080701518) (lf 7969849224932702535736) (lf 1187857)) (node (lf 134702591025317) (lf 119852807913518) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769429) (lf 119853479051348) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 693635710502256660) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 9060384846) (lf 8191345279398627213400) (lf 10268893333)) (node (lf 173726931304492) (lf 131953475846228) (lf 173726931304492) (lf 173726931304492)) (node (lf 69825364451415) (lf 124806381404208) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 7010483406417541988374) (lf 3482023) (lf 3482023))) (node (node (lf 6375858191) (lf 1117024657037197317) (lf 6375858191) (lf 6375858191)) (node (lf 14027399367) (lf 8486484158687564480566) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 828739301277106188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 8191147086930162090010) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 3408255) (lf 8560081973902582349860) (lf 598057)) (node (lf 90673421238059478307651596) (lf 1035922479141126188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5704933395) (lf 1144026463994544204) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 747675607495917582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 139650057412734) (lf 1044939574134423612) (lf 14026940557)) (node (lf 105015777091763) (lf 1080990361923141678) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117012018962432152) (lf 1117024657037197396) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121032793) (lf 8560009907512451268628) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073868939) (lf 119855827861588) (lf 120409073868939) (lf 120409073868939)) (node (lf 139650796044470) (lf 1035951071677956192) (lf 139650796044470) (lf 139650796044470)) (node (lf 139653010940118) (lf 666609714691473420) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326229) (lf 7674638250666331865110) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 1144008871808188460) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 9372062982216054931510) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404873) (lf 8117423153333391573004) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178833) (lf 7969849208440028119066) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7379454317793767374980) (lf 94567060504620) (lf 7674701309857208188966) (lf 7379454317793767374980)) (node (lf 25841409253391) (lf 131953475846190) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 1117004865827799116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974947) (lf 7969849201842958352398) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 918836587625283642) (lf 7969876249829001691198) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1144014372990861366) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 8486511200076538052698) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121530463204868280) (lf 972858889278554132) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6241624091) (lf 1080981567239487574) (lf 6241624091) (lf 6241624091)) (node (lf 46734412161093) (lf 8264979114614571089974) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212121) (lf 5903651734897633214476) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 8117423158830949711894) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 8043600165833586163756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 1035930175722340410) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811083) (lf 8560289126291302236172) (lf 811083) (lf 811083)) (node (lf 3227993) (lf 8560280126788628873242) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597575) (lf 3408231) (lf 999887084515196960) (lf 1597575)) (node (lf 7046897705) (lf 8855355984270085161004) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465414) (lf 9371927876426256826426) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 7969669057857863204878) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 126452897726510) (lf 8117450194722365145136) (lf 774698310208405636)) (node (lf 12282405043) (lf 1144016568389681198) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 1080987063388209230) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 8191345238716696985614) (lf 7852564565) (lf 7852564565))) (node (node (lf 963870386017198214) (lf 963882479503720524) (lf 8117504250012521594950) (lf 963870386017198214)) (node (lf 94905178124558541550665754) (lf 1144026467618766924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 1144040757645852772) (lf 15101305037) (lf 15101305037)) (node (lf 140203706269886) (lf 693636810013884438) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375612439) (lf 1144037459715145824) (lf 6375612439) (lf 6375612439)) (node (lf 1035945575395639430) (lf 981884780365381686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139018789) (lf 8117306059743079727116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7969714100451206758426) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3424627) (lf 8191327234213792120864) (lf 122887)) (node (lf 12550774955) (lf 963864884968865836) (lf 12550774955) (lf 12550774955)) (node (lf 132506252353741) (lf 112155823816780) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 6493974567954688507918) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 119858847760389) (lf 7969885253729721565240) (lf 5435957263)) (node (lf 1098979476296319140) (lf 139646433132590) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103972048137830297584074776) (lf 1144034160575987796) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130791) (lf 8191048004439824875540) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 123154362794062) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705591) (lf 1008923976355545174) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604059) (lf 1044959922079203408) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 7969714098252183502870) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613844475918) (lf 1144046255673950320) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 14564270277) (lf 1008906378800791606) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 8191183108030599725068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 7674674281662374150170) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 3539327) (lf 999889283538452516) (lf 1384583)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 9150548943038434689100) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 7674638246268285353998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 100064618463286) (lf 999906875724562492) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 1144050653250650158) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189211) (lf 981902373222563926) (lf 52233044189211) (lf 52233044189211)) (node (lf 113643491687329514818043960) (lf 8191093040436098662420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119859250946186) (lf 126452763508820) (lf 119859250946186) (lf 119859250946186)) (node (lf 12416589985) (lf 131953475846244) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 7969660049559096819724) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 7010591492808599076886) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 98967589912620) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 8043699252721969889338) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803241) (lf 7969876222341210996748) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375445) (lf 8117450182627737239578) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10403029131) (lf 1144008872412823596) (lf 8560172046994641551398) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 100061195714606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775721031) (lf 9371981929517390020684) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 7305793436785970806798) (lf 811091) (lf 811091))) (node (node (lf 99516071190675) (lf 963872583899070522) (lf 8560226103384309628990) (lf 99516071190675)) (node (lf 12416639157) (lf 981886985428484154) (lf 12416639157) (lf 12416639157)) (node (lf 990912328639266970) (lf 1080983764853358682) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16443613405) (lf 7674701299961603538964) (lf 16443613405) (lf 16443613405))) (node (node (lf 4093911053) (lf 1144031962157006934) (lf 4093911053) (lf 4093911053)) (node (lf 109964384813188) (lf 9371783759039157452854) (lf 109964384813188) (lf 109964384813188)) (node (lf 123710025179297) (lf 7674539165976971395084) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 8117459187627968741398) (lf 3440941) (lf 3440941))) (node (node (lf 127005875298467) (lf 9150404810258172526636) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 963872580610719802) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 6124985643284297842702) (lf 1958125) (lf 1958125)) (node (lf 3359067) (lf 8560036935707285307424) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 8117423164328507850784) (lf 1335443)) (node (lf 15637749927) (lf 94564711514156) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 5903651735997144842254) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 136348502523950) (lf 8560280138883256778800) (lf 1171471)) (node (lf 12550856883) (lf 1008918473160097838) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 1117024657037197390) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 675621311992741908) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1035940073407561804) (lf 8560262136579375169606) (lf 2214797335)) (node (lf 105015911276699) (lf 131953475846222) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 9372026979807314968678) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523751521) (lf 7674539171474529533974) (lf 8523751521) (lf 8523751521))) (node (node (lf 1812127759) (lf 136348368306276) (lf 1812127759) (lf 1812127759)) (node (lf 5973286983) (lf 1116992771199762486) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 8191102043237306908684) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8117306067439661121562) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3252619) (lf 8560289137286418513952) (lf 1171591)) (node (lf 837764100167843978) (lf 981879283478380588) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229187940496) (lf 1144026463994495052) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114734831) (lf 7231844330904412749838) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436088337) (lf 123157383012448) (lf 8560262128882793775160) (lf 5436088337)) (node (lf 1098979476296204436) (lf 1117012562409111598) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509721) (lf 1144037459110920276) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 720657308266528788) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 131950321729614) (lf 14563942553) (lf 14563942553)) (node (lf 4228309039) (lf 1144031965176905814) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 7674485122781442850828) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 738672806287671318) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 819749693805674540) (lf 270353) (lf 270353)) (node (lf 15638143177) (lf 9371954895824997842998) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 936825693676208140) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 882790193923850266) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384581) (lf 98967590330412) (lf 8560289139485441769508) (lf 1384581)) (node (lf 1062946280693907620) (lf 9372062976718496792620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587536) (lf 7305739393590442262542) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094675) (lf 1035927978913873974) (lf 972891874627551292) (lf 10403094675)) (node (lf 105015642742935) (lf 100067638411318) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 1008923970986836054) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641238745) (lf 8117360107336654782484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214813709) (lf 136348368306260) (lf 2214813709) (lf 2214813709)) (node (lf 104465954111648) (lf 1117019163505655910) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510321753) (lf 5682272791614206427148) (lf 6510321753) (lf 6510321753)) (node (lf 3408159) (lf 8560117995003019984918) (lf 3408159) (lf 3408159))) (node (node (lf 774711505958748292) (lf 98967590043692) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921869) (lf 8855355991966666555450) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129196200) (lf 7969930265536739541004) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359063) (lf 7969930273233320935450) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11476787339) (lf 102263641554990) (lf 855780690384879664) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 1116992771199516718) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 117653516222542) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 8560172033800502018062) (lf 2023669) (lf 2023669))) (node (node (lf 98966046916740) (lf 102263641899066) (lf 7674737355146901635140) (lf 98966046916740)) (node (lf 12416639129) (lf 1080966177230815290) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817037) (lf 9372026973210245202010) (lf 53332555817037) (lf 53332555817037)) (node (lf 1933532) (lf 8560145015501272629268) (lf 1933532) (lf 1933532))) (node (node (lf 6241296397) (lf 1080983764853276677) (lf 6241296397) (lf 6241296397)) (node (lf 56630687948871) (lf 8265060179407863906358) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890896033) (lf 8559982881516640485388) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 8191291199919214952470) (lf 3408175) (lf 3408175))) (node (node (lf 1035927981128999046) (lf 7896044227642150830124) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121509793800333) (lf 1035930175722389562) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 8117234003248553295886) (lf 1958115) (lf 1958115)) (node (lf 3490139) (lf 8191147090228696973344) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 1138821) (lf 3375461) (lf 7969822190140798730272) (lf 1138821)) (node (lf 3825541159) (lf 9150422824656682041388) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 8855401027962940342330) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 6493929531958414721038) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 117656670355502) (lf 990888681219260464) (lf 1155085)) (node (lf 11879686289) (lf 963872580610506798) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 139646433132622) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 8560181040999756775438) (lf 2023635) (lf 2023635))) (node (node (lf 5838921751) (lf 1116994971095728186) (lf 8191291225207982391364) (lf 5838921751)) (node (lf 16711622825) (lf 963882482523619404) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767885) (lf 1144037459110953056) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523604031) (lf 8117540251321749930004) (lf 8523604031) (lf 8523604031))) (node (node (lf 10478164998019837231116) (lf 1144034161046044762) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 118210990497987) (lf 100061195911222) (lf 118210990497987) (lf 118210990497987)) (node (lf 1013431976446263456) (lf 7231844329804901122060) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244337) (lf 6493974574551758274586) (lf 3244337) (lf 3244337)))) (node (node (node (lf 172037) (lf 3506539) (lf 8117459193125526880288) (lf 172037)) (node (lf 15637815465) (lf 1008900880974118956) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 1144016568390025274) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 7305604285601620901902) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174434898054) (lf 102266662084666) (lf 999900278654730296) (lf 79174434898054)) (node (lf 6863008549520194945170) (lf 131948912164910) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882133) (lf 1117010363385823316) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 5903651739295679725588) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1144026464464650316) (lf 8560262142076933308496) (lf 5972893717)) (node (lf 102816283967642) (lf 123157382692948) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338127) (lf 84669039607834) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 6375858203) (lf 1117019160351539302) (lf 6375858203) (lf 6375858203)) (node (lf 7047094345) (lf 8855401025763917086774) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777063) (lf 8117360102938608271372) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 7674638252865355120666) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335889) (lf 3416479) (lf 7969786163542802956324) (lf 335889)) (node (lf 33538393350157) (lf 8855446056262632734764) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 1035940071327039564) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 8191075022739054264334) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 136351522529400) (lf 972881979022753852) (lf 14026940559)) (node (lf 34638307581975) (lf 1144037459110920238) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 1080990361923141716) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 7969714097152671875092) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 117656670355540) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 1117012566435889242) (lf 17114325179) (lf 17114325179)) (node (lf 123160269373654) (lf 6051198665889813790732) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195157) (lf 8191102048734865047574) (lf 3195157) (lf 3195157))) (node (node (lf 123156108083344) (lf 94564711252012) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107537483) (lf 8855473083357955145782) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738633) (lf 7231979437793722482700) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440975) (lf 999883785980313626) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384601) (lf 981879285692973100) (lf 855775192826740774) (lf 1384601)) (node (lf 34637904994343) (lf 119858847760430) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 999877188910546958) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 1116992772072472630) (lf 1044953867785797692) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1035927981933772854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439131) (lf 9372026971011221946454) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 855765297222090772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241345557) (lf 981902375571374166) (lf 6241345557) (lf 6241345557)) (node (lf 14161584323) (lf 7527109351664846848054) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 7969669056758351577100) (lf 6510288929) (lf 6510288929)) (node (lf 3195173) (lf 999881586957058070) (lf 3195173) (lf 3195173))) (node (node (lf 56628003282983) (lf 6863008545114027376684) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939109294114947140) (lf 981886979388588090) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909411) (lf 8560262104693537964044) (lf 909411) (lf 909411)) (node (lf 3539287) (lf 8191327230915257237530) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 936836688792485920) (lf 1138823)) (node (lf 7046766629) (lf 8043699245025388494892) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 8486484160886587736122) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 7231799294908138962958) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 123154362794030) (lf 8560145030894435418160) (lf 81000834017446539126980612)) (node (lf 1080961228892078224) (lf 1035930175722176558) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415255) (lf 1080983764853276750) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 8117540248023215046670) (lf 2007157) (lf 2007157))) (node (node (lf 819738705199775878) (lf 112159112200268) (lf 8191345268403510935620) (lf 819738705199775878)) (node (lf 34638710399027) (lf 1035940076561678412) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709890977997) (lf 9150666047623862812768) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204243271902) (lf 8560289130689348747284) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375612443) (lf 1035951068658057312) (lf 6375612443) (lf 6375612443)) (node (lf 1035937878814244998) (lf 1080963973643878454) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892579) (lf 8191075021639542636556) (lf 1892579) (lf 1892579)) (node (lf 3522871) (lf 7231844337501482516506) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1220741) (lf 3539313) (lf 8191291205416773091360) (lf 1220741)) (node (lf 3959791659) (lf 1144008871808499756) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461298454544) (lf 9150666026733141884986) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 8191048001141289992206) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 12080685140) (lf 8191210153817619808312) (lf 1140973581)) (node (lf 134702591025301) (lf 123151745450030) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769369) (lf 1035947767908483156) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798647) (lf 7674539170375017906196) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 117656804573262) (lf 8560280160873489334360) (lf 10805780631)) (node (lf 1564735) (lf 136351522422868) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 999903577525436478) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 7231844335302459260950) (lf 3514795) (lf 3514795))) (node (node (lf 10551960966120767406094) (lf 1117024657909678192) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 14564270279) (lf 8855419040162426601526) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 7010591487311040937996) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 8560081968405024210970) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 7010591500505180471332) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1080958476085919788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 8043744298613848326220) (lf 6107619411) (lf 6107619411)) (node (lf 7583965233) (lf 7305658328797149446158) (lf 7583965233) (lf 7583965233))) (node (node (lf 11879587985) (lf 139650057355271) (lf 936856480001851452) (lf 11879587985)) (node (lf 105015777091751) (lf 1117019159478976558) (lf 105015777091751) (lf 105015777091751)) (node (lf 9150593986187843141784) (lf 1144046255204073556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032761) (lf 738671706776043540) (lf 8121032761) (lf 8121032761))) (node (node (lf 102264984453258) (lf 123154228576340) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308721) (lf 1080987067951743072) (lf 12819308721) (lf 12819308721)) (node (lf 139652943790294) (lf 7010429357724455305228) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162391) (lf 8191147084731138834454) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 819754099771097132) (lf 11476967587) (lf 11476967587)) (node (lf 5302214667) (lf 918836583800078394) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 8191210129628363997196) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211601) (lf 8117423161029972967450) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006739467) (lf 1080958477495304236) (lf 7969849215037097885734) (lf 1006739467)) (node (lf 34637770711055) (lf 136351522422830) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632852) (lf 1144026463994675276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 8117423154432903200782) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 102263641718842) (lf 8191237178713918963774) (lf 1220629)) (node (lf 11511308765289750265880) (lf 918836590645182522) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 999920078253867210) (lf 8855446081551400173658) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1040507) (lf 990873288056471572) (lf 1040507) (lf 1040507))) (node (node (lf 2214764557) (lf 1080981567373705302) (lf 2214764557) (lf 2214764557)) (node (lf 55531042086981) (lf 837769592960401462) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 6493947545257412608012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227943) (lf 8191210135125922136086) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120682653817520134) (lf 8264961094718503436332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114897932) (lf 1080966172667134010) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811051) (lf 5534689832924518449166) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 8560289133987883630618) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1044923081459990560) (lf 1204363)) (node (lf 11342766245) (lf 9150503889449974857772) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 1008908577824047162) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 8117243010447808053262) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 131950321729582) (lf 8560172052492199690288) (lf 918813498284261508)) (node (lf 12550840499) (lf 112155421147182) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 1117015860944044110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040053) (lf 8560289127390813863950) (lf 2040053) (lf 2040053))) (node (node (lf 963870385950048390) (lf 981896877879017548) (lf 8191291226307494019142) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 12080283726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155916) (lf 1144046255204073572) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148553160883421374) (lf 7010456384819777716246) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228128783) (lf 126452763508836) (lf 4228128783) (lf 4228128783)) (node (lf 1646665) (lf 1008906378532257846) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 8191093036038052151308) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 8117288053041151606810) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3473779) (lf 8560262115688654241824) (lf 188423)) (node (lf 11611234443) (lf 8855401020266358947884) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353737) (lf 963882476215320652) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735087) (lf 6789122473134578204686) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 119858848112730) (lf 8560181064089500958776) (lf 2214731789)) (node (lf 1098979476296319124) (lf 1008923970718318638) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103972048137830297449857048) (lf 1035951066443415636) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130775) (lf 8559982885914686996500) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393365) (lf 8926298190) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 117659824586838) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418639) (lf 5682236762817187397644) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 8117288050842128351254) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613441822734) (lf 1144046255808168048) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 15638012101) (lf 8486511180285328752694) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 8560117989505461846028) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 7969822186842263846938) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646727) (lf 3244417) (lf 7969849213937586257956) (lf 1646727)) (node (lf 130304007577741) (lf 9371981911925203976236) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 9371909871923351961676) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 8191147080333092323342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1044942872669356092) (lf 1204243)) (node (lf 135802102669479) (lf 837769598329110582) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 8855419057754612645974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456473) (lf 7010510426915794632724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983751221386) (lf 126452897726548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12752191664) (lf 136351522422884) (lf 12752191664) (lf 12752191664)) (node (lf 6510338137) (lf 8117234002149041668108) (lf 6510338137) (lf 6510338137)) (node (lf 3326231) (lf 7305739397988488773654) (lf 3326231) (lf 3326231))) (node (node (lf 55528357404707) (lf 963869287847215148) (lf 55528357404707) (lf 55528357404707)) (node (lf 14698504331) (lf 8265060181606887161914) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664621465800) (lf 8117450174931155845132) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424597) (lf 8191237158922709663770) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11476770955) (lf 12080685102) (lf 8560262118987189125158) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 981884780365135918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 9150666036628746534988) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7674728318260832927758) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 981886982408585274) (lf 8191327250706466537534) (lf 810731505810817156)) (node (lf 101717107974297) (lf 1008908583192756282) (lf 101717107974297) (lf 101717107974297)) (node (lf 999919527894007962) (lf 1117012562409193562) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16376496348) (lf 7969849205141493235732) (lf 16376496348) (lf 16376496348))) (node (node (lf 6241394701) (lf 119855693725786) (lf 6241394701) (lf 6241394701)) (node (lf 112163408068740) (lf 918834385179476022) (lf 112163408068740) (lf 112163408068740)) (node (lf 123710025113761) (lf 7969687071156861091852) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 8191246163922941165590) (lf 3457325) (lf 3457325))) (node (node (lf 819747502366670982) (lf 9371765739143089799212) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121510062301381) (lf 981886979388637242) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 666610814203101198) (lf 1941731) (lf 1941731)) (node (lf 3391835) (lf 792721499374354464) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 8191210140623480274976) (lf 1597587)) (node (lf 11879653541) (lf 1080958476085739564) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941709) (lf 6493947546356924235790) (lf 1941709) (lf 1941709))) (node (node (lf 3154255887) (lf 139646903238702) (lf 8560289146082511536176) (lf 3154255887)) (node (lf 12282388643) (lf 1080976068271767598) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 1144046255204073550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523817079) (lf 7010438369321756573716) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 1080976069681348684) (lf 8191345269503022563398) (lf 3825410071)) (node (lf 105015911211163) (lf 136351522422862) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338139) (lf 9372063014101892137072) (lf 6510338139) (lf 6510338139)) (node (lf 8121098337) (lf 7969687076654419230742) (lf 8121098337) (lf 8121098337))) (node (node (lf 4228079639) (lf 139646903238756) (lf 4228079639) (lf 4228079639)) (node (lf 5436416069) (lf 1144014369366638646) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 792710504258076684) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326269) (lf 6789149501329412243482) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1237127) (lf 3408249) (lf 747687702123823140) (lf 1237127)) (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 1080978823225868432) (lf 963882476215369804) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114718439) (lf 7305631307199385174030) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 12080685156) (lf 8560289150480558047288) (lf 5436219409)) (node (lf 1499191) (lf 1144034160575987758) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 126450683117652) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783927) (lf 7010483405318030360596) (lf 17114783927) (lf 17114783927))) (node (node (lf 14564139161) (lf 131950455947342) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 1008926175378800730) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195735) (lf 8117206980551277395980) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326217) (lf 6789149499130388987926) (lf 3326217) (lf 3326217))) (node (node (lf 794657) (lf 837764092583591980) (lf 794657) (lf 794657)) (node (lf 8560262142083443769540) (lf 1035927976699265078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243941) (lf 972854491232043020) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490125) (lf 891797393312808986) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646725) (lf 837764097751072812) (lf 792724797909237798) (lf 1646725)) (node (lf 8707655931444491223180) (lf 100067638165550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981902380672499858) (lf 9371927886321861476428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919587504) (lf 8191183109130111352846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 1080963973643681797) (lf 990906273405468732) (lf 12013707411)) (node (lf 135802505322663) (lf 963870387895713846) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825607806998102042) (lf 8855446079352376918102) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905641238713) (lf 8560081965106489327636) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4093911067) (lf 136348502523988) (lf 4093911067) (lf 4093911067)) (node (lf 12349472928) (lf 1144040761269928038) (lf 12349472928) (lf 12349472928)) (node (lf 6510321745) (lf 5903633720499123699724) (lf 6510321745) (lf 6510321745)) (node (lf 3440927) (lf 855766396733718550) (lf 3440927) (lf 3440927))) (node (node (lf 810740302977712260) (lf 1035926881885274156) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132727140421) (lf 9150503897146556252218) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579047833768) (lf 8117504218126684389388) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408215) (lf 8117504225823265783834) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13624270987) (lf 112159112134702) (lf 882802288551755824) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 1144014369366392878) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 119852807913550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 7674737325460087685134) (lf 2007267) (lf 2007267))) (node (node (lf 98966248267908) (lf 1035930175722176517) (lf 8117459212916736180292) (lf 98966248267908)) (node (lf 16711622839) (lf 1116994974249844794) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 9372063002007264231514) (lf 6510321755) (lf 6510321755)) (node (lf 16376496348) (lf 8117450179329202356244) (lf 16376496348) (lf 16376496348))) (node (node (lf 6241624085) (lf 1080983766262743130) (lf 6241624085) (lf 6241624085)) (node (lf 98530627489893313900199942) (lf 918834386253217846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622460577) (lf 6493974566855176880140) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440943) (lf 8560226081394077073430) (lf 3440943) (lf 3440943))) (node (node (lf 1035927981061849222) (lf 8043618180232095678508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 1080966172667183162) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 8191020979543525720078) (lf 1958091) (lf 1958091)) (node (lf 3539291) (lf 8560081971703559094304) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 1204357) (lf 3391845) (lf 8191183119025716002848) (lf 1204357)) (node (lf 7046766631) (lf 9371783753541599313964) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 9150548933142830039098) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986468854513834) (lf 6789077437138304417806) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3020038157) (lf 117656804573230) (lf 999895880608219184) (lf 3020038157)) (node (lf 16174686381) (lf 981886979388424238) (lf 16174686381) (lf 16174686381)) (node (lf 135804653084887) (lf 981902372551442510) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 8117504219226196017166) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 1116994971229945914) (lf 8560226106682844512324) (lf 84023517546404981246148614)) (node (lf 16711622809) (lf 981896881033134156) (lf 16711622809) (lf 16711622809)) (node (lf 6510321749) (lf 8855473106447699329120) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 8191327227616722354196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214813719) (lf 1144034161180262490) (lf 2214813719) (lf 2214813719)) (node (lf 127008023060679) (lf 981884780365332534) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013430876934635680) (lf 7674566187574735667212) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 6789122479731647971354) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3539307) (lf 8191246169420499304480) (lf 303109)) (node (lf 15637881001) (lf 94564711563308) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 8855473085556978401338) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 7674539167076483022862) (lf 8523751535) (lf 8523751535))) (node (node (lf 9664848006) (lf 112162266718284) (lf 1044936275599523896) (lf 9664848006)) (node (lf 101716973740197) (lf 139646433083438) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769431) (lf 1144031961552699476) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 6493947549655459119124) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 1144026464598868044) (lf 8191345275000580702288) (lf 5972959257)) (node (lf 855786745484361882) (lf 12080414804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8523620447) (lf 936833391532834842) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 6789122477532624715798) (lf 3416479) (lf 3416479))) (node (node (lf 4228046863) (lf 1117019160485757030) (lf 4228046863) (lf 4228046863)) (node (lf 7047159881) (lf 9150548930943806783542) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 8191147079233580695564) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260741) (lf 7969786158045244817434) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 3359103) (lf 8117360116132747804708) (lf 335897)) (node (lf 33538124849165) (lf 9150593961442522431532) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 1080976068271833164) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 8560009904213916385294) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805715085) (lf 136351522545784) (lf 990896377800671292) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 131948912345134) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1117019159478976596) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147481) (lf 8117288049742616723476) (lf 8121147481) (lf 8121147481))) (node (node (lf 6107389979) (lf 117656804573268) (lf 6107389979) (lf 6107389979)) (node (lf 17114325175) (lf 1144034164200161370) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621479638) (lf 6493920523659648335884) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 8560036930209727168534) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 1080958476085477420) (lf 2617548835) (lf 2617548835)) (node (lf 5167996939) (lf 9150666024534118629430) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487591464) (lf 7674701295563557027852) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457359) (lf 1044919782925107226) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646745) (lf 1008900883457245228) (lf 972868784883204134) (lf 1646745)) (node (lf 26941189316623) (lf 123157382692910) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 9371954907919625748556) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 7231979438893234110478) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 1044956066809086012) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1080963978207559734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 9372062999808240975958) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521802424) (lf 882786895388966932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4093861901) (lf 1008923973335646294) (lf 4093861901) (lf 4093861901)) (node (lf 8338874188302428700867) (lf 837769591886659638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510223393) (lf 8117243009348296425484) (lf 6510223393) (lf 6510223393)) (node (lf 3260709) (lf 7674701301061115166742) (lf 3260709) (lf 3260709))) (node (node (lf 56628003266595) (lf 7527091331768779194412) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344237589254090412032012) (lf 1008908577555464250) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909387) (lf 8191345237617185357836) (lf 909387) (lf 909387)) (node (lf 3178841) (lf 8560262112390119358490) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 972865486348320800) (lf 1204359)) (node (lf 3825606697) (lf 8265060173910305767468) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784527) (lf 8855419042361449857082) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 7305586271203111387150) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835723) (lf 8926298158) (lf 7674728336952530599984) (lf 112711552835723)) (node (lf 1466419) (lf 1080966172666970158) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 1117012562409111630) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 8191327224318187470862) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 112159246417996) (lf 8560280149878373056580) (lf 963853893275631750)) (node (lf 34638710399003) (lf 1080976072835465292) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305051) (lf 9372026976508780085344) (lf 15101305051) (lf 15101305051)) (node (lf 140204243271870) (lf 5903651740395191353366) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214780943) (lf 1117015861950873696) (lf 2214780943) (lf 2214780943)) (node (lf 8486466154191170060422) (lf 1116992771199713334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 8560009903114404757516) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 7305631313796454940698) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3359091) (lf 8560226086891635212320) (lf 1351813)) (node (lf 3959808043) (lf 8043744281021662281772) (lf 3959808043) (lf 3959808043)) (node (lf 101553901350691461164236816) (lf 9372026955618059157562) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 8559982882616152113166) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 12080701524) (lf 8560145035292481929272) (lf 2214731791)) (node (lf 134702322458773) (lf 131948912214062) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 1080983764853276756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986667575) (lf 7969687075554907602964) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 119855693643854) (lf 8560289168072744091736) (lf 12416393367)) (node (lf 34638576148527) (lf 139650057355348) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 936856482887630916) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 7305631311597431685142) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613844508694) (lf 1117024657037197319) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15638012103) (lf 9150566945342316298294) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 7969822179145682452492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 828746997858500634) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 3473791) (lf 855774093315112996) (lf 1187975)) (node (lf 97318390292621) (lf 1116987273641754668) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 8265105227498765598796) (lf 5839151123) (lf 5839151123)) (node (lf 111225344864161882050265136) (lf 8191102044336818536462) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027071633) (lf 139650057429118) (lf 972885277557686332) (lf 14027071633)) (node (lf 105015777091735) (lf 1117024657037197358) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454455960) (lf 1144050653250650196) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8120901689) (lf 7231862348601457147924) (lf 8120901689) (lf 8120901689))) (node (node (lf 119857170497674) (lf 123154362794068) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819308705) (lf 1117015864970772576) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8560081966206000955414) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 837768498280611884) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 918836584202731578) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 8560145011103226118156) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244369) (lf 8191210137324945391642) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1812062219) (lf 1116987274514333740) (lf 8560145025396877279270) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 139650057355310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726246480931749908) (lf 8855473095452583051340) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974899) (lf 8191210130727875624974) (lf 974899) (lf 974899))) (node (node (lf 5704458261) (lf 102263507550266) (lf 7969885257028256448574) (lf 5704458261)) (node (lf 11511308765289750265880) (lf 102266661617722) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 999920078253867162) (lf 9150593986731289870426) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1007707) (lf 999880487445430292) (lf 1007707) (lf 1007707))) (node (node (lf 4093911061) (lf 1117010364258517078) (lf 4093911061) (lf 4093911061)) (node (lf 97926090784102505085681668) (lf 8855274924974350483510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 6789095450437302304780) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309863) (lf 8560145016600784257046) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952419553286) (lf 819749696892747820) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 1116994970222968890) (lf 121510062301387) (lf 121510062301387)) (node (lf 614443) (lf 5682263785514463297550) (lf 614443) (lf 614443)) (node (lf 3293529) (lf 6789149504627947126816) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 7674701306558673305632) (lf 1335435)) (node (lf 11879653543) (lf 9371864818334892130348) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929432590) (lf 8486511182484352008250) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974509) (lf 8191029986742780477454) (lf 1974509) (lf 1974509))) (node (node (lf 918828891447050372) (lf 131950455947310) (lf 8117504237917893689392) (lf 918828891447050372)) (node (lf 12148170915) (lf 112155823800366) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 1144037459110920270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 5682272796012252938260) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 1008918475777507404) (lf 8560226107782356140102) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 119858847760462) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1144050653250650212) (lf 1826911) (lf 1826911)) (node (lf 8523817073) (lf 7231817313704694988822) (lf 8523817073) (lf 8523817073))) (node (node (lf 6375612431) (lf 131950321729636) (lf 6375612431) (lf 6375612431)) (node (lf 4899528773) (lf 100062269702198) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 747674507984289804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 8191075029336124031002) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3506547) (lf 8191345248612301635616) (lf 319495)) (node (lf 12550758563) (lf 9150548925446248644652) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353681) (lf 1080976068271784012) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449731119) (lf 720654009731645454) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 119858847760391) (lf 7969930289725995352120) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1117010363385823278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 1080987063388209236) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130743) (lf 6051252713483388846100) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563877013) (lf 126452763508814) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 1080981570393604182) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376054863) (lf 5903597691702104670220) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 8191075027137100775446) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1144050653720461432) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 8855446061760190873654) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 855760899175579660) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391821) (lf 8191183115727181119514) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187973) (lf 3342721) (lf 8191237164420267802660) (lf 1187973)) (node (lf 130303739076749) (lf 9150666019036560490540) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 981896875664425036) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 8560081961807954444302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 100064484425782) (lf 972886377069330492) (lf 1543675923)) (node (lf 135802102669463) (lf 918834391621926966) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 9150566962934502342742) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 792714902304587796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983751221386) (lf 131950321729620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12752191648) (lf 139650057355364) (lf 12752191648) (lf 12752191648)) (node (lf 6510338129) (lf 8191020978444014092300) (lf 6510338129) (lf 6510338129)) (node (lf 3375389) (lf 7674674279463350894614) (lf 3375389) (lf 3375389))) (node (node (lf 10773096719422698307588) (lf 981883686356729900) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981896882577490058) (lf 918836585276473402) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117024664621465768) (lf 8191237151226128269324) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473749) (lf 7969885237237047148570) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13624254603) (lf 12080701486) (lf 828759092486406192) (lf 13624254603)) (node (lf 1450033) (lf 1008906378532012078) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 9372026965513663807564) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 8117450176030667472910) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 1008908580172857402) (lf 8560262132181328658494) (lf 83572884127876)) (node (lf 136901614297269) (lf 102266661797946) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 1144034160576069722) (lf 1810525) (lf 1810525)) (node (lf 1999084) (lf 8117423157731438084116) (lf 1999084) (lf 1999084))) (node (node (lf 6241624097) (lf 1035947769988956250) (lf 6241624097) (lf 6241624097)) (node (lf 112163609419908) (lf 7896125297933001785398) (lf 112163609419908) (lf 112163609419908)) (node (lf 123709890961617) (lf 8117261023746805940236) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 7969930271034297679894) (lf 3522861) (lf 3522861))) (node (node (lf 1035920284480454790) (lf 7527109346167288709164) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 1008908577555513402) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 7010429358823966933006) (lf 1941707) (lf 1941707)) (node (lf 3440987) (lf 7674638256163890004000) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 8560145022098342395936) (lf 1597603)) (node (lf 12416524453) (lf 1116987273641574444) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 1035930175722520634) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941677) (lf 693632411967373326) (lf 1941677) (lf 1941677))) (node (node (lf 5301739535) (lf 100067638812726) (lf 855785088431390776) (lf 5301739535)) (node (lf 12282388627) (lf 1117004865827602478) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1144050653250650190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 1080976069815566412) (lf 8560289158177139441734) (lf 5972893719)) (node (lf 104466155454634) (lf 139650057355342) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690001999) (lf 76972458213388) (lf 53332690001999) (lf 53332690001999)) (node (lf 211114689167456) (lf 8117261029244364079126) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 6375563287) (lf 139647037456484) (lf 6375563287) (lf 6375563287)) (node (lf 5973286981) (lf 8265105215404137693238) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 7231916387398939181068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3350935) (lf 8117315074638915878938) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3449251) (lf 8560036937906308562980) (lf 1368199)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 981896874993287244) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1974385) (lf 7674566188674247294990) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 126455917879398) (lf 882809985133166652) (lf 9731956877)) (node (lf 34638441930791) (lf 123152013983790) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 131948912345172) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 7231844334202947633172) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 136348368306254) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 119858847842394) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862875) (lf 8190993956846249820172) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195149) (lf 747680005542428694) (lf 3195149) (lf 3195149))) (node (node (lf 6509830169) (lf 94563234857004) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1080963973644058678) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 990868890009960460) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539277) (lf 936833390257602586) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1253521) (lf 918828890909671468) (lf 828753594928267302) (lf 1253521)) (node (lf 1062946280693907596) (lf 102266661453870) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 1008918473428697164) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919390896) (lf 855761998687207438) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161191059) (lf 1080963975053443126) (lf 1044949469739221052) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 981884786405228598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350227) (lf 9150593984532266614870) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905641107641) (lf 828743699323617300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6241394715) (lf 139646903238740) (lf 6241394715) (lf 6241394715)) (node (lf 4765294659) (lf 1117024661063794800) (lf 4765294659) (lf 4765294659)) (node (lf 6510321697) (lf 675616913946230796) (lf 6510321697) (lf 6510321697)) (node (lf 3473695) (lf 891795194289553430) (lf 3473695) (lf 3473695))) (node (node (lf 810742502000967812) (lf 1080962878159061036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621220008) (lf 8560226075896518934540) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3424599) (lf 8191291202118238208026) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11476885643) (lf 9060335662) (lf 891809487940714544) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 918836583665713198) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215052822) (lf 123151745450062) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007251) (lf 7969885230639977381902) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1035930175722176519) (lf 8191246189211708604484) (lf 1237015)) (node (lf 12416622761) (lf 1144016572014116922) (lf 12416622761) (lf 12416622761)) (node (lf 51133398294605) (lf 1035951066443448416) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089087) (lf 8560172037099036901396) (lf 2089087) (lf 2089087))) (node (node (lf 6241624077) (lf 1080983764853276679) (lf 6241624077) (lf 6241624077)) (node (lf 98531217785703672605851654) (lf 8855355989767643299894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 6789122472035066576908) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 8191327228716233981974) (lf 3457327) (lf 3457327))) (node (node (lf 1384489) (lf 837764095402262572) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 1116994970223018042) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 5682272792713718054926) (lf 1958059) (lf 1958059)) (node (lf 3318163) (lf 828750296393383968) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p31557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488a37ec4f70df51bce8d884f70df646c427b86fd0de62d1431a849d0c3a187c58889e116aa0f148fd51b18de62d14376849d23721fd4393884b2361487e1da806aa36318d424e917523622ba414d8320a413182430e861f162227845aa83c5045616242f851b9a372487a423c1e904e91bce46288c7227213dc2878511169e2cb458892090e361a0434686f316be2d5419083250b1218441b691b10bfe08cc42389e10e62022c3da880507da165420d85bb0cb544e689a832522720a8415191f2a2bb1be437d868122b9489639c804ca26b181411b82392269488e2818b10904317c420a8821108a1f0a910c7ef0f1f1ffc3c7521f8286135a90cc44d08f9485e2d585daa39f1cc43b851478d0e0c7a87cd217168a43e424e921909ee144c8e78b11165a1fcc1e287310f6a20145aa861106da0fac04589e10466187c8a3521d904617c290dc63b0e19486690b8b4521f2127437d86f923d62d542f985f90c2e187c33d868116222d7c4f0870d063e0f145b1862723f5485e87c92158a1e483c909c5f70df5483e28786f9240719fc27651b1868a46c45b151ef8d120a8415191ef09e9473e377851316222cb41e28782a26321243f950f9a26243e45a281430dde2d3c0de920d093a2cb422484d70fea1c9c3ad81b114da028458e51b1893a0d0c5368ae90c6a45d28b1c14b07aa458c90850f9a1f214445888b2d2362127446286f716aa19f4340868d0b1218441b692032422483c1199179064a074c27385990c0e20143988847239e0d145b151cf8c4612748ba91cf15d1483e5888b2d16aa0db45a781bd118a278404b808b241d484611c814b0649483e6c68dd706ee481e03180670389480e37b86810cf61274388831f06422d8c119920314d946c687c8b4f0be61bcc90491b116c543e65a7920d093a44c487c834516c61bec38d9206a41b2d3c2838b2ca2630cb4536833b06822ba45b1829b239e44c2905c0e10229482638d86f7240f185c5af44c98e4e1fd48dc84d6898b131403384c8a3630d14389449d893a2ce429b8b1c893b46c45b185170d760d143884497893a1a1424b45a38b16168a902c6bb0e19480e11c88c502921bec07d851109c60d0477c8097240337340bc90c8a3ff070417d8356903f1cc440f85f0a3fb022c6e651fb8c261624376834314da2ba411591f9a28a45d23fdc7fb227645d28fbc72d0ff547d642287f4a3e70f548f751f1810205248f7c3d3004110fe21f87f4a3db00740a747bb90561eea8f5c5130ead47a6307841f0782022c1f451e78d4e2ce23c1c44909fe1352397c72f0f05479614d91cea3c716848f0c77d102b20fc40a51df845e09ba8eec22b04f209ba8edc5ff0be6096a8ecc5ff063d450e8a185f0a3af0dec2d151d5902e20ac3f051d38be21fe48e8c82b1045473e2ff91cd86860c7a8e5c2910621472609f81b5814204140da51c7845e0a4418c51c5826204328e1c44708f5470628791bf88a613b28dec5110de946ee28886faa373112459651b789aa0fa48dac7f310921ed28d9c64d0c8e42728d8c53b163946be14d831e8eff20ac3bf51ad8152029c00a805f021d07d601f81f48e7320a439c45a5807e16940fb42bb805e08540e581dc85630ac434082baa35700fc10b81f4a353114c27751a781be037434551a5852a0c7a8d1c10d0d86043a8d0c29305c5467e1d5843ca33b1a1c3448494890f15d432f44838906121c345519b805a04d403545ad8b1a16b430351998396076a8cbc2b505621a5c11085daa32b00fc11881f6a32700fc10c806a81eb036c07a5191829a053c18e84eb0c0d463e06d813501e946361d58440a31701041d7806aa05f1924326902ea313163435c868aa30f024c04a862104b5024e01580928ecb210c3b25185869e0d4c83d5183807e085c0fd47ab90821eaa8c0c319036a1e4e3c988450eb545fe19a917d814206c28bdc3170cee136a8bcc23304c2096c1928073019202528bbc305060e01aa8bac6ed0d520cfc3835173877201aa8b8c833107e1e528b7c0d901f545b6376833916b2453438347298a160db4349808b0b12166440487290ee61ee412685ef07d545ae02f84c6a2d31ef42f8872d1049459e4248790887f1c9c42544398872018c21f5165883a0f041f451638d1213d2899d13309e945861198322849b1854126515f8c3e097a8aec5f9063d456e30e8514a2a30a5415c51498fe611241b687310fa611aa8a3c58906da1a4c1f58599010a074c13046fd86420c8c34085f90df9346e1e884f298df18741e886fd0cfe13ca3abc61d0df5060668d85272292346434a86f70bf2187c0c087310f22211c5298b590eae309a5acc6ed06720504194822d06291d5e376914716b20c7c1a18bc515961aa431a870683031a5437b861f14a6187463785f90df213dc3ab81bd0116060409f8141184e0c945acc29516b1060634a8183030245440768c2716b20a548acc3010569455e1d986e2a2ab051c18c51518d2a45428a9c105035d45461948a53229f187c37b514d9096452e4228792849b022c12651498e32346a8a3c341159545162f8884b22872114410514185220c5a89fc6ef028e0c5289ec849108d44ee3968850a27313cc3448324a26f022c0c1513589e644ce22c845b004144c635e87148827147c1e0837b0825175e117822d139117562ea80690bad) (ReplayFast.packedGroup 6 0x1bc418c43138de20c4a18bc6f1062d1c1e376870689b31bbc26c44dd8dde137226ac6ef09a9135e37784d689b71bbc26d45978b12165a2ccc5890b31471601e91c48e5700ec395522b8b1a48aa922c6192489468e01e91a28b4b085c2d25273842a07d2905c03d2415463e10a9198a2df00b48c740f5805a03d20fbc03f03ed07e601f81f883fb00fc0fe438f80820e3a1c9c04107250e36020838c871701041c5439180820e420fdc03f03f5076e01781da98df144463740978056025a04ac02b01290d9e2c7836681f700b407d40f7805a03da054c03b015116e62c685b8a1f300b48b7410f807a043a088c03d0221045601e8114822700f408940a78076029a052c03b01490266015809881f300b407c410d807a043207ec02d01f916de2c685b68b6b16342da45b38b1a16ca2d8c58d0b61076601781d883c300bc0f041dd805e07720efc02f03bd0dc6018837086eb00c41ba437380620dca1bbc03106ed1f1e3588ba50dd21b94250867f1732131c223847b0fc220ac3e3841907820f2c5bf8bad0a1a43e2938c34502a149be1a0853924bd49b62238b988e471c8c001407d817a01f2935ca79174a2f141c88b8d014e02841bd8e5aa4d30dec5c640a3a3c609d203ec39923ad01ee051807b00fa181a933c53f02a149962718150a4c7357474c81611e1d180e3018239046e1a2c930c45508ae008286dd0db201a158480750db8ace159486d513ba0ba41dc1618f488f931bb431984150e0e44ec3e4525f8c621a94383525d8782107420a46eb8d6a126433f86e68dd31ba433d86eaa4b7372c77b816d203549660ac816d1aed495e92b817102ea355a92bcf0902da379a760cec31be2103476052559b063af40bd901a9e5b00f401f82e89c7738ec796819b1f19494e285836d1df949467168dfd02c234fa927cf951e6a066c7214fd3801a003c0a74efd9dfa3f4c0b08dd4a49b162c31886ad24991e46424879116b149360f485a0a39f473c3c8524ba3c209ba924c6b12459491e91d8eaa8eeb20ac3ba5245805600c421984089afb3e1475c81611af9490e13b826ea48318e432e523f889a14ac26b523d90561f1a91dd2391b0205847c4523982b205b46b852378de208bc1978310a46b202441f8772a4670c041585231850e098a917c5ff0cbd478e3bf8796a2e345c433c42738c621ab40f491e304e51de64248778a45b18ec387425d805600bc32e85ff04b948ae31c85b2a4531ad425c86e2a44f0bf435b86e4901720ac405473790761cdc02651d7885a475c0265223825e01aa3a6c8410e9920c642288310cf1483e23b892c8e8b210c3a24437886e01aa3c4c83f0f1120ce41f88330cf1475640b87968f9b1aac23d91d50b3d1cfe3e688430e7d483609d80cd00d54826067806aa3f719641ae498b8fa611b24c4c989131601aa8f3c32f15911ce602687390fd9475e8eb87368fd71fac8ebc83b0f9d26764ce899f00d5054e09e806a82a3054c00a8150a3a30a2c144806aa3970474094847ca3930c543ae84dc8fbf0ba417080e1025e043a3afc6ef0522051c8aa84d70ebb1e6c3d087fc83671d7c20b85610ace11fc0d987df107e1d723afc7c50f8e20fc41587df0ebe11fc2b281b2a3631ae431e870e8e4f1abc3935165907e1f7a411c82315fa052c5b185f90be60d148a3d1470e1d451640187c89047187c4f0822d16aa162430e8b110c2e2d7c37886090be645148b28b630e261c3419686b90d7a2d6c5748625052246c45a283c50be2208c415879722a946c630b8b5f16aa45945b185f3228a1c3435c8b5b0b7a17549028b390d0a187c4f085f709da2cb42878b4f098a0ca425190e4a2cb451430e8b110c2e2d7c2fb871b169e45941e2920f1689459630b8b5f0c4e187c4f0822d16aa162430e8b110de218242f8882310561e5c3fc9165168a0ca48bd517d81a201aa8bdc6f1028a140c8bd51658c2e2d7c38d8b4f228a17dc90751458c3e27841168b550b121874588861716be1bc4304851723622d148b28b630c4e1c6c5a7853d16722c7419c86a7078245143835165a3622d1428b861f13c208b45aa85890c3a2c4430b8b5f0de218248be853f169e2c7420e83c10be2209440187c922c946c630e8b110a0646c28dcc7a10f3546c630e8b11078a145c30f89e1045a2d542c4861716be1bc4304917d0be2208c41587f9028e13628bec62b14d9459620a80a114d9205e4158816a1f314fc27647f38be247443cb47c18de20ccc8e547b78de2051c28e84d88e6321243e0472d8b16475a395c0c301491c9e08282c88dfb0dec2cf414b829629b2379c31f0d021bda332c6170ded132628486150116459224ec08b06da0faa0a5c3410c6a1bb487c849d0de613245a2872b0e4e1bf40a587610e5a214438386a7167214f4906414b827e199459c814b093a231c58e80a9014247240d88ae902ee0d0c72f472b8de613245a2813f068218d4376849d0eb6212c33291e70e0d1bf63db86fd0c3a185c30f8b1116be27848f48b1c8dfb1bcc2648b4521f2138c37d4665a1f2127429e8b4f163a06f48be44c98de604fc376849d0dfa132437e84d10de604fc1a086350dfe1bb487c849d0eb6212c38386650cda135c5aa87f30ff21cc439587b50fa6208c90486fb165a152424e851316222c741e2861106da02841f5846f02da06c237ec6fd0c3a)) (q (ReplayFast.packedGroup 6 0x2edc03e805f00ca2f145c6844114f2029c05084bf178e17745cc8bbf095616fc7488e8b0276159c72344bf80ca12fc94cc5d90dd14a5e0a1844d09ba20bc1e284f716fe4a5630e86f48e5701e4395529380f20292948c5f70de94a3e358870ca51b145c5c68b992517140493e5137837a44da944c595237b11ac84cc7d910190efe30e91bc80fb01f41df8b8d0dd62edc28b85310a6e14ec5d68ba51792481435d85fd25111bae2928b8c877f01f40628bc514f2106c84c8b8d077e2f2405086eb178e18c49428e5d0d9a175474a40c5818a029a944c45309da13d42bb9258a50f48f43fc52858d3e162c2a0853f174a2eb41bd844d082e1f148b2881508f61b2c37e5099a13201f2941c6cd225d426684c84408dd701f420d8bc514f21bac34a807d0dee18742219099819e03441ae46eb8dd62f241df8b8c90770f1426a43bf868220ec427923d0d4a18c405087c9082e0efc1e583c106f62eb45bf8ba50a7a114c3e3c50d09d91bae03e8a79178a1bac5c68ba50d561ac420d863101420dec20b87c5102a167c2dd86e90f8e15c42fe870c8f6f48f420a407d80fa426435d87b70a2e1c342fe8b8d0a6214945d691c1176d49be345926f09351ede03e90990d7629e45e28bbf0f6e416c84e8bc70b7e4a0c2a08b8d0142471c74a5283976e13ec93cc6f724d31a6457344fb8d7613ea84ec6950dc9416e11285d88f6f29e403e9099177e1aec5e287b70a821bac3868bc70baa17fc2df8b8d213a028474a80a7015202fc030801722be37ac0ed89f10486416a3dbca7900fa42645df8bc50c6249a45e385d50b7e49e45cc44fb8be61c3c1a28b6f0e1a18745bf8543171a2eb41e591810ff213ec3db5279976e2f1c25584cf224a44bc2ae8543225a2e345d680a124fa0d541969278a4d32edc53c807d21321aec5e286310d2a1b945cc85d924d24a062a18b8d175a028427c927d0ff248f492e8b7f24ff187437b527d889249ee1e584d4a4f31fe43fe923d0ec649745bf8511175a06f40a181b0a4ef0a14140806aa4df038c086526d88d61f543fb46eb8d76150425c91cb0dd60e34935c01d021949a65db806114f22e3405380a11d12159c0e28e44a1332f2484c925f8a762e3292cc499247303840865099a13201f290ec7350f0e09fa8e5c497092a115c08651bf8a7a46fa84cca7917920d045e2883b109647d4427923914f22f241a08bc51076213c40586b517321a5437b86e50c1218742dd8bbf16fe396e349820f86da165203ec07d041e42645e38e5b00fa4874107909923922f1c5d28bc514f218c48e590b5176e133425391250ace40d491fc0cd0389472e90e820f2132472a107d21d178a29e45e483411076213c42591f5041e48e68c08bc70e322edc8bdd17b0df5083e53c820f179148c62f986f6a43b46b45d24e5b8d9a2e9453c8bc511c60e445c6926b06f602840618e5aa3bb08bc18c50b5974a2f1429f8391171a2eb41bd844d216a1b3c3e651cb80fa47245e390bd0d9e132c89751c9844a17728e3c0c3014d46de115880880fb01f484c8bc7178a461c03e909907222e345e28ba506f62f1c5cc84cb094a175488d5099974a1a5435886e70dca42648d6c537171942662dd8bc514f212845d2863124da49a43e6407d978a2e9453c8631179214e41a0883b109e213440b916521322f1c8c08ba5178a162c03e91998dfa461e2df8bbea3032f1c4058bc50c1218745df8b7f0d1e16fc2ca836d1731426653c8bc9178a083e34a8341174a14e441d884f0dda18c42c586f70c12187430f8b7f13e208ac40483c11719040e08081030e461c9203ecba50a722f1435588dd0dee1a545cc85d5177e2f1c26584470b7e129438c90bb21321f34892820f239601f28bdc5130a1e2dfc5cc8bad0f070f143c141b38a4a06ca03ec03900f9455637891c8a2831bbc8db48578de2460203dc03b00f51f362c587cc90930f148bd475f86621d7a3efcf2d0fbd21160179198908700ac8c342738b1609ca37ec6ab0df91ca630a872890831bc48aa44138c5e104a41fc6ed24dd20ee376925e907305c492c483782de48e241ac61b246120be376923e905718ac8ee4829807a46b2408c32f238d1e0e3778782862b1bc418a45958b1216522cfc58b0b3d075e01381d686df00a41b7408d80460232083c035020d03c601280f083d700dc0f541ed806e07b20f7c03703dd201e378914086ff00e41bf438180720e021bec03906f90e0e01c83828b43162c2d04803908a201a39ec8490e791f6e42488108fa321243ed47a790521e9a3b3c8290ecd1ec641487d08f5f20a43d8476d90761db23d0c83b0f5d1e363d0878c8eef1e843bb47638f421d8a3f1c8030fc51f6640187d88f7b200c3de476190061d823acc8030eb12026415921c8fab20fc3ea47a9907e20223cfc79f0f511fc63cf87f0903b1e7c42b47b38f3e1eca3ffc7ff10391e1e3ff87868edf1ffc3b747698ffe1da2001c84300051e9642187a48e472104391476b90821daa33cc8390cf1209e41b8678904b20d433c473d905e19e22f8c8270be11cee41285f0809b1cf402647358e760132399c73500991c96399804c80071c94001527586da184434983eb010a09840e985988f371e6c3d088530e0d1fd62998339028e0c4c33b86ed062a17bc33785e90e0e212c42287f509b90c4637883108633) (ReplayFast.packedGroup 6 0x2eb428b8bbf10aa2dfc5cc88dd8d1e113425287c490ab144c94a483f80fa167c2a68bad107e12f22e7c4c10b9e1b8a41fc6b9174a11345c68bbf1732145c349928b0ff2202c41f86e30b76104c37a8513041e2dfa41fc6930a2e12842b586f50c3a3ed45bf459f897a15045e48bad171a145c3c3859f178d1e1e319869d2235167e34a859e84fb082413e459f897a01f425c86bf0f0e1b9a25ec07d0a9246c45db8bad097a2e3227dc21b03e912f628b834514f22dbc31b80a1045e2efc2c4927907961bbc304861d0e762dfc8a2925c88271a4c2cf410181c2468a03ec4bd0826040403e8067171a13ec29b853b174a2f2422984b7240a1aec2fe88dc89f72f145c6810100fa20fc5d2837b10aa2f1c5c6806314f2029c0508e83075a13ea42ac4bd10aa104a41fc4bd0826040403e806708a612dc28784ed0afe17dc1d586f70cf6472a25ecbad178a2e3429884bd178e237c41f8ba491bf2f145c684bd178e1a7c298862f11be446c5e448df882601f425b8b8d0202019c03186bb14f2029c8e580a109f70ebc74786cb1d2912f61e58531178a18bc25e8ba50d560dec22684fb17921a5494b87f90fee47dc91e916510a2106424081a70e0d104e2098bc7171a2edc375810100fa01a40318bc514f2029c0fd80a11732393c2558e8f075a0eec741859d1d29237624c923909e9104e2098bad178a2e345db86eb020201f425e8ba506f61a541df8b7f0872107488a8b99075a128c89144bd820201f403386b5097a472c1d7879f8d2a1b8a209c413176d01361b7879f0099104e5c686eb08263d545d2441387962f1431786eb020201f403386b5097a2e648e584f906f249f420987f8907f0dec31786ab0b1613548cc459f8c1218742ca836d16fd04065e281011792167c5e38719176e145c5e486a50c5a2e645c68e851d2214f45d6459f820201f42cf88dd00fa04045e28bc90c5a1a942cf8b8d0a2e14f488d8bac8b3f01a4033806311be152c2a484bd0d6a114c34a86f70dc617d48c5926e8203145c5e281010a8214fc5d28bad171a1aac41f844d079618bc1bd8bc709aa167c365847b0fc2104e91e92850831040608084131cfd42e68fb88269cff2edc5e38ba5094e145c5e28b8d0c5e0dec73f8b988827040435884129eab1a545cc844d0946238637b8bbf0c3a1a4c5bf87c586da3d52209cbc5174a1aac5db85170b162e342a2862f06f61a541df8b7f083a104c3e29165102a1bf42dd86e3173212848e14101976e2e645c68a79178a18bc28b9269250101f603e90b9103244bc0808bc522222e948d68bc500fa040489790b9103244445d28bc7171a0e441bd911f0d96238488c5111a22245ec92f8bc8a2f748142fe8b8d0a6247045d65111978e2e648f58b7f177e0ddc2df836d222144be080807d178a42e440c8bb70dd62f1c5db8bbf173216fc255912f027a133a41fc5170a7e2eb427d8b8c9033089c2ee44fb8c5e162c355837b09aa1bf42dd844d0d621a5437184a108f62e643ee91f5251513561e5844d102620648fa91450fc6137420c819b0901040627d926d174a040426a8bc914f22f1428b883f109e212c8c091f522f53a165e4862d174a145c5c6837b1732129473fc447230e1f3226ac101178e01f427d926d174a2f1429f8bad171a0e44226837b11c23a142ee84d500be39fa742c061044e39fe5c68a79014e028473f86cb1d0913565c68bc511c6237c03581c309aa4a160508a7889ab2e34317853f175a0f2c28b92850832106c3e1858723ea13dc26a528d88f64a0e8b287f691c304f42654101978a13ec03e926d174a237c47191770156040446ec54d10ab1a54390c50f0df1040636286ab0a9e145c2c588dd11c21bfc29f8721175a2e3453c8855089a0f2c317837b014210643e29165102a11ec24086fd0b460e9c08082070e6d49b628b8bc50a8214f45c68bc9175a18bc352911b9d222e6285ec13501f13a4694591f710a21c1c1a08a788f370ce43cd87f489f701f427d813d00be019418385dd176e2f1c5c68bc517322efc53c80a7095616fc0508e9089f72edc5e28b8d09f62e941c885450a960dec85e8bc7099a129c5df85d50b7e446a85ecbc5171a2e943178bb70b161ac434a83bf16fe107420987c5102a1bf42dd84c70dc502a603c80a889f72e345db807d178a42e45e38a79014213ec34c8b99099e0c245df85d5095601842df80a71d2113ee5db8bc70e322f2427d86f6a17301f43c3c30115cd09f639a878704f942d62df820f8c22083a859c6cf0d9642f2800d28321713ed67da8f5589fe49b43c144bf909647d43c1407d9eaa12fc03e9001171a017c29885370a762eb45d28bc908a612ec35d9205093217f409684ed0b0a143421e500180fa019425f8f55253a17745e3805f25353d5625f807d00ca4a7c5e385dd178a1a7c28b858b171a18bc9468ba507223d545e481c125421c1c427881723313d565e28ba506f618bc34f85170a7e42d45d686cb0d9a11341e5847b21661f8409d8131247a40047aa818f08314a3634f85170a8214f45e48bad03824a84383884b23ea4a32950c32d06ad4a7e25f807d253b130c94cc06525313ed61b68bbe9cfb3ed43668fe6897f01f425f8a79174a2edc02f8bc5171a0e4422080a706f6028473e85670ac238f409d8e7ea53729e45c680a7014239743668e94897f))) (q (q (ReplayFast.packedGroup 6 0x180e0d692cb0a2631646578e7f19f61bb4646863307824b6c42792cd0c054b6e62c8cf306da1844349858909ee202c3dd88090b320fac11f92d9a59a453c51e52cb835a39fc67d8ced25961a548ad86f6a5af2ae496ac3410c6a1c1a969c19b1c714b4634c82950dee4b3e2fc8324a58b0d1496252cd8d322d0a965c71919f14b2614d834306414b1e223847ca58b0c841918687258717fc38752c18c224a9a95ec3c507d54ade9598ca30956338a959c4a70946332a39fc73f01194a7e070810ea4d308ac13851f197da10745ed51cd8bfe0c9a742c22f227d23762b083e4907f128441f41ad835a237427b92690ade144c74287f90fee1eec3ea92bd0ffa46e43fb87d50ff21eec40584d102a24adc8f8807d25824acc8a78695165647345878b53253e2d7c308836d0d961652960c69905e60a4c8a7835d056a0acc10e81db051a006c95fc05f01ed4ade5fe8bdb184211241e292b6a57b13440a88ccd18ee11241e28d15256f1a4c308836d08de0fac042817924754ace5ac89dea53f112458787c516a549a626885150c3a4ac426885150c3a1bdc34a90b996c230de5a6871916bd237627b929f0ade144c85c87f923ee1eec42892b3186e49a495886f70d2a2cac59b8b0f16a623745af52698bf2182430f8f5500fa45d42f38635153a2abc563849d138d47369348b2a9eab0a6c8e64c37a56647dc42887f90efe1eec2688c370c061a0434c8f5506864ada7aac6eb063e0d6411482771eaa2c3c30a808b07d62cac1b68b528c07180c95bcaa500f94ace3fb87d50ff2202c6668d1518ee1124349861106da11bc2cc80ed03a62d84957c69922a14a7e26885488c070a6c1a186c31e5a0c8418f82390c06001c0a752698d262d4a85cc143253d3ed633787069eab29649348341138d06d617e8356835b06b473f81b51d0b13dc95941b59cfe1bbc27b87fd237206d41988291028e2044420822d0dde271c30f86f70d1a1a547aa90b9155d06d63fe87630fee459473f8bed1d0a15040a18c05223e0414357848106f6309c8d8832d03693a1673f84f718322a3c19d8143037a3ed273fc3451cfe3a1437b41ad80fa1af41a3870f0be64abc26881ad028e4ac495b856b0a82054495d8b2b166e2d7c53584a5066a3f2a95dc2fd0d2a1b9a95bd2b109ee4acc3fe8763028e4ada95cc69f10654ade58d8b4d14d606f48bf52b18d321bda0d6c4f70d7a0d1c38792b30ffa1d8c3fb87f9247a188c8d886ef17fa2a3c6138bed0892162c1e580a12562150460c8143037a06b407f92b7185a1a4434f8833051e2bec17982e2a56f1a5417e922705c60b9c10d829d853a07da95ac335045e2102958cbed180a2a3c9588c26a5674a7c0a38bfd24fa2fb2957c07d06921af438785ff255d4ac6050837b08314abe8d7807ca55b050c955c44909ad4aa6587914716354a9e1b68598a54b2c3c20e8b1aa5470a5430191a4a5430f2c31b8418a53f135c26c8449079632028f8c291066247c294ec7110e261a1c8ec529b8d7e1a2a85cc44921714a5e35887109eab19b43518acf1eaa30b294ac6ad0d463462945c6b30b712b2e31a8acaa50b1acc92f52818d521a8c68e4aa5a2ea49e431a8aa4a4f318cc8ba447d820a129423e526f85222bea0dacbed180a06d4547526d8d5e1a8c6715269938e09c450e525f8d2e0c04373525d825604328f8c7fd23ee46e442888410bd245d28e0c1470ebe135c2f487fa8bcb1aa43fb91f7106621442f29174a36f0a5419051ad866230ba8ccc637236d461e11c8322986f0f2c1e28c3684e3028431b8270a173051c14890b8a303061c0c58f68a2f70a44393515980d201942675147814218dc92e459f8b3e11f28a1c75d09b142e63af84d70bda42e2897c69722b1447e2268449194510561e580a10c6e10527dacfb517d9446e1488312a22304c4089510d86760cc45474fb58796028426c81b10ec61ff27aac22f0ebd3a46030806503893a162f985f9228d39fe33d868123b21c3a72dc05f0885393e0a08312978b0a5415a4b8d8d160a848f848e19efe063c74748df825a04323e3c22d06291bae119831e8b9f0a5434544bd84664692209c075012501f603e84bd0f9e2f2492f84130cfe1bac03e84bd0b9e2eb4287921309d91e1e1e887c68b9f1f3c5e48695178e1e1c5c6441380fa12f43e78bc924be1bac2e78bc708261c845d6441390aa2dfc2098b988e63140c26c441388921e0c3fc880b0dee23845df86cb0825173e375885516fe01f425e86b30b9e1cc45d6850f177e0ddc5cc836d0a164432398cb8d17321acc42a8b7f251611243fc880b0e621b8c25088e083071d640c1473191be18445df46eb80fa12f45c68bb70f9e2f245cc86330e322f1c34a86eb24fe2dfc3988bbe8f9f1ae431e870c8f431e843e74ba59016165223dc37908f5237e2dd8e5b177d20fe2dd86e28f8747dc26b44bd8f862f2425e883f178e1c645db850f24d21be241fc4bd0d2a1c8434a84bd077e2dfc5c687c3179218cc28b8bb7177e2e64398c611083a0f04282836d07ca1ed4398928524b91f8e0e781d88f8749a425e853f176e01f48d88b8d0a2e0efc5bf83c1068a29e45b7863701421bdc11786f124ba2efc30487c30b12450a3ebc61109461a4c223850506da11ac1f287bb0fad12f693484bc8b3f1f8c41344bd907e2f1c2cf8ba5097a) (ReplayFast.packedGroup 6 0x4ec483e869701b2211411e85ab20fe3b5c0708fa307761cfc9f3c1591fe94f8e06c8ed727bf03840ac8fa2a6170c2436c82db8dbe4c62084c1ff01b2124c158801b01c60ad40ed823d003a4f8c84493b120fa41dc102905d0d2e3b5c0708fa302120b6c83d930b03163fd2985c20520ba485c83f81ff27be1cfe007800700d6177c9d680c1019e18fc6ce8e512102103439f4493892607fc695930b05a61b049a4d05d27ba0804820530b825e124c0728d2b26924174100930b20814d260ff9348a7cb031c04953e389260394695820d040e084c820905d20ee0b4c097930b854e1afc089449383fe006c2499089040e084c82e939520ed124e06c8ed70096011c0ff80d5002a34ac24993190d2e4c2c2ed53e1814a3942249c0d91dae03847d180e303fe003c003867b056a04bc9ef806b09263fd4060918527a706847284493825e06349e98493210d4f7e025804701aa0054985c063075e0ee41dd83b520fe4204841907d08ca03c43a387a726160f641ef80951b394f76072801b054e07729edc1f920b94f660c781891e9203847d153d788ca0dc483e436186c20ea41b8439987320df29eac22700d54f4e0c3818b1e924b8483d53d1840a0bba9e7c18f017f4bbc728407180e202fc04a43f787ee02529e6c0d9021d4f2e1db857d09994f26102820120ee0aa482053c780e6210a9e2c0db27494f0e003800f00d54f06002800d00d54efe8d380f6854f0aac153868aa77b017c03184cea7774c649d453b9876e4ede242838a809b00e41af804ca76b089c2ed53b380ea01dc30353af89124eba910c4b524420bc29d8c3b506e54d8610a9360811b0d7c2ce837e80db01b41ef808ca75f04c494f53ad8056031c035473f873a02cc1ef806d0e7e10aa1b2c36506e91e8e1ca80630f464c2c1ec8094a75715bc0e253a98262122408753a7891e0394087439381c247121c8c3910726018c00c80a4a74b04dc07b516b80c645aa8b9c0d122e54e8e014839f24494e861569376906f20dc6a0815d1a954e7e34c81dca73b187c9cdc67d0ded4e6612d8261019202529cbc5971007200c4094cbd8b8232f2638c5bd18e14e5616981f8a72700bc0158260a7230ecc1b9538f8256036407b47a186be1e829c6c3f90129348601280291a414e2e006804f01294e2609e83ad099d4e1e4048797062d4e16658814517fd4e0e09980fc8eb31d643cc4cc7998216f466347a188e61e829c0c0db01f516462c89370a6ff16fc2e08d00a6fb005404a537b8bde136a944c61106da4a222c7c58f06e532662c98c988fff1ffc39a53798506089c32e5377826a03f29bac84b22960c4a9b9c0cb08754dc610f81dc8787085c0fb43698c220da41e183eaa6df0ee432c936d81a2110290bc3af242d1ce639c84aea6d70bbc91084b08f430e8c2a9840b06fa1e8421453698f5e1fb290bc21b242d4d9e1b08372a6cb1e9c3f653638b5e07e29b0c1cb03b14d7e136905c9b2f0a6c36082e28543365c1628d5e846f0a8411b831e89f716e427d85b0952b109c2118a94a07b18841304f3ba09e40f41628f3aa63f1a3c98f535d819e03441ac50539b82414c1219086a6b7030494953598cae194c30351ef8d1247ba9abc605046e08e489952a38d7e4a8a9aac695229d172631c85c90cb54d4e30b92b0a6a30a3c4194663a3a2198633185f30cc14d3e30c84330cb51bf62c586fca69b1a543325135825a043a274c68909be13a489a8326a6971aec3885349803607d29a3c695077d47be27a83d523dd4d162298494a68701cc19151a98a7a46a29a0c1f705c11e1e29e8786a67f0a648d382b8a67b0f9420d865aa67718ec90253398d9611aa99bc5410f9d4aee35b92baa66b202c3fc53338b2a0f94998c7bd1019455e1bb83b522ad4cbe29f870ca65b08840f0532b876a0dda994c37b0f994c9e149868aa64b18749585153867e454a991c68705654c8614a9151056604d407b531f8b86165298ec5bd0b2906060c08d06a637038c07286d58db61b54345531981ca038c34553178182029206bc46501ae03c2945c5f30bfa100a204c5d92516177a200c4090bee100298ac3fd07e6181a989c2a1046e0c92988c13301ed4c3e162859d03d94c3601180b70e491ece1d785ab07191d563d98754a61711941af836e8e2b18f438a53098bba4c1e03284cca60b034422153038be617f42024a21a60612ac2538a20a60728ac2518a36a60304ec26652ff8d7a1c42173c61f0d321bd216fc2e70d0e0b7a97ec22707761b842ef52fb824a035c23b8106a5f30a7c14c8308a5ef039c34542af8442006c8d382af03b94bd606d80f6a0133af40bc9008a5e701cc04a52f180fe053a977c071017e0292976c07501960252975c21d03b94ba610f81daa43f00c490f52e78dde1bb467e52e5816202bc7fb52e3817602cc719509187460e7484852e1859e044a96fc1c703ad2a961b983fe835b06b42718e7f0a1e144455252dd826e03f2552d2d1259201f45b08aa516994b6e09d84c72553018c0e24aa5954a213c91e92a8a5af453c119868106494b361518324a5534aa453552cb818e0262646c12d0225180e06080a680f301e40a741ad835a4b2c73f8cfb0c0632bc66a84470d4e33cc37692d70a263164657836d0c221a4c2c484f7109e213440587d510661664237828f03a603b45a192cd0571)) (q (ReplayFast.packedGroup 6 0x1eac1cc8109881a4f82026c025008a00540708fa302c2367497780951ca20f64026406d9dae00940228015001e01b47a480e11f4604240fc8ff5025a0814156816102ca367484293ad018e4bbc04a83f909260ebc72883d9210241f483f804d81660132156c12d003a34ac9d8907d08ca119c841908526360eec153c579099d081669581250246420c83b93dd091a0b5a0fcced700da07be9ef8f48817f02fc6ce410980da3d2400e8395040a41fc16a907d073e420c245838a80db00740fc907f075e0b5483e806d073e0e7484190812772421c084809d8276033c9e1406d83f241fc16a907d075e3b5c08c8035004a0114007801b013a0a9c02f80ab0e6e1d040f78ff5275a033c0608d9d21023944036823d03b50a9e003918b02763fd40f7c3af003a064c9db9086813b420c0fc907f05aa41f41d78ed7023200d407f8025008a006c0ee829901ae1d0c3a3876b244a02ac1539197056a166c2d5867f20ba44ec07581ef013a1eba153c0070156462c00d81dd075e007469583030bb6169c1538457071507e676b801d040a07e484182010fd10aae05b908084030464012835f01ae027e23b8035008a00543a187470f5648941be80ab013e4f820fcc20503f20af407f801b1a560774100821383ea44ea102c39705aa41f20fcc01b03ba0a6476b81f921060b5483e835f0776046406a801b1a56076c10082b5232e1a5c2cd85df0c3618e4102847108f2131484385710cbd081608387550701080614c83bb002a003c003801b0dc20b5c15585db24c24a6a0fcc01d0fd24bec3a787450232035a023c119006a011400a83b9076a420483e930d0f463672022c04720ee084c844820b2082081482e80451e9207fc00d8d2b0402036c1578fa30b5207e416e819d20f50aa60cd8e508403011c83b820b2082006c0ff820103b9081e09d93ac8403011c06fc29900971a6415a4047808a3d240ff801d1a560aa483f820705320bd40258ed701be4ec483e8047210604f437082d70776120c26793c3210e070c084c1931fe9037e103810903fe006c155904104021eca025c2f5040e0a6408481ff003634ac06f82ad27921a2c82e85a903f1011e23b804b008e035c23287430e8e1d2c3d587a70fe212bc25886c50f490bd6084801b05e90e3e00a8092840f04240ff801b040e4c2c154907f021207fc98b838f21054cfe9b284ae871f01147a481ff0036007469581dd2082080482e81f90b3616a48d38ed7071e1fa298bc13d0dc20c221c7c35f009611dc1c087ad0e8a0e3a985c109008a3d240ff801b05ea1b74184813502723b5c97cc73f1fe90bd60ff8206855307fc084801b0552081e84482070f650aa615486c5008a3d240258047003a34ac36b83af0dba1b848d390831dae4ec483e846501ae1d2c3f882f5096116be2d581f885eb0074238838a85530aa498b8ed7021201147a481ff000e4c2c7fa8139230a4be417a905d040e42248c580c1034e394217ac0451e9207fc00d8d2b03f216bc17a5317821207fc00d8d2b026a469c18493c926c64172985c0450e7e3d22154c109008a07fc33f868105520c2402f8135027203ac3d88ff4908b00741c547b383ea41723d8d3d90f5f4a4c728473f82da4f3c6ce42a98cfe19ec69582a720820804106905d242e4222084c01d02124104100820d20ba42243d9907f02124104100905d041a422415e80451e92012c02381ff01aa006c00e82a907760b5c23881070ea20dcc3d7873f20f90aa683f82a921051e9602581ff06be0df41c0836f0b3610742ed83b921010aa606a80451e920af40238477020e1d3c3a281092082083484482a905aa41f43d2838f808e035a16ac01d27610aa608490410402417416a820d211201147a48047003a34ac99f82ad1089042615e80451e92011c06a801d02121b0416a86c320ba081c84482d721060e3c83f8477020e1d3c3a287b10552211676b80d70fd34ec483e47b183fe006c0ee47a5a6ee3b5a1c7c3af071d1cfe1af83810b3607da084c1092112081c82e82cd20f601147a480150322069c7fa93171ca1124e0b08d9d018e0bde1fd8094821307fc00d810903b90bd634580e9033a3e8a16bc13d0dc20b5a084cd2b055e3b5c15e801d054e0bdc17a8457276241f4084908305af0eec2654109808a3d24023801d01ae1d0c3a692fb20fe0ebc1c5404583fe34ac022810920ee0b4c16b93488213011408482050416417415d9040808b036476b80e11f461cfc83b812f0926011483e93e7230a1e9406093d28f4b07fc007801b243e422410681dd208110be007800707624822022cd2b03fe1cfc83b812f09264c2c84183090d8a036476b804b008e11940228845096101163d2907f0e7e41dc249812f03fe4f8c7fa80d91dae34ac985908301c23e8c0258045002a003c00387ed0f6205846ce80c7275a02548c583ab07b2422484086470ac210ba3d2c73f20ee04bc24981ff27c63fd406c8ed71a564c2c841846506121b140708fa30096011c00a835f108a12c43f487a502c20dbc6ce93eb87b24fa606380948e7f036476b80e11f461cfc09693e68e7f084c84481ff0036081482e81f90b5641fc00e93b120fa0d7c2cd80d91dae012c02380d50e7e420c23280f10e861eac1c0884588e2044a39fc01d0416410410990891a5607fc00d820520ba07e42d493190576) (ReplayFast.packedGroup 6 0x35c3a9876f03da4c3c2cd838d20fd035e06a81070232067476b80db1f4502360558ff52102023408c811d1dae41dc06d8fa3033a4612046c08d01ae3b5a078c2510c0d035e06d80871f450236177802501563fd401a804300ca018402280d5002a023406b821b014a422472883a5035248948438747275603c484284631d2215cc841408d8ea20094022808d244a07e483e40d7a0ba02ac7fa80ff01aa035c08341f9803a0e949d89088817f4b7c11e8092810f010c03080868177010c03082ac8157010c03081870f623e8a046c029073a4892021c04301b603647d18f49011a061c7fa409f875a01aa046c043026602349e180db1f4603647a480c10551023602180d91e92018c06d8fa3010f00540cd93e0808f42142bd81c48087005476b808701c23e8c05d808d2106010c232907d08c6124c84240438156021c0708fa3008e42240469083074e010c76b8025008a03540b08d9d25de3944019809e8177021c07080b59f464f9c76b40ab810e02348418ed7003a02fc232846320fa42140558ff5017602d48408d9d076207e2055c0ab002a04b421782f704c502fe0438ed7040a02fc1779080817f019c103907f010e03847d180472112023484183a700863b5c022801500360ec483e835f02c236743d187ab05aa0e042ce80bf20ba0af416990770da24daa16aced7011a420c04380e11f46081c83f81611b3a02ac239908725de39440578ff5055715d40e2426385563672103c08701c23e8c76b8161040a367497783ab05b908061fa908481af44ec1629184817f166c2ce93da810f3d2401a80472112023484183a700863b5c012804501aa006c05f907f08ee021c7fa820120fa035c05580c1019e1c9472890810f561d342068383020e167415e87b284030234841804721120e9c1008ed681af3b5c00a801d01ae42041d883f71b3a05ec131908481af011c844808d2106010c76b801501ae019c1038d9d05ee0c0c8424207808e42240469083006a0e9c021804501aa006c16a930c81af00d41d38025008a00541768463210a0bdc6ce80b7244a1fb40e2854f0d9612ca043d08921060e9c00a816d02e2081c0438d9d210a0ef403182f6817f3d2405f83ab0752420483e82ef011a420c76b8035008e42241d38043004a0114912874701ad0bb601a802505da0bd47fa42ed81760bb217ac035004a0bbc39c854f03890bbe05b82f4817f3d2401a80472112023484183a700863b5c4228471010e3fd405f82ef210d021e0128045002a00740ac816d02e2081c7d18d9d210a420404381f905db158c39c40bf908a11c47a48ed7060642141768fa302c2066c05f42ed9e920e5483d81a705d90e5693284e30ade0dfe1a285488607011c844808d21060e9c0218ed701aa003c00d846302f636749d6813920ee1b4425887e705ab1d3408382bd03ea0b52177c193033e06a47fa8fa305db4d6c72842dda10202cc7284213827a0d72103c16d02e2367484281ef81964e32046ced7011a3fd40f7873f1dad0236021804721123b5c0128045001e001c00d813b011a42041d282071e9200d416e90870ae60bb403580ab01821cd4728878f034e461483b86cd05de0af410942ed82764aa216ec2dd20fe081c7a48035008e42240469081074a04ec0218ed7004a011423c840b05da0ecc83e835f06fa1eac392930d05eb02cc05f42ed801e001c03580c10352394216ec2071e9204ec0078007075a01ac0608e5105ba06a484342dd875a04ec2428573098d081e76b811781c23e8c04e80e11f4604ec0638165210a15e40e240439dae04647a480e11f46010c04ec1611b3902361db809c80931b6410340439dae04647a4812320ee049484181211fea010c0248117008e422400a800f0036031c9d683ad07660edc83f907d210204249f5808d0f561f2c323842a811b0d7c046837f20ba166c9ca42d5825a04e489d42ad802a0292103c48d099501b62bc813b099d011e76b8d2b00da0ab41038d9d02c205ec7d1908501c203a40738f49008e0b54841857902761b5426742d5808e007423282af86e641f2103c015001e031c04a820721061194231907d07f64212103c3bb040d0ab67fa815902da3e8c6ce80e1279e3d22153c0cb07f24bb442141f988ca4f5c1fd907c80db3b5c0fc82051e9201b497c4087815602ec97983f9210101b676b81f9040a3d2403690411a560ab47d180e901ce0abc6ce817b210a021c9e182d521061b5415342d5819e42040558119006a009402280d50746027e912874701e1021e76b806d03f208147a482af1b3a05ec8428119006a4104012804501aa006c09d8139210641dc07887470e921d9c3c7808703ae4b7c000905d013e41fc2d79217057a1b14176409f8736027a043c045003a021c91293a3074641f4840826387ea0dc212cc2590bf2098a157c1192082011406a8015001e006c9d680c7012604ec421823d210603c43a187470e9a1d9c96f905d03ea465415e85ab25f641fa156c2051e9204640228015001e05840b28d9d210a4eb40638093012a0fe4249813b047a0f64840907d2106424406b87470ece1e9c0eb800106dd081600780e11f4605640b08ff51b3a04b49d641f980c60e541d783b907760ed483f9081210641f40928047009a3d22023c3bb21060ed483e83af20fe0d7c1dc9081072a018c00a8477008e)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe476d81591f5144660208389004142ce10c81f6a1231404252912ca10f474c26d507f819601ba83bc131021d4106285850118b940f627d85fd06cd400615a938f23413a3e8ce91c5093d39760fb82de9c13183c1254d2b8c5e168e1bd84d50b453366377844910610c9e9ab91ef064d32f668f88111a4917c61e285f1101246e43fc884899131a648a792d10ec21fc2422c7870d620cb438683150a2e450a408c073012d1fc614a87f101b6454497482b48fe30a5499081db00ca087c07b82b48fdb0a1c3f4c61b0cbd1f9e3bf878a8f9b19ec991412b89a6044c09582b48f8b0a440a3844d22e2446a3d9c69d0d522e6a3d8c2770cc11ebe344829923e613d23d6c76126251d060f4924b0e811e9e11786310f4d1eae30b922d0cf61bda3d3c6f1270d1e9611385de8f472ff40a28cae8f37185c30f8a288f0f1ac4387476f8b7e49323b5c233235d02ae31a853b014202ac383476988a61e1a3b3c621207a4bac12f4761802e006c0a747558df61be42f9867b0e1d1d4e308860b188d1d468a7867b0c3e18ec90d82870ada197a3a7c6ed0c6a08bc19b88090f2e1fe418c867709b51d3600b823127311d2e04b807526851d2630f82330de51d1e59183c516051d1630585bd272e1d0221bc435086d1d0e2998cae8e8316f492642eb84ee0bac1aa473f8b8632f2081c035020508d61cf823489ab14c426a447d8d5e11f22f2c6ed0bc91cd628491368e4b0f148a040d58a72035238ac3bb26111bf635792c68dbf14cc8e046d98a661e6a368c6930f891a5e859900088b70a4422d44598c7a1162128c03d04a108061798200811b0f4c04646598c364de20d6c517035916be29291468b570ecc26542638772098a2d4c22103b9169e09d93ca8b4b04ac9e6459d8c164c7a2c7c62f0df9158e05992e48aa702f497144d3825e4b82259c53b24f112c6378881087530ea49b344938766163a246c6b90e29122e0e59272890b00bc8c7445b845a0ccc18844598d7213ea217c18f03263972215c79923ee136a20ac53108290fde358921a87eb1a648a743998a5e13621cbc75d062d0e5621f87068707199465b43818d8216e20a9c22302a50df610e81d886df08942ef4303874602f439242f78196026217ac3b709950bbe239855305de4da425742ef88e6102c1be41f3807e00840f9810c85db12e424b42dd819201ba16dc0170b4a4eca16ac0cf03890b4e06583f925e50abe09d81c48557065c70442a98d6a127a153c22522e501fe040807f0c0d098e32c91c884a304b49044235a67e0dba103c6bb2459030e061807a840b0f041f2420185260aca0fcc69510a907b633f86850dcd045e1d5838c82130424644853119b1042629b852d1921041e2c58625103d03a637c86fb0d2a1a6441140e59d1e11dc74140d5a2a61d8c4299174808b01141ff40bf85360d0c37540bb88b613b2055c0ab036102be305931c815b114c2a184ec81571d84428409d85e64682046c019003a11640a684f2810f1a041714083818e01be0398092809308d404140479d1e448c2069118808b1884049840080870dec2de87cc80070dec2df87cc800334ac021806900ca021c7a480e101ca3e8c00084710006420c265931b2112011c03780450092421c2be85792102198484284ef0c8e134c657406f8006420c0008471008601360348065098d01261ae800108e2010c03480650006420c26580871e9234ac02482da808f010c032800108e201a40019083098e021c7a480d91dae03847d1801d06e641f423390850af24f9a001c001000641fc2399087008b021c7a480d91dae03847d1804302b205947fa90850ade3a42001c00108e202aa000c00120fe021c7a480e11f46000c2489087017603a2001c01d008601a40468001808601a400e8001072e0aba000c107010e3d2406c8ed701c23e8c0218061002a000482e821502b205940b08ff5210a367424982a720fa42040268465022e420a000c04300c200549f0804300c20054000810908224204843820127b23fd2000c0871e9200e408380d91dae0094022800300020df43d58725015e02cc7fa9081010e3d2406c8ed701c23e8c021806500c2059402340038072041c0438f4901b23b5c01280e11f46010c0308045002a000c1c1837d0b3a0d7c844907d0442410403787350ed202fc04e406f8086018400a80b3015a07b2001c0871e9203847d1806f0072041c06c8ed7004a010c030804501aa00543d687ab00061c941af80b3015a41f40f6d08107ee3672083c0871e92036476b80e11f46010c032806100d2005469581250246420c83b804926321b7c2658489210e0294074c1a31ca102ae021801d00d20e2a043c043003a01a40438471071603a404384710156420c83f8479210e010c0348065098e15cc1ae40e9810e11c4021806900ca02ac84184cb00c2003c003917681af03a497b40ab810e11c40218069003a11dc046c38b20fd021e0558ff5010e035c83b408783da420c08f808d01563fd407f8043008a03541758205020e021c89d8e911f46086c2a780db21123b5c1d386d103f24882102c7530f1e07b4841811f008a1b3c17842018086019403082aa83f3010c034801d08ca118c9eb820120f907b60558ff5011a15f47488042823b1b1426740d7a30a010c10c905d043e41040e38227211201a4022801d058a) (ReplayFast.packedGroup 6 0xb9c38b839127b62d4436182930d320bcc9fb82b505664e749c7848505c947968f2861f25622d229edc6c3068e4f6a9f1c07327d112f61a184bca3cb2d2417382930d320bcc15a82b3271e121416f83470e2e34121c8c391167946ee9bb938306ad0e461fa82e7167a0a4c34c82f3056a0acc9c7848505ca1af49f142e78d2250ac1c8869d285a0b9c8dd861f017e3064a0d82870a222f5454492a7100a44f496a853b17cd46ee173942f2376185c9588af513b22c248f2834306da022c1d8938d14ce0d046e2542f85ce42648ddcc19068612f45a650998c2e46ea173c691285e50c45a6939d05261a6417982e704024fdc15a84f70a22074c66e80ed18c64b04223836d213150c630f86ed0b121a44143941b256214445848a670c224a9c1178805103e2c62a17d42f148a0ca45a682930d320bcc15981d30e520efc631542fa85e506a9bac63302820ce429d93750e0d50be30b92b1285e0ca44ec542f8a2213dc30b92b10d222764584822d0f621e5c5ac47b181160db4309880b0f761dd410783ed249616ec20d87b0a85b33b430b92b116790e46a168391285e343c73f8c18872350bc1c88d0ea85f500c30b92b116a106160a08b590eb206129bcd3790f2d0e461a38390a85b33c4a018ceca85734043328699169150a603f814c93171a4422384a50e7a262aa13c533097e4b52a12c53325aa508e21f84d6a843187c37d4a0f8c1e1834507541f8e2e33b2953c611254e083c0e985bb23b6197299cc36d2672083a3dbc7f9083e1edaa0ec6990df1506e30b86faa8271cf4402931d0eae319a916d1671009474e14982f305c143be8e992c6903f18dc1e0881e87231b1435e93dd245a46c4a0984c519ba324c6838335094a0dec05090ef072239aa9b5c3cb26d5506635e94178a8a1c42a0ac28706b1504e562922d1581502e2ff825e897b12f414d940b0cf608dc3f88320a823186c12f540f868243d2a06c23703ed502e05f829b26470bcc04e82e1271e4c8aa04c4992712127aa03c60b101150160668217051933ae67685a119d5500e35e834724593a1619a8e84a7fb4ff4584540186c60d9427a53ff8bfa4fea9fecb4d083e2c629c6c2f7228e197a3eec6170de91bf614886fd088e4e343ee53fb88a6150c27a53f9815a17f49eb53f788a61b0c99353f5805e00b415c53278d324c9a970c4a51bc149d63dd880b0b1218449709274a67b18441b683c50c76185c90d85170f061fe440587bb267a083a1d8d32b06ee0ec432d533d8b764cf29f9c5110ead4fc638b8b4ca4fb14bc93e538d8de2452c9c653ef9582170c55f4215842a07da9f6c43f24f54fae0a1843f25554f9e9f3853b0a66322a9f3ccf10a62325a9f1c71719e14f8659e8b5127bf14bc58c44558932125c22a838ca7bb1aec9edc5430e214f6634c83bea7af150c902538da71a20c280dce6d1ed6063c80d53d387620dda9e7c36d25794f360bc8d6aa75b1fe427c93aca79718f42d853c9a17e43149dcc3b306ed4ede31b9169a2d2081297bc44925ed46f6348836d237a4c7203dc0c100f54eb628c927c8da3112436852e3888e4b8a805cd81201a0f7c80553a387a210129ccc7d508d54e5e085845701d54ae62c592b8a72b4ecc04b47af8f5e1804345525ba4b60c5a3d7c2970f5d4e362f6867506214e1e0b08d8aa6fb0db4102534989424d229bcc3c110114dae31b8808a63f459c8988449028a4c7a9b4c03f008216e29b3c53124f94b1e22492c6905707a441545a18c4a170434f85a0a68b1aec9a251f3828e47ca9b2c05f26f94d8e20f82048c830db43498589078a13fc306880b0f762024107864107c94d26076846c8b2b184c2ca5343a6624af299fc46b0fb2209a991c48505611d763ae8314a57b13fc95e531f89b617bc18a52eb8d224baa98ec36d0b394c6e0ad8836800300040ac816d1f4636740398154a62f05148ce530f802a03da986c06700ca177a84cd09908dd0e5e1cb919ca6174b7c984c79525f7136c2f58832a5f311240a292f7a5be4672975c58b0d3e3362974c4490c5608bc378860d233a4894335867525bd4b9631e86b90b654b8e252846ca5c308a440452df8de21fdc3fe8833237217b418c519d89fe46728aac14722a913561bd84d50b1d4b1e1e584daa44b13fc1e29224a55340ec72381a91e7149e62fb860504c144fe017802b04b110ae224814709fe0f14215913ea4e7006400e814ca4c300740ab525b8cea20222ccc4ff0b31495635f922aa497022c30a824aa44b474c8ce52219dda36fc0b69010a42f09c48f991f50ef5401e30a88089eb33ccc0d48e409e4f38dc79481a9202539960bc817b202138d67218f35035240da155ce0705563d92703c193031e3992217c42f200e3c9c0d48e34885f10bc7ac81971c0d482674c8ec9035237c26aecd8d1a6e06a46ae51f3889214c48f7c3cb09b947b62988782a38b065c70251c1a6ae47bc1924edb9db63ea40b08da48b331a4c1b68599233b11248c2519790161eec93a518f82de05cc6ac5185878a136a8bad3b3012945ce9cc807304c144de27f9136a2a71cf44024599a66a16628a3c0c9013145062f985fd07fd0d8e1b18374a26f1a4c30585c308920db41e28595266a136a7fccff9226e05c48a05143803247b28a0d13702ca3e1289dd25b24aa05c40ba8d4ca26f3a9c0af8eb89ff3)) (q (ReplayFast.packedGroup 6 0x22c52245e58a66179239ed1a5018517962f284d68da70a8c0a483208b1f04e40e2430d899e126a061c00327921b4c5dd80c315c24ac48ad875481871b4c00193c917764f745cf84a5088e1b1426280c3176e46c45da85c10d3e162c99486f10d22175487b830d1062204c2c78b88861b0c3487246d3a6520a4435193c901861a443628c8b19d6131439e8d051a02336c8d884a50baa33fc9bf92eb21ee204c41e86d30b411cf66758c8b08924ca414886a32792030c37886910b123364419873d102620f43fb880519a246c4676861d0eaa1bdc27b867b0e22145c6744ced8d8a175426286a30d2250bc2e1931d189e318425285a10da643da668c44905221a4437886a30b1220cc3ca8cd099d7322c35193c926521a446758d050d761c4428b940899d7322c224932905221a8c9e486f10d22162441987950fee334435d87110a2e1404674c14509ad33460a284b11589322e99482910d464f2406186f10d221b14676942d098a322c6788ce91cce33448d885890b8620c425285d5102620f487b8ceb0da70afc3694c8ba826144427b86c5285a131499482910d464f2406186f11916341466d91b1094a175467f858b26fe262c872816f02f2058c81a8de527c63f9a645d4130a2213dca168ced26524f242e18ce123620cc436280c30baa131499490cb21ee12941948c8b07ea28c2670cce118ce46f622384a52379504ea168ced26520a4435193c90de21a443aa8d0519c216242239412a85b33b49e480c326521b14a168cf119d246c42e185d502a20cc40a08fd0a85b33b499493c927ba34142c4860b287e1444633931d285a2012a1fd3dd27921be434c8b509a0f08b46338329263a48b41884ceda792030c99486c51a1e33b48d893dd0baa341c2628cdd26fe129419890f6a877454c98e53c98186000ca1f871701864ca49e48ced1a0250ec22482910d221bc434e858910661e543ed53c98186000c9e4943f8e2e2eda94dc453253550f61e8851124060efa9e4c0c30e2e4f24a1dca450c3e4ac45a653c981864ca419987171a021a443ed8329169a1e5c9ec880b18c6083c1b686cb279150be6808c63216a341a3edc32908b5030e001861725622b8499487db01860a4430b92b116962cf45a492eb10261dbc53347db8006185c95887db15c1322e36284c516662d2c5a48c8b094a16fc99590f6a54f185c958828706b20d5409c83090cb3087c8ed86588fb74264061861725622d2c5a48b090b7e42d440287db249a299a061c617256246c45a886172562000c0618ae0a1d70a1c9534e678892111c6684c8b8d8a13145998b09169212941b690ea8187030c994869d23621a4464540c3a65218e42c686172562000c3629099076250bc0618b190666299c5a48b0901420db4733542f8c72197432f85cb0b9a50bc21d4d2d80360532645c3330c2e4ac42a493e71a5a322c2248b3c99170ccc14886f10cf220cc8dc884d0e0e17a43198319028e322aa17c05f019e0c241ad5329a85e1bfc8d88c1728763064a1f8c03265250f43895329894a111c31285c10a2e4ca2a1fc6ff0d761c3ca1ec5f3256250aaa1dc7ab285d50e619f8b6aa85f3074a17861725622bd2a1bc67b0cc950d61978ac4a8671a8c0f4924d0d9a0b1a181c7230605475625891d5249950c61dc843aa85b1bc464b8ac5284b08bc40f5423828a4dee9bd8318a5074e0407d82a306414866082852d0286486494184d6a00f0f0480350b58d2242d2a07c393093d502619882910de211240a3839109ba17bc2f5917110810e461988291028e4b7a001c00308920e442809409065a0d0c1a38a8928463072a04d42d097a5024a12800309a21bfc2a386c5098a2ccc53384a50a56503aa04d4250dfe000c26886c5285a3d54964829b0d864bc4085845705c61524a04542da84a000c299942ca85f1c5c60c542d8722509434e8003285a47dc42892d5151150b628092aca84b0e440018449284a0ad45a88e7f28061af4601871123621c3c60c84a50a2e305c31185c126534ca45f3542587221b0ca12942b95ea39fc5a8542585261a641799000a84718d429981430d3a508c38351a5a34a17e495854198a66135a1c8c00309a21b141858391284a13140a29419068e50aaa0cc003028a1b14a1284c507220c2c268941928572d4459984a50a5605442a38fe4a833000ca1284d1283150961c8800308920514280942b068e2d4434e942514cd50ae001839128562d440a2830b09a2054419c85330a923f3aa15c0030a02051436183910616112437784d10d221b14a01942d0e2246c40a885170baa135c3fb87fd23722d342e18fd128560c3495c8b4aa85b0e445a4542b9d0a299a9fbc83323ee17ac26d43918616000c26886c50d320e442628665056a0d1c0a88547028a4fdc38b8cdd094a14ac7f253f789a2151c36284c519c2496e252852d1fc9479609981c4856b0a4c34c82f3056a4e3c9fb82b287231a6414986c305e60acc800839105ca0fd4242439185264e3c16782b485cf0ca4116860f24b5000e17387172856000c1a38b50800750ac1c891e516662d4422384a50d7a1c448d8870f1632145c5a58623000550ae1c882e723ca170c305869105261a6417982b5056603b49c781d30b2e20343ec93f7068e338422384a508da13dc37c53f785e6027416f82158d82072e0e582148723) (ReplayFast.packedGroup 6 0xa441898369a836143c27b86650d1a47ac37883690b1230541e3844910661fdca1143c78b12506c28786650d1a47ac3788b07149218444028a65284a2c5a1b4cb3f25f22c2a189c32903ab214c18986992562453c33286f909ee1874304871706661a8c14881d5149a28f45098cdb0f361a3c97b41d58e2e116c3cc91f703aa32bc3818c4683ab1a4422d879923ee1e5435182910de23184348845b0f2a1f543cb87bb10161c5c38c8c5912f633cc4bf836d0e521f6c045820f173e07541b483eb07da17141e3431390a61c6419986a3062602b458a884b19c232a258acca918be31fa3b7c28704b2476c678431390a60ccc35182910ede2c8c0a28313229a2c523b7d1eb0ede214c38b83330d460a443788691176a300c60ac7970f2a202c41984491493275c5838b3f1686187c875476f8e3233b442991eb08b61e648fb876f164e2c0c591858919151dbe22d8795047a1dbc60a48538e2e1c6437f86c506160af41c1869910a629240568cb7144a2e261a592a694931c6438b83830d32143ca0d8b8887071be428780ad0705214e22d91b910a60ccc38b87190d4629240568b4d19b2506a524c50f242a506c29e8a4899e3096c97687ec99db02b45924ce1a2963382675cfcb0d9e3ec2670c1452235336e0a28a3c8e07140c0a283c50e0619cc26d4cd98a1e2c92645c5030e07051411686f1078a18542f8870309b1318e0a28ba58a06461258acb1518be2c8a524cb3714922c6a412c8250d962e92630c449028a4bea62fc6330a5e1c1a60ac6910d460a443788c150f2a1e648fb8717168611240a2850125f53056199911b08b6051438b8a3c8edf1a44351876e9807050488d476f86660a443788bb5106611244eb8b3f0ede2c1a5dac5890bda2cfc2158b0a97131c5c351829126ea2c6a277c4ef09e219fc9484a498c6614d438347db845a29243ed4b7b956a0d72599cdab1ffe056c7d74abf8bee17f432e418383061e6255ac06100be0c22524d1cf249528c68e7824a941f0d2c1ac49eda3560d724c5c4330cc121362c4836d267d030e13c9268800702b400180c30e462b82061c003015a030c196898b177639fc5b58a7727e608bc5d98b7b028221345db931d100a459c18a8ae106521a648a789ec909b02b4001884c9317000c0568717176e213630b92b115c1211e9ff93d6907b050c8ce48138d221624a1d47cb8a02112435184a524311ec61178329011609e418891cf1c111dbe28587db045a1ec43cb442d811636e2056c0c3085a02b43b783450e462d423b7c0ad0e461dbc37886a301860cb43488cec8edf02b457a87238d324ac48ad86f88ce3140496f8b888763503c9a240ad885a030c33886170c3a02b41a28d051a1e319c5a88ac50a16200c34c82950e4502b6338861d0c3e185c2f986a301860cb400186910d8a1dbc9eb84c50f96299c0568c1519b61bc40a08447094a04141d8898a8f97030c19686990df213dc3e58c15157e290c62f8cdb0de20504194808b197a262a3e5c0c3065a16243e588130de2262c6278cdd02824c7491684b0902730645ea91bd18051f2e2c486a30d222a249f78a9b156a1bc4148820f088e454a3b7c42d01860cb460e8d051a1e29241488d068ce310b40618671068a34145a8842d01860d145628699052a0efc37a866518ce13dc68788030e4733842258d0a8ce3030c001834b256219c45338b49015b030c19685890e461bc44c58b330a864f5c3e785fd27f602b409f851109621e5c4058817285e1dbc98e8c608ce3000c061834b0d461a44362863b27ae13143e585890ce619c460a8abf19b60504252810507630ec469447cb81860cb453387230de2262c5994723885a50aa35fc77f108d10b6351842d0d7e185c30e8c8b283d1afe391842d0d464ac435f8b3d176a299a35fc42d283613dc42591f5167a050c29992aa885b3364216861727e2185c30e861f0bf217d437f86910d320a549088325012e036c3f881d3003e0dd438b86f9158234046318813035a13941b6880325821a2c6eb8181101e1afc29c877719ba2ad46278a31141e08ac13c808b049110b62168723a5624fc2225c58d253510b6a0d92b109ee1444216844b09662c62225c6650cf621343c4884f102e202c35180c3065a1a445338b49161233aca19820f16961b3441e922a885b1bb433a8a6716922c2431a8611163212cc1e0884f233249d44ec43c7889602f41e083c70e461f2c2164ced85222cf45338449028a140498584b099d716ec34887a9041e2d22674d2030de9336637f80c300060d2a4c5c22f05221a8c348844710661e54258831102d6058c4c54cd185220c62645cc8b0e2e509c6314c8b8e2e2b025dac53325a9200e3b7880321692e7e348933887230a44377814707222e26984937a948b186c32e483d83c60b1a1d8c291027e482c2588d2322e1030e00180c30762469457048318d224b8a1d8c0c31cfe0ec239ec22323350ec61d8873d16a11bce2fc86f68573017c14640db852a0ae406d93208763030c35186910e7a1c5c3a4915d169a185c33286f30d0208a42ff832114ce0cf44188811076227645a48b0906da022c6e248318c6a0cf45a686650d020c8409f84f70a222cf441e883110964f7c383483d8c6a0cf43768675107a4f84383483d93b22d24309884f26d62c62418d1f50892136c2f58cd89027))) (q (q (ReplayFast.packedGroup 6 0x19c94c423f847e0faa044caf9283a022430e85c68113022460b84f717f62f6460f858906da184446e8c290d2a1ffc613871b084e30ac670914f0d622804546915704562fac21c8d2f16291f5e20e83c10fad23760448c170e3a309c3ffc6170b8f4ac457c40ef8f061fe43dd83c506da184446e86d0811313dc65e8bfb11fe23f4289850f17b230342248783078a1fe43fb880b0f761f5460f869306da18443688cf3173e083c95e846f07ca08341d3808901de191c3ff85c699e71e0c99a84be997b32f4615853b17d532f66798c1706d232f46064cf38a4a2faa674c51d255933863158a8c99ab0a1ca084cd387724f5265ec53117d51c96281861501161c9260ac41f0a623f7a5c4c3d127f528be0e881f4941b48f420c497b8226043435a931890671a5437a40f5826603d2412c097013220448a392cb002a017c07c8ff88fb7083c1b693428737025c408823906490bbe1cd82ee8dfb1134294927a8d8b18644194659878a2022141c2830cb117b60b68e64897f1a4c960420f8d26083a23ec2ff19c106be03085de815b06bc2f683690d8a18ec9eb8617256202b423e83290e6a12fa23ec1af0bda0da405685070d8a11f435182910df912fe23e84bf16091bf630b92b10c764f5c1b486f11a0e276c4e8882513a91b160d785ed06d202b436283290dfa4f5c3ed85f325611bf619487350df9209622388248dfb1c7423e84bf18a11b160d785ed06d202b438e847d0a0e1a8c14886f10d8a1bf23edc71d12f61f6a102c611040925ee3788b5314d62c6c2c48611045e214c31b93788fb711f458746fd8a0e1bc45878b530b120db43088b1b12f629aa362c3f52562284c52685f3104a4f5c2238a348bdb17b405686c506160af43ed861725622e2437e81d510261cd40ea89e290270ca44f147db815a1c7423e81d518ee1f6c409873514b1204e0ea83f516c11f6e19487a796c20fd452c45ed835e143ca0d85ec8d0b495c81b8ec902f636322f6c1af0a1e50742f686850dfb11f40ea8b128d0b29240d7850f283a07543cb880b16c24c7460a45ed835e143ca0e847d03aa1a8c14886f1242a1bec29e861f1c9e0f1c68084471026305225fc5210df90da629f850f06d21bd4674867b0bfa4cba1b4c53f0be617dc997868509d906be3d385ed097e185c9588369035e02b21b4c4bf0f4e185c95885ed0f360da42238b3086d30a4435184bf0f4e0da43cd8617256217b434886f11662292437e87950a2e4ae43e78b4086d3185c958863f06521eac19683688f4f17b43d380ad0e461c745a147a7941a111c33987db0bda12fc23e829119e632f43068a2f166215040a08b1714ca1f3c1e087a7168128be9588a2f0be608b47bf8a4119a532f666a8cbd168533ce6268b07197b15049588c578be64812506ccf30de20a4435187db18ae204c2f68b3f0de20a4435187db0bda11f434883f5141a022c5248141197a45c262bc5ed08fa1a4435182910de2315c2c49171149133ce2f6847d0d460a443788c590a16209467947db8bda12fc23e86a305221bc41948a0d088e4b643ed871d0a1618340018a2f167e0db498e880d162e1ef49b14a2f87ea4ac45178ced8be629062a09204941b4b643ed881314760fd459f47db941a0fd458344bf83aa1f6c25f876f8c2e4ac45a344bf8d221a8c224876f097e33b23b7c7db03aa1dbc194935313c51f6e3b787db08fa07547338cfb18ba29041168cf71eff142c045860d06da4c74406880f0f7a1ddc1f6864d2495399e3b787db0d221a8c2248ced99da13fc1c84ced889211f434881d50d460a443788a17045a41040a28cec897f11f40ea84bf1a511f6e23e81d50d460a443b787db065229023edc6f108920ca43ed4e4f8652285a3b7c47d03aa08f4694876f097f075435182910de2112427f882523ce12fa694c3f51625348e8a287989a0f0a1c3f6865d07724dcc41a825f046216a2680c1d5167520963488589109a0db4308882499ff1c44389867b246133c635c93ca8fcb10cc202840126060f3c9d8934e88fb4c942f687e523d602b49f981af8e3a2d0c1988141037a06bc598933b162e145c23e8a648fcb17b499281d527e62d1a3c9c1bd0282149423ec4b10f2645fa0d7c44708fa041429087e50ec606ba419c4330cbd17b634886a3089214041c843178fee1ff441991b90bda0c5a676c8070f2a4fdc3cc46fd86621a4435186fc99c308841584cdb8a4204147bf4c8b843a0d72630c69910a911ee35c87cf2796145c23d447d8a4211f260ad41d16ad1d661488331030e0c62102c36d04091cd60a08a490eb21cd2601c05f08752ed6903806c962b0f048b44205883a0812524c2910662393a4bfc32f14dd25ee20e83c1045e4eda1c8c3310721214e14892368fb729645288813142d1e6e2a0933a8edf29041fa8b468e070fd45a146718c66401a2e2c5fd080d12fe0a284be8a5f109c58044bf8de21a44224867088b712fc383438398be14bc9f643138c361dba0eac3132562075438b838306521e6a1c1c3132562187438c87170d320e0c332914f03aa0ccc35182910d220ca45098a3d19b64bda189c71919da1c5c1898b2b0e2e075418983c70c3e1bec28791eb06661a8c1488691161e4be45a143c78652277a189c3132836143c27b91eb16461d1c5818b27028a18442c4874f14c50c4e38b83330d46) (ReplayFast.packedGroup 6 0x18dc050827104ea078c0f38d190c7a46c42dc8379060649b41a38bc68607137467185210f2a459422741e78406028431b86ab06f6079c18141e58d7a1ae45e38d1903d22d3a081cc9b09ba040c3c98bc68207040c88d8d1882070cd411784dd135618c43c08bc71936149405087fb03ca079c4c78ce308fe1aac1bd87e1247a105c20c8421084a0f341e48103036511fe64d84dd0a4a338c355837b089f137466592b323850c0e29284170832108421283cd0792040c240847f089e12a4181498f89fa4f6c67c47fb89fa33e464d80a10c6209d43be88150e5a4f6c67147818c620cd411784fd19f213740f484b1027e326c05082750efa1e043c49145169e16bc6718b8918e913f63fd8e7f185a051467784fd0ffa46e44c78a4699df137428c8c9a8ff71fec616814509ba347428d84fd0ffa46e45238337159d291e0a287310f8f0ca43e347fb9a3a291c26e851b06862b3c5e381430c6a1fec27e4b5f865a291e8d28b5e89fb137427e8a4698cb04bc94f4ac3a1a23bb423290e0931f0cd456744dd858e13746168ac30292319467c8ccb089214cc28084d70ffa46e45ac873196be0fd452b44dd89ba2f1c25e8b5e8d7f140493e45a3878a1cc226ec2c70d5205246328cf9159e47ac665942718e90b1e64d82c7185a052468e85a3178e0cc46328cf9028e13746718541240a2b3c3e78623045e02842588d190d7e1e5a26ec14918ca33e429883cb058e30b468e85a3178e051c22684dd0ffa46e42588ace8b470d1c4c742c79a3a05246328cf9068a33bc16391b1178e150468c929519c6326c31785a303d22b3a677c349131d2b0e0a48c65158532e6111828c98cb143c6324c9586822b3a632d41d16bd263e37f86bd131e1fe491e8c6519c6326c388870f23622b3c28b853f0c46346467c837b01420f2c20c4c658d7a306e2a08710969f0cc48bd478d82da36da246c0a52526461a175c1891cdd0b1e2468d190e261c4497f8acf0c461a6c35d8bc71936338c0f4872d10361cbc3c682c71cfe30b2163c32f0522477c17582c6931f3474388853f131e2b0e0a18cf8948f13641e58c9a931f145c2a0853f19c633e464d844d23dd0fb66e485551b9905261f68cef131e2d3c0a493531a1905266328ac30f7a052460d8c95148e08b4194808b169e507427b8d0319720db41f3864d0c8e492c91a820e992b183456187bd284213dc65c8d0306da4d8c64a472d8d561cb23d7c69908a6150c35d87af27f53446352870698c711346314d098a6213622f0c589280d0fb656191f70292306c64a91f319710c56117831487cf0fb42f083e6977346c40fb4ac397721e640a48c1b169e0fd4523822d06522b0c1884cdf868e0fd435e93229773052460d8b4f0d320a445dc828f101a4c941798c650566340c0e984bf19712b0e0a49199183507f6113830882932d3c0a492d083b308840ed4149a3ce291c0ec8ac304560d146888343177205240e991ed19de263c5a78c6526a618540458d0d04f209248cd8770829347b46778149169e1a6499041d983fa07645a7829b0d320bcc15941d983fa12f40fe91e719be0be40ec4cdfa3ce4d840fe829b23da33bc0a482e105be468c03281d983b207347aa41fda3da33bc0fe898fa7b22d3a0fec23719be2ee491591e7148e263c632881101162d3c8bf8ac31a1207f46cc4cdf977239fc68891ed19de04fc9158cdf241614e40828f6d09c63daca0d8d0d0c4e03540bb8f5ca3db48b48f64d9983d23662916c533027e48ac8f38a47245a319468186150a060f1491b87b5093a32e291bd131227a136426b85e70cda1c1a916d325169d1cb6317872c87330f2c1cc522b9cfe34441a08ac2a40703ec9c092cca3db39fc68851e787ea2d3a8cdd13d096632527bfc3391efd466619a8ac299cf41a468884a319cd0ade34c802f005a0ada8bfc699052a4fd49514af9890a16e457c85b2a19f0d1c97f409d868e0272233ceeb08ce433a60fc589183d33a62838ce899e702b454346778de214c40a383cb19e61e5c3fc92b50cee13723adc147079645fc3ad91f52296137433b91dca30b0c749ab51718c7213ea546c0a126ce14c4546450d87a214341ff516987de196a068c65b0cba034421d50ef879643ba746ce430ae63a328adcbc9015a30ba8a9c08b1a9f36140b78d4ea29b1494648511b868e46c2875c6112197022c3ed508597ee07545ca50698956000a81ac08b06ea375a7ffc7830da21fe43658fe79016083a18ac33506293ed640f87b49eff14ec3834e63a10a398c13390689ccf0544979823304bd399627a856f09e5393e53d8333152108fe2f7823e9a5f03249794d0781163752680c4651dc933ce117936a99c34b7c26e4c1f86da18442828c1e998f19bc96a4cbd8bb61982614c447185111be224836d09fe11ba216c36d085930ae30d91db0cbd30a6251846a984f1bb431983c110121e5c4278fb50621307e20e8b148f831bb414891710f81305e28092aa8b3f111c251859e981b16f4139459f8de20a4408286af0b3d215e082885697f71aac26a4beb8b7a441a3ffc7ff23d92f66068843c83e316e42d884fb03e2177a57cc3af0442177a553c6550c0d2a363fc923d2541280689c856f238123fe0568c0a91fb122426248dd815a30823ffd28708290e562958395105d18a6314862b154d1cfe39f8cc68b8f)) (q (ReplayFast.packedGroup 6 0x127630a849c992b00b40158c9524763aec016802b263523e6016802f2465235e4a888d7015a23e23e0c6a90f81101e30e802b00620f442888406883300ac0188859083222f2677c6cf0d9a44b2672c8bd0b862302671c5c1132933764be85c312e9332e122904899373b146c481611f253256016802b248d324e0d1819b1e6d31d6722819f1c0130b62b5870c98373e2c9698f2a97d73b1c9c38f94978f0db40458d9e971b352c75d815b1d552e267c984651d490ade14982b696bf1a4c9444b4f883e2faa567c69905264fd253ec5390a7624b252bc5330a7624c213dc26704f5291e96e8699277d26be10b835105bd26b6127841293570d1c60d498f931e441420690fe931f104420790fa92ff1c1408447eb8a26101a257c227243d10a61d184290fd612ba4a6c003164924ee32486cd020523de2b0814891e704b40e248738d96040a274c4e902912176096929e90af019c07b4801818e07123fdc00315591f9e1fc82f68fc3184499946838b7e16f408145d18d06163433e85d10dc91e7e9a98b2e8f2b29f41988a928f2325fc57f47819706312c63c80ad17bd1cc69e0809282ab21c443981548ba70f2c68442bb85760b82204c3bb0811174637385b78776416a2dac3bb0bb116be2fa939a8ad30edc22044dd89ba052229ac5350ace15948904535a0621584815452396c62d5c2df8b5c8a3f12e43cf450d8bf217fc32e44fd999a333c2e18cc289d31c6c08144dd800632ea264c58b0c5e43ba23fc3b7086e133a1eac00302910efe38c8003129905562e885d300d5047647683bf11ee047423f848502aa0f5447a4155877e23dc08e847f090a21542988154890b19ec33f848482ab23ac268811d001e00349c58155114a0fd40a1885d011635e223fc47f077e23dc0278055094212e40fc869511e223cc47588ed09ba13a426488f50da223ea264c50f099113a629a852912120da447a44dd887a15dc3ee4483a24e3a4c206911c877f0efc484871b0e32240c9a68906877f23b4241854f023a013c01d8055077e240c22084231d12028443d44838a32148c47a89090a9e0474027804100aa12a41df8089120623b42208423089e23cc28f837b2229113e35d845309090efe028805507ee133a102c05500a2131a08ec8ed00aa013c227811d087601442678695077e081208ec8fb089e23dc020800f0022014c02a811d121212a404484dd0d2a1ac49a689030bb2108c2de86e51a66445c1bd88f3244e0c04152848289bb014402a84ce840b1c8c452411d8dfe23ec22788f70a2e004c01d803d00aa12842a4811d120e1a541df88f106e623ac282841d040a0db473a87bb1ee2063c4008568823b113c02880550239113e2b8856b11da113c47a853d11e6014402a84cb099323c4020803f0026014c02a8695077e1bd4475837111f617cc30b836d1206102420f85b521f60dec044444f889e140447844a98c7a1ae49b4447f80a20154265444f91da15c42b5847f0ae60104007800d007612842548e811d1a061c71581570a7a23cc1bd8089089e23c2254c18f204a1034815447f808200ec01e8f731ef2103470a444f91e60144020803f00260154250844709961acc2db85b90b7617cc47d93b10a1a1a4c94488ea884b0b3420bc21903e907960f28417084a11fc28b9215089d127e1b68db888ff109428b8ce50a424854687442588fe109434c8b60884b127c4d989b5084a114c28791a9237e18045c6449f8cf60f54212447f88fe143c90991be890b00f4020849e890324f449d802088ff149c29d8c92889f14e42938cdc884b343c2928c9c88431a1c747441986da341a20bc1e5185e14ec5f643d58a1e4a448df43ad8e32040a0f2c41707aa145c5f68537180a1aec22983470f9e48142fe93fb24e607941c68067075a496220bc34507ab0f5428b929c87ab0f549ee8c0487ab14dc5f640ab868202aa1e4c0950132186c9d940d981b2497204fc041013d0c36086830c864f0cfc1a08a7a820713740de810309fa33e4193943d18e9040e0818c2d1cfe347464a8acf07aa040c61681ad0792137464d80a9014239b42838cca87ab34740818c2d035a0f2409f832d06862b3c5e392810156326a1e4c9ad09fa33e44d88103227230b2193c103185a13741ea83268763493c9d384f2864f0f2452b83b101160c9a1d8c3c907b2040c61684fd19f226c44d6881123810c9e1d883270792295c0818c2d09fa33e426e89b1135a06f46c683511b4e47046e08acf26b6090469f8d9504ce12146cd4327864e040c5af8c2c87ab06b40de83c914ae022c26e850907b2153c64d8439083a3774965902a864f040c61689ad09fa33e44d8832709d20f241ec84171022025c1ea81ad09e5105e1e48a57011613742848103185a0c9c0d68dca864f0f2452b83d9020630b427e8cf9136226b419383b1102247f21e6d0c71b9605e477b43c9820630b405f8103185a2f1c1d884dd1cfe34749408acf25aa213c91e85af19350ec626e85251935060e194808b03061f1a081c4fd19f2040c9f98c7482071cc464d84dd0206347426487910f690c0e39387e704e9079e148885683cb1aec22983b082072b3c27e8cf9045e0cd408187970efe07942a193d70f9e188c64d8d190142263c13a81e9178d0796081879522ca1e243cb923d0efe0cd411784dd135e26ac67181e51936) (q (ReplayFast.packedGroup 6 0x16402b85bb0fb6022c0aa83f5119500c61df89a9113a015c002800b006201740528941071a117428b84190f061ad435b87f912e223a440b81e90e5911764c78e751cf2102c73944198a2e15ac3c186e30ff216ec7f342d9820e010c30b88330d2a1ac492483f70c7615b42b5865f069a1b9a135c1070086185c419850f0d2a0efc440895f12921ac41fb863b0f360b642b6865b128a24a44a985bb0d5618dc26a404383e2041c0fc8695077e015c005805b00ba010c4af890d12ae0da435882d9125210f44a9838d0bb2107c2de851f222e0dec4a2404383e2041c0fc83bf00ae016c021889d124a26cc20c8871051a09e41354419a6aa041a021c1f1020e07e434a805b00ba0da435882d90bb21b8c25084190a2e1174021887d0da2222222ec90b0da224ba021c05b00ba041c34a83690d620b642ec805703f210f40f880310c6e010c48a897d12ee0db45a742d9800e0024005805d0c7a1f3c8d8854108ba0e2c8c484fb05b216e2021c449020e1ac40f881f90d2a016c02e85d90dc6147c25084190a2e1b4448e89110086246a20cc6b10d2a48c438641f1820e07e41df805900ae016c02e899d111e254448c836912ea24d40f88997058f107c3ff41f1877e016c02c805700ba2674083893512a207e448c836912ea13fc447869507ee185c3cd87dd0ada25a42e48a8d06f62652083c107117a041c4a88107077e016c02c805700ba26741b4897523d6246428185df132e266c447802b058e1064146886903e209e404589950b8236a220cc3bf00b6016402b805d133a187c73f914f11ae19ec9c9834725850b1ea10941d0831041e02d805d020e226416385df093e47ac43e449f858e22541df889d06d2222444085c30c1600b401891370fb60db40b08efe858f0efc44e836911121a3c686879b10fa2204442850b0d7e112425286b9251216fc4484107877e0024018805b00ba041c4db836913060b1c30b8d0d0c761e6c490895b12de0db434986bf0cf61ae435e87dd03ee176c4d288e50cb607a449f856d0a5241c2163c107058e0fd446242c7820e0efc4db83691306153c163895b0a02016c02e85df00ae00bc018828d10de09e413589210a2621948498593208d09ae0158031178d041e1df810723d6257c083826b07ea22b2135c107121a041c43086111cfe09ac08385890456255c4a488ef0c560ca42f8426b820e0efc31f8d0d12be243473f8d0311de127c4304107877e041c1359353119509ae1df802d005600c402d805d0bbe26cc2e1826b120a3bfc6ec817921a909ae1df93251195041e02b802d0056016c02e810707ea31849a985df051a09ac454836d0b86217c13c8edd1b5205e4844426b80ae041c1fa805b26a60a3402e85df18c20da402c80310fd6132c1358cdd114e258a3f5c057000a0024018805b0a8202943e781f7134241cc84a82671cf509ae02e80590996015c02d828d0a0209ac252896b1222218c1edc60b0b86432a135c05b00ba177c018910b221207c44d0410786d21a3c2c48059000a002c02d805d0fd60f64308836d0b5e041c30b863b0f36132c68e86ef078a1afc27f86b90bb6197432d826b07ae106c9ac85bf07ca08a47da893684d70db401888b0820f0db430883d900ae00ac00280090062016c02e85df116a1504052843d0f9e07dc4d0820f1a62376473d910720e6201446088bf07b609ac08349a18b8616fc4d048b580b601742ef836d00b2132c0188ce5116322c4453c4a522151fae1b4805900b6017469985df0fd6132c67288a7116a22c428990908fd71aec2a0870d114e17f42f9802b00621faa699cd0d114d34761b488b492930efc4af8369129117c637785f084bb0efc32e825d0c7621c268cc6170c7619720f8c0090016017431e86b90f9e15042b6838b03e233e630b865e920b0efc492836d12bd22a64ab836d12392196016802b1b523b740bd909a8d7f13fc99e440788920d041c143bf920a101c35f88651a06217c68683bf269a21ba432c6bf080e2474436942126aa144c1df81028d7f101c68c86bf10da0fd446046bfa6a6340c9a6886f0d3a1c6443388610a161064287942710c9101e68e840712ae4d4c45644079a3233e4203891d264a2302203d35311524d4c3768d33077e36643fc86bf1b36101c4534d9ba69a260a6ccd3530c261624115936b114e101c45a4d33a6a6184c2c4822b0dda34cc9b58d99248a229a6ccc5130a1e2452699c7f9283613dc289850f24fa245267cccf9093e34764cb88bda6a622f224fc329011600ac0188d1d26a6127c4ab4d1d8652022c0158031093e22b267cc23d1a32240467c8d1d115a230428584190a1e4d341df88c499f318d437688bd078a022c30a822b0b121cec45687bd279d24069a98cf9120134764be93531169346644a935310e934362899244920b1c5c482889911f221d2482cd19120a34323d8c2910f6124161fa86990e2e23e45678cf9264a21bc9fa88e5120a2484147833d0f61346638d87170c7e015c02d828d26aa187ca10899b02924e4c27b85130a1e162430582331242260c48283c5028a1d3a686c71b0e2e343489f88589a1b09e445c88c5005600c40fc88bd115a2f1c4534d09914e015c015802f00ba22e422184271b42091c8214d07918209e442c43e187c2423a068d16901a1340e015802f106933e6016802f255d) (ReplayFast.packedGroup 6 0x4fa21d4c3a925151b46077851b0f85127e24f883f0da11a9614982a481df1c6c07786a50e32181408146a58c2e03bc37d466f828a1f1a077c0ef0d2a49fc2a784d10a2917a634a909d0dce1afc1ab418190a21bb4535863504561c1c33586a90e760f145ed8f5516fd03be07787190e36040c9a98b2c81df050c07781810e3217a49a685cda6a62bf2077c8510e3203bc9a6935309ee173405f8b5510a203bc9a9851b0e324d347aa822925561fe4536858926a64d344f086130fb62c722e6c51b10a21c64077934d26a62ba442886a90e0e18d453640ef8e36146c2e685f90c3a3d5433786a90e0e18d456380ef153919be5bf80ef177d17a638d851b0b9a308430e80ef17b50c663168d108303146c27b92370fa61e642a786ff0cde17a431a86270c5a0c64334828f0e321a940c0934d26a62d6a352c4f70e32112428d86a50b9a040c30e889f16a603bc587489fa50a4d2489746a58c2e4d3437b869914d919be28d88510f32153c37f87070cde1a9434e871b06324774114822d113e228c9a689c90cbb185c2c688950c720a1c3f6865d22be0ee41f7937291471c6c28d85cd0c3e187452680ef1425227e0c0934d15991d763ae92c6913b17cc38648998c2e196a44ac6390c2e181a448c86d0cbd1966377865886cf0f3c1b3488f812e026400a92be9117008c0138029004a3b446a283fb1d9d2226039814c815f1a4c057488586f614dc741447f8a1e1d5a002c00508fd1ebe00287ae813f001404f4881800a4612331c0050cc521f60028a0090eb00148e04871800a446221bc005086d0946002825083e700140f94153800a054a153c005054d21be002927690db00148e84869800a44e2433c00522652196002919290c700148c543e3800a45e2010c005004101ae002806a87c318d41ca43dd87ba0f8484b83df21250f861f183e087bb36946d083dd1b3d2186727833d066e2dc240bd39f0ded10a600283b722f9103608f8477081a10a20f3c33103cd167e290859e8d131a6440b400182de00021e1c13b078509ee058827a88431a24210475b866a1d6a2f1c61126f908fe2f1823e89f3000c84243958d4e0e52077c4f901dd1fae35787ea90bf1aec4d548598c663dfa237c69308dd18be3178bfa8b3318442cc409d8d7a0272429c29319bd18a63138628853f0a7c9cb484d8d322f122e7c6990b9d080634c8200889f150c22745a98d3216a23e2c6f10f8920ce349884c85cf1bc41734817852640023f8c6990fe101fe03f91908fcb18643f24185865206123f5c44d24311f7600f903c8e831bbc91246258c4a1d02095c69902551cd619487348ce31bb433840db8d32036a3edc6ef26d51b8e280931e8c831bbc32046bf800a0eec112920c84a7094c16e46ab843a0d522e6c7190dee1a54081431582820c5228fc1891c29135628f85cd09aa249a2e6c51f1326250c20e83d9002601544cf83710b9a258228fc51f0e321c6c30289b126a6231a302c6950df11736282836d220517260ca81a71e61164e33d867f0935135626a801300aa0f4430e8aa48a3f1354499894f07aa0144027801300a601549a3891706e226241b6850b008200ec8818e77081a43f2154c041007a114c15445199eea10347bd44fb808200ec8168e45081a409a26ac051009e07142a484d514ae13eca0e88ba89f700ec01e84fb224e159c71a44d59326261c4a1851909aa13ee2af855d20591356020803b0905127e3c19335041d1226244911088bb17349204443800a45da212c00519a510661ae842506b10f0e90384cc877f01cc271814e85cb018c03085dc853b0b7c14e82e285b33be46fb81a91d390ade09b8a468567006493042a58d320aca135c427083e2f9a130cdd1228e423a12ec6950b7616f437186b30111073630f825904be07340ee41f187860b92083c005007a488a02ec22d1462214a02dcb4726d62c7a02cc79f1999015e2e5865a80874b2c8a38358806317cc2ff8260805f356c0c78d34805b08ac194924b239e214a005c0a1066a39c2004c6050805001e22684da800b00c40028e7f1146001c9a6940300b22312003c00510ea002c45c805700b6230438e88c50d2a4d5437b828d10b2341c30e8d0900110016005935307ea0014433886d11f21c74437400580ba00c434c93f50d0e1bdc2f9870f005a00bc8a882b1000e0014021834f04f224040a68329192901769a9800b1116225438e88f91131010e34c93f50d0e00c437b85f30e1e0cb402b935300b60fd41468acf00ba08ac47c85df020e07c402181031342265a021c0430c56266c47287411349016644f80ad115900ae35e83470e1d0026004802b005a352c0178ecd0016015c02d805d0d2a4d3437b861f0c3a0a342218ed71dd2090c326886c8013002c02c8057038a00c473f8007000a1ac434a86f70be61c3c38686f90bea00241a382a50d16137c0ab802b247507c6015802f209636a4123908882ab05b40ac8d6c820f002402d91b125ca07d416682b6808726846714031877e232c1df8031136e002c4c893530e3a26ca018c8f9077e232a005c3bf000a002c083869503f207c42c480430c2e20cc27b850f04d60b642d7889d124a24144c286110dde05544a083d70c6e00c420d8b15045208ac9ac825c80631724018415583e2041c0fc83bf05b2249430880430c2e20cc287898504d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f542118bcc836306c450347458e8a1dca453c14313f91d8e19683550d2a1bdc18585f3065a1e1c17e83350ec5228e451864d0c923f82451cfa50c8e3eb244fc69524fe17c2355c2431b79073e1969355039e078418286aa839f4d54196830106aa0d5c10e81db0036073c988804a84eb0ca413a486b80fa0cfc1988059185d20b638d807c902b0cfc1a08a5c836326f419e89e48147028c0d84337866e1f6660e943517750cdea1c8337066629da3c6c7630ef30cec19a834116e51dce549833f14e11d8e52e8331067e2a4a3a2c335067601f45b9871b16d51cb635993690b7216cc1d784428e430cfc02c46f38d2a036a2f8c5150df10f8e38d805886f33c840c78e2c84eb08b430a85f083db21542878aed21d62bca0d8c9f5065e272a051c337066626ea005c9db04ea290c051800b14a206c40f689ff068627bc3548533138a18d413a8a43065a47ac508845b144d09d60058a510e32293c9a6837883db002c52881ed148609d41bcc71b149909d60058a5103da290c9a68719149d08a6287941a8147028ca0e41ed801629440f68a3b0896276a0d8c86b036208a40058a51149e1c5c526935313b508a635b82fd0b9d078e3c68ee483670a5c0ed41b1801629444f781b1149e07544ff91a513b506c64f7800b14a24d3452686270e36290c19f81b10a76286a0d8c1f914221a54513800b14a227bc354845b0e4228ea051c50f1475002e4e2800b13de0cec114827514961ae431e80a3147614fc2a18a43143628cc31b80a10d5e04140d983790b72078c73f89ff045e0a4418140a384ea292c50d8637014239fc00589ef067627fc0d8822f052221040f180a284eb002c4f7833b04521ab40f482751466041450d8631014234ac1bd83e284eb002c4f782290a86286c51d80a104ea1b7e0f48631067608bc14880a3108106c64ff800b13de0a44197822f0452145c35c863d236216e41bc81b11466150c50d8a3b0142210469192a08363002c4f7832f04521abc0828a1b0c6e02840d883e3836628ec29f8a428017002c13ace7f13fd002e1a391b11496500c5268275149e17542e08a1b138a0cd400580c5238e43cc326908c84eb1af41a3870f0bf608a417e827503c60b8416f868127761b9a13ac6bd068e1c3c50d86232362292c4e2822f04520cd405082750efa1dec40a91f50e5a28cc2a18a3b23e6289a114c229219e27ba114c7cf1496271431881e90452293c35892970e1a0cb41a28a1b0bfa27fc050822f052209d4181877b1466452c2588841027e4fec51d42299cfe27fc0568a2683db289c19c81430a66140422492ab0dbe47dc4f788510632276c525869926a64ac414982f30b1a1b042f9804b054a1a2c8d393a503da2be20d8c529045e0d1c4f780a1028e079a02cc7451cfe2cbc02c8b5680b72d8c38e8b6080b306c473f8aeb1eaa02fc4f186130b1229bc114805907c62c4c8f5805b16a10f8e73f81b115d63d542fc86f70d2a2d8c1a1915d09ee01645a38449259204fc8ce87f90fee202c3b141b19cfe1d140d886f314dd06c673f874503622cbc8f58b1316ae01645a386f70ee61a044f183e325ae074c09f85988de739fc3a281b1165e47ac5898b5700b22d1c30b8b6102861bca3b9c7451cfe06c48f58b1300b22d1c59784ff08920f145ab86f70d2a2d8c24e87b90f521d8e3ea8b9e836339fc3a2805916a206c4597405b968e1bbc58f805b275906c65378b470a3a33a40a181bd06761ff43b181b101422c7a3a2c05919110bfe0ed82ff19151bce31586110b12016473f8b47226e1d045b1822b26aa278a372c51528351976119915e8c9f249c4da8427132517a675e81731a99141628281f48b9f17a41aa45058432086c37244fd8e3a2eea14ac6ef210d04ae37c86fb0d024b3a06dc6f31ea9016673f830b02560f6402c80db09fa0a549a9941d25a20fd40f28d15035a1fc452c839b06da007c81a44fd81b601640958e7f16c22d5c9a6866528360db45b186810a1e41a40018a6f037a13f411980bf0cba2bac4018b5c89fb0f644f1839b011613f49dc8377240e362227ecdd3176a361206dc059025639fc06d850b09fa2d445ab92150a1e14f407491bd167513f606d80591cfe16bca0e92d1097a227c28784e51776074c6828ac509ba173c34987450d66342a225c50f2839036e73f80db26aa0fd438e8b6281b704ac02c8505084e153c31f83d91cfe036c4f18b5701160db41f387b90f524c7410780af16c62d7434a86b322ae10e4324826081b704ac02c85051cfe16bc34c8295283a469496884bd113e0cb427281d30b9e036c4fa8a5113960db434984bf0e8a203452a87d9089630a451c40db8a0a109c04580db15920db425f826fa6620f9a06dc60d0c5608ac13c82490ee61dc43d48779097e09bc5e181e90e3a344c3598d1680b304ac73f85af165e01646619353283a469496883f50c1a2acc287832d0686139406d8a2d0c5632ec5ce85cf03a6022c1158279084e09243128777199220b435984fd0c9d04ae73f85af27e62c4c6258699052a4d4c25e8aa118ee2e0c19d914f234a50749688a170a1e138c2728c6d045609e463385cf0c4a31cc22586b318aa1314673812b19b5227e06d92d0907f019c72d462d8c5a189c56547918f220ccc19e8a5e8fb7088c10f82588f87185c31d865a8e7717dc2fe83f32766) (ReplayFast.packedGroup 6 0x13dc57a8af715e21124349836d03da127412e87b909424e621cac589045614cc8fc40d3872a034c95d80790222010c34a86f70bf21be427b927f26aa2c2c4e88b0315ae1124349842d15da0164192828f083110b6116814506521d745804419828617921cac1110d2a49fc58340d382221a5493f8b070286034a14bd27f269a03be584871b161d034e08886950dee17cc93f86f901a603bc2b5928f162503be08886950dee17cc93f818116261e1c1a3928f0a2e0a5a069c11100861a5437c84f724fe034c58486d108922c0a069c11100861a5437c84f724fe4d3425c839480f3044402186950dee18242f986f909ee49fc9a69355027e204403c84a127724f140698579097215ac94780ef08322c1c1cacb0f072a2c1220cc41913ae2cfc591836d0116353c6dc44198832076c59a839516a5106659583951641076e3499149233903be5a38b2f13c62d5c589919d08d210b2069c13f02221a5437b86090df213dc93f934d26aa106407789d916122d345a480d30b12189c592919d06da16643a087f90f7608fa077c419027e044402186950df213dc93f80d30a3603bc36891f70892076a20cc111269a2cf45a1871b01a50e56313839485ff1a5493f854f0be101e603c889e852f044402186950df213dc93f8b0915ae2c0c22492ab0da21ff402c91b915da08b4668418182221a5493f935513a101e603c80d380b2054203cc1510d2a1be40c0811126aa0bfc95d927f00861bdc2fa85f3269a1bfc2b7856d0a2e45bc40884f70ec2153491486b50b76035c03c80d3052d0c6620f85e281a704fc0f1834d0636034c34584190e5a111431684d723ee214418c87070d522b9214bc517027e13dc5918b07167e083c402880d22621ef414b439982f205cc76443338d262d5a183d053060e09041238da6860f332c6ca418186661a5493f93551022044417f916f00860604159d2011df1060615983330d2a49fc9aa889f1022044417f86f922de4aec09f80430dee18242fc84f7269a0d3c2c2841b036a05441858307073248dc3da829723ee21440c086270e0e19b4354872515ad0e6658b8b0715be29941e086a901421f22183c00b13ae0c1c33686a909ae27a423489e6860f0c1c1cc843f18bd0c1e5048a19284e26fa159c3330d2a1bdc2f9928f02220bfc8b7927f26aa01645978aff10260acc1ba8306866704441998150867b2bcc4eb8b0715be29943d88b42805b09e4016433380b20c8e299831f8a762c5a0f1c1e32012360a0f1c1e302de17a2187c5670aca448a180cac1083e2a8a17fd34d0d2a1be427b804325761b9c35886b50d661ba418783b924fe044428a830126aa1a6c09f815105fe0162180c13f0a2e16140db81090c5a0c02187c111269a1ba434a86e70d664d5435a869b257604fc02186f909ee49fc82d835d036e054402c862d05fe0c06299853b170e035464342ff8c5a1c1c427884b0f7647d414bc1db2556275c5838b4323d22c5a0edc74709b22c8a0e7c291045a2102088c3010d2a1bdc2fa86f9269a4d5408881db0096073c94286e903b208842ec801b10ad076e343829703b242720e7c111274a0adc09b801b0d6a076c17f80690af2131a088c3010f9a0ac415b925e80871a5437b85f5039e010c18087cd05620adc3734043865a1d140888815008506d66e08eef02da404a021c043065a1d1408886950dee17cc3c3934d036a0cf457f41b58e8a010c34a832d02221bdc2f98787269a06d4187833115d50c3e199882c836b0ce43ec4111a69a4d5434a86b705fa489c2e78225009e0a32021c32d23761d140e7869524fe4d5402186f70be61e1c2fc86f90a1e04441a985790ade1b9c37486870d6a4cac18f815112fe06d418383230e0211947698d57061e3aca380c1511bae415c1878fd48647054482c8de31fca0c3e123830f114d0c1e8698eef08ca438a0dac6950dee17cc1968787036a22a2088c32d036a1a5437b85f30f0e22a4088832d0d2a1be428786f70be61e1c2fc84f724fe4d541838b0b0d2616241968b070dde11244e88b1306521c043828322860f044419686950df2143c8dd927f26aa010c37b85f30f0e18242fc830706da209c02c831f0e0a1a1c8ab849f22a6275a413c82713ae0ca4579482788d21e0c98b870515fd11a61b687f90fee1eec3ea92bd02f211ba183c111065a06d49aa879115ee016419f8ae282230cb41ab8307036a1a5437c850f237649fc9aa80430dee17cc3c385f91152209c0058b5715c62c2c59f86ed0e021c14199808b08921e0c57b8d4b1a3e04443fb831f08d24d42413c6950df249fc37b85f3065a1e1c0da88a90a1e17e427b85890d2621ac5898ad7160e1bb4380870506661124191caed063e0c8c147813f104e47dc955486b8d2a49fc1969355008646ec0da8357060e4d3437b85f30f0e22a41b68111060a1d142fa886b12f622b49ae828c915b22b43238f6103224032456c8ad032205b474d48ada02a4cac80541119b0236e499583752452007408881911abd22a656d833f165d06d634a86f9257615e40da47918652002a3c6c79115a91d8e031806905191d1634a86f7065a4d3437c85f30f0e0d5417e87630f1a1d1440ac81500b11d169328151242a1d123c6c32d06aa0bf434a86f70be61e1c2fc83230f190cf619b871b151e0cf45b7426b84d647c460c426b84d6)) (q (ReplayFast.packedGroup 6 0x36a43238da08dcf1b9c71f46f3843619ba374cf31035240b2373c5c9202d1b460c781931ca9158e76186471d95154e2b185531ca51ade7fb86471ff917c676e86471db117be2f885ef1bd91ad67198f2503523fea359c6af0f89049e09081268cdf37bc752818f1d2d0c0631f8a9506022a6a058c0b11c7d19a62ee84a900d518de713862d831e3c6a312c197031e3e0a093c12502323cca08dc11b024e3a822f8c18f032a3a722f7c1911bed17a613282691be517963268dde8bb3193478145cf8e360eb22cac51d2299146e6c481671f250bc62ae85571bcd082e10582f08a0b1c6c0a444d787aa32da25cc44502e620da24fc103084e108c61c447b878a455222fc16302ce350a222d23b171910b678a8f8b031e3882188c3110342062c0ce8e008623306c0c481871c15086e2158311030e063470b41ed83da086a215c42b062231d2215ce1b1e1e06a47cb44259d220d72181c1e90a6e0dec1814419889a4a3437e43e3819232e21cac139019e109219ec44d0a5a135a181c0a10c6e1c9c181878b0bde2832188c18919250ae603282b885ff38747c2818f1e210b9e28187ea85671cd451442978036005411d42619d3e3b0c0c78df884bb107c39242498d4e14e48b641b186da20143b887b5041e0f9c11f864b1c11028e05181b081ff03fc9278187031e38aa10dcf970ace3f7a0f6c5570ab23e420c0c14102863022088c111200a158480141118ace159485b40ef81de379c6ab81651af103be0778fe902f63aca077c16102d23c22061d1e3018502be045860f045a0f1498b814500f31fe43fe87bb0eea46e41f4924b0c8a0b9a02ec03f043601aa021d34d26aa1a5437c86f70be6044403c850f008627644ef805d27ae1c6c4f1405d8d2a1be403c850f008606049aa800b0222274c1b68693269a277c4ec84f713aa01742518447185227345af87d30d5e16ec2de87d113ba1c6c23d89e280bb1a5437c80790a1e4d349aa92bb05fa489c8b592db06ba08941464043815e01e434a86f90a1e044493f934d00862c245768b0f00ba1c6c589405d822201e434a927f0df2143c58486f70be61e1c1a38a6115ae1e4c580404381de02bc02e86950df201e4287811100861bdc30484f724fe4d349aa808b03da0924194826119b20db49fe825c84c31a549aa934d24fe044403c86f90a1e017405780ef01161bdc02181ed04920ca430485f309ee109c12e836d165e1e1c1a3873515b5097611683e70f721ed43df87a922ce1ddc188824b0cd219242ca424995fe2bd457886b1084e0db452f915704f210e413041ed8a1e07b438d8af483db022c2c4850f065209240f6836d0e363362124c329045a182428b8c270e362c620f6c43903da36ec38d93fc83db20448a3940120fa193486640ef815e017434a86f900f2143c08880430dee18249a6935515f62d341e381ed16c2149c07741ed822201e49a686950df2143c5a680af15f61bdc2f98787068e1cd403e40ef845a16246138b1a815f017434a86f900f2143c088934d00b21bb407780af169a29ac59586350456307c58d40af8d2a1be403c850f015e044413c83e314cd03be02c86950df201e42878111052d02be02c80790d2a1be4287811124fe4d34077805900ba1a5437c80790222010c37b86090bf249fc9a69355015e480c0f6871b165507b6045830b09ee07b40e9871b03ca06b48b180971aae0c1c1598dc102de0d446c640af8de6016402e86950df201e42878111008649fc9a6935515c2336445d8b4d0d520db4045862704921ee43da87a9227a083c05787070b762d2c28b86b310ea455c84e88111b8a0d346cf424989ee47a458c41ed811612fc406880f0f7a1ddc24e85ef0491017634a86f900f2143c088934d00ba01645a4871b16a50176088934d16a61a5437c80790a1e044402e871b1691017634a81110dee18242f9927f26aa2c2c57b8b570f22022c3c3834714d22b8c13c805c830b189c31a89c681a714cc02c407981a6044434a86f70c1217cc9a69355030a002c4eb89df0b120f1403c89cf03da278c12e878683db4d34088935513be010c31381ed13a61a6c35a845b0a56275212ec6ef068e26e44e6822f0c560a443f992b483db04449aa800b0d2a274c299849e80f34d340889355030a277c4eb80d300f2010c34a86f70bf2016437983250c4e1a1c17f89d2830b034c03c811100861a5437b86090bf217cc9a681ed167e2d0c2c48b23030a01643799313064a1bb456f868714ca141413c822b0c4a2d042d985bb041e201440f8b16830b4d3408881ed168609745918b3f01a61a5437c84f7030a4aec91384a10b762d7c2238b310e3612e459e418584ba04440f68af3045a034c59f8b2306da1a4c2c480790d2a1be427b927f15be022c1948141030a1f047dd845f27723f0212ec11103da4d3402186950dee17cc93f9355168e1e1c1a3833c83db034c03c811100861a5437b86090bf24d3437783c503da016437983250d0e097431382ff164e2b6c1ca8a6285ff1a54299849f08b61aa4571425d96562b9c53586a9284d07b6069811100864d349aa81ed16562bec11683c7085507b6069811100864d5417f81ed045a097459387910855097611683c502221a5437b85f30df213dc2c4825d028a0ca413a88450c4e2cba12ec22d008619043cb866e83db0f1408886950df2) (ReplayFast.packedGroup 6 0x110e215862d0c8e1ef216bc04d24624a3a0a9c1531d5a18047c8415382a618040ad8d5082a71f0476140e784c21ba40b684c0809b039c9e2804c81cf0b5c0a9804d01ce21ac03740e7888614fc02682d700e605440a780e7068a1baa260cd63031e34ea16bc443009a14fc8a1857105ae15ac9c8840086b7235c7a542d785ae0134933844285af18fc0a984430ae60d141ad856b0be201349d780a905ad0d6e8d883bb23920d6a16bc34505ae17bc89d444382a61312202c6470c9a42220a9c1530ad6181216bc7910c8e1b9a0a9c5d1009a054c1a2926505ae110c0a9834522d61304202804c85af45ac26092f30099054e10284c125b61ac402694170e1e138c16b91410766054a260c4c1009a4b6c24944c1809a1ac4938941689730ae41ae449389c617b2181c33b06051016039804524e64e4216bd16b25e5027e3129016809b23e402685710ad6027c16b870909260ada16bc04d013e04dc2b585710ae623e416b840525de10262d58400880b169418842d78d621e1c2fd82b6813f013432592ef0ad615cc04f8347222203fc337817d82fa05dc0b28f88813f027c47c804d0ae615c42b5864b10d601949778311275204c488893c30d7a0ecc16b409f809a192c26184c10ad615c42b9863f0972191c28f80c90e8a101438587d1044a027c20444058fa21b841ab43cf8802187420283cf06e5192e02685730889013602685d18c7e15a68b5856885af4504387404d898a0b5c977804d11964b6c2e882ff069a0c422e8d2db11f2110c16b84c522d6013431f864b0ba20a34310824f12020d5a221c3d10a890b5e262804d11961ac48b5820511f24b6c35b82d708860ecc945870f069a1cb235bd2db098a1ac431f864b0ba20adc222464ba5b6131402688cb22d620620aac1551af905d635b88a3117a0564325415f9072117c0af81751a81242e0bd817d1ae124160b0816502c636fa2e2ce2f0b8a3f42462ceb502f235ea2e2c26d1f4102e62f985c4816302e4058462d918a24140c4862c920b389c0c38e10917f22fc78d8e27034e3f2245fc905117e3842482c1a103363d9a392c9050e49232e35893a92222006c07182fd068e232a0a9c35906ae03240a949058c92066c7be48f9920a15ac47c86fb283a181430f92dd10d602642f6490580861312480c70b0c0d23e62b992da90df4e2c437914691cb361c0bf900c8a3f3fe432684b98972147a406c80f101a4042460c09908891cb635b88a3030e1cb4393c64d0e4d1cb635b872d0c92230237ec15d02b23bc22f2c6fd0c92179246bc6491ef9232e5dc82e09033029c17f45f1876e15c441f84cc86b746c440c835a8bb317c432485d8915b30fc6198c3d0c5e31123bbc8e911c918de71d87770312061c70642ff85fe23e446588d70c6d12e625c88ad1d8523a632688e89183230445144b98972147a47cc64d05fd23be72986491d1523a6323909a91cb425c324912891af06240c3864d1c21232e32688c485ff0bfc4658189030e3812465ce3303363c92462cf311c7e066c7c848c1830e3df2325c5f10c96176222fc45f17d5147e7ee8f0102b240aa25cc17102be3ab207fc4b901fe147c92748bd91461adc45e81590c923c0a45fc19d1cd122f67d28ed902b23fda44fcf011bba05847ee46b7a05e1ada0bbc17102ee057c75548159e6a069c72146259b8e05b477945f58c4a227c70c40098bf20022249c4930be9203e40788151b7e056c7e148bb82d605fc6b5480f82ba05dc407484582ee05d46dd484182a211123e4c8410f910556422815502b6351a45ccfc71de205846e1460182b205b46b945f58bea18041ff41b3809606cc15848b5a05643740b98ddc9163058c7ca48ad82ca3e42454cf392076067c7cc469f8d421a8c34f8ba2913f064c74a406580d20192435c06300be132a42bc3bb0bba019603284ca897303fc78f445f90723ac40ad8d54827b04f418444458972111422f93cd1d4921160aa8ea69083463c6e1816d1de120de0b781731aa120b60349306904f0dbc972481582ea057c6b8480f82e635da406cd8b02ce3e523dfcd6702da3a8a2f7c5ef032a1efa3f9c01703b9011602280948fb33ba40ac8fbe8fa31f443ec816f02ee3c2a3ecd0e702e23bc23e8d0151d9605f481c47cd8be6502a2f6c7d10f9a17b46a1817f1d8d1f463e8817302de05dc6aa47d1a44205c40ba8d4a8bdb05f42f68d8a8f9b36042f68eba8f93405476581791b1d1f162e185c118d11f060b08d868f7f05b40b88d3c8e4b3e943928e5284af3d4484f82c520bd03c612b80f08073127c0a44037807200dc0198e4c8f17005c3c5452f8322063c73440278c7e4ff4211852e8047009401380231a891ef63de8187031a3e0a3decf2303263fb23d8ce071ec11e467238f39034e407a216c42d21523d9c161906a885b10b47ab82bf1e8110b616082c520c10c4621683108f17006c0ab46e98dd238fa3a3c6bd053900d601a87468eef388c0c78f168ebb065c6ff45539c2217247b340b98172154a188cc1b0622386c0d38f0e8163154c05e80b08e8f00dc0198e028e8b00fc10b806a8e5b3fdc7d281871e950c3e2ac830e8cdf1cb433747419e3a06447e5472d8e5a06240c38dec8e5b3a640cd8df0885b0c442168195032237fa08cc12502323592393c6471e9d1c960cd8f4a8e03087411182b08dfb))) (q (q (ReplayFast.packedGroup 6 0x1fee3fd814888071884078840290c3145437d485780861efa18bc6f1062d211636586cd215520e603b83fe8e271c4c32f46fd8dfa05740b18eca8dfb3ad40b78f988cb73f1c37e9014873304dc98741b5836a0e646c6816f1aad17f62fb85fd0cb520ce7dc8ee502c236da40ccefb02f2373a36dcdab1dbe05847d745ef8bb217bc2f244ab9f12067c7944417882e27b2253c11b024e3b120cec19d1cda3dac0cd8fcc833b1b6c715819d1c29127e24f84ab094e328c2118c7a8947206425584a31671206659084a716591d063a08f932032067479946dd8dba20647b4819b1cd520660ce81a11c250c3e1878818902b159440a430f861e20ca40cc30f2066155c81447c58f8a40643e28f930342390236ece291f96069c78e42eb8aca2062149ce6f1f9e066c7b641958526012a0c5c19503160baa0cacfcf032a38b236bc6dd0dae1a2a419c5610aaa40b240cc5551f2d20562b08f908fc735d47e082451f4d1d068c087408f8b1f147e581891cd51f462b38fda8f8b062c0ca8e288f8308cc66a446188c22b0a3dfc14909ba1c5c26b41918322205480d47bd9b0205a47c44467a70217b2230c46708c2118c77346ab995e1c5c65842418482414435590828f630b741ac425f850e186c41a825f0fb608c40ee47af80ce017c220475b8c3a4e8a1e3c3c715f51c9e3ad8102867f0cfc3d741af80c606ba2c1c5830e4d1ebe8d6807c867f0cfc03e46b18d6a1ac2120c2411b46091c8224791a142419c1618f62848309141208d908ee708645174447888e20ca3aec5831a1d14d63ae85348aa315443b9478780ce300a3b9c7730aaa1564818475d8aba157c2ad90288aa315443ae4773a256159481b475d8ab6157c819475ba2b633323a2c1d5015a3332396cfcf1df205846e6472798ee107464e46b586721ad2392c2110412080c81f45e98bd23b541338df68e2b05b40ac8d788e2718e4379c3b719791b8631d87e88db706840d38f1e83231b6c0c8818f1cd91b6e7b581951c290ede1dd83b70cc11b562fb85fd0cbd1b4630c865e8d6f005c69646b586822a3a358cc2f066a2b4234ac71d18cd189662b86f48b0718942c1842318751a160d18e388c970edc03644fd89fa2f2a312c4270b0517ee7e48dc702c23bca215c149000631021bcc3791c7a3cbc0cd8f8e86f30de4712818f1e310de60c481871c1d086e10d842b06f2064c3ae402f82b200ba2fac71d0e362d8a2f7c16111450d6e393835a8b6f4fe40a8449d8a161272155c2ab1e4d086e09f821a8417048c10541db89fe076a0e7c331039d09ee101827a8b4f0be44d745958a621d6a090c1331001046e090811a8b1b163444a44f1889e1eba1d8c3b109e1132637784c88b07325c20f8c668a3f0d0419c877289f34f9c293859489cb2ad403744c1819e110222fc14909f21372221c3b3079e4ee2208c5d902f61792197c861082230c41978bca8823218456940b98f8a02e20bed3610fc60b820bbc41102fa05dc763815d1d6105de0bb816b1d4905f6208817d02de22c2208c4111d7605dc776441182fa40440ac8fc2881322d442288e487e3087417a43c385ba17b20afc45f02be0f0c6b5817b1d490f0e0b481651a850bd60d981e085af37ec69e81611c55035e0b2890a817331c4635404d809a02e42d281370f9e18fc16b83c302e20bd406b93c5238e110a1e1c2d7017204dc17a863f009a1f3c42b80d7278a169439640d785ae02e4262857901ad0c6e37c86fb0cf6227206bc137283a03f205dc411222502e605c804d0d0902e602687cf017202ec18d83f901ae4bbc1e1863f0b6e17c432386e904c205bc3d8431b817202ec06b80c925e60f0c02687cf0c7e471c2d582d7088605c61dd91c88177013420480b901ae0f0c8e3831b07e202ec0b8431b8786130418d4409898202e406b83c3019201343e7863f238e17bc2c1871525e6110a06bc3c30172035c977804d0f9e18fc312431b809a160c26240bb881202ea06bc04d01721ac4977928f0bf64a5c1e1863f098216ac2d3851f00e61b6c06b8889029e0c6c27286d48b570fe42d545a781724bbc1e182fe898301341e180b925de4a3c2fe9297068a02ec0b8c0ff0de605c421540bb80e6054405d814c87870f0c0268600878717d402180b9009a0f0c2bc84c100e610240a8814d07a202ea260c63f008601343e788570b4e130405c45f5809a1f3c021863f0baa02e406392f3009a010c2d384c1a5de1302062c5d90eee059445140b9809a18fc16b85f5018a04c488886bd0e1a132c1d980b8818b0b5c43580a7018a0b5c26285770af2013431f864a88130d1494e40c5809a0b5c2fa84c50812031426144098276169c20440c5818a160a2fac04d0bea1a1686791108c4b215c28f45f585ae17d4312863f0bde01348e3864b8f9e215c2f8864701cd189602685f50c030d4467f45f5809a1f3c16b863f10d6215c053851f009a0b5c262863f0f9e215c2d385790bca17640bd87768a3f147c32485f18bea4aa22f7c3b717b117463de88a88ad315a438844c19146130439288ee8ad31c4c34391cc805f05b401740b98bfa17cc05c84030aee15a228fc51f0d6916ae2bb84388a3f1b448e28f4c89871a142618e3503261efa261c4c3032e064c0b88dec898735740bd92088983191c32691b31e9e06a472b42d78d2a0b5a208c4111d0d) (ReplayFast.packedGroup 6 0x1c3ca0b849b231a0ea20c0c111000203344798e910a9200248d88747240e00a48e492ef055e05448c184c105ca05240c08003155a049c39f85c485cb054436e8561117d08c606691e482230d5c004c00102a20d44004809102ee0324088809907fa152438581bfa7361ef2088c0010012054408880908013000401481bf0012080e15c80fc8013187c43080fb01fa007400d80670ece0dcc1018008840f24fc28d817302ba35d20dfc269000204462a4870b04aa203c37d4029800205440888029012204862a282070a9102461a884448053024400082870516024c04c861900521992088c11128061522088c15100020a2c8f28287012209a41cf92dd0c2e1994430867d01f6006c00a823b0c0e0fbc49290db0222056c28d86cf024104f63678fae811f20b409e4037867e0cdc38e871b0a0e0cc45e54001846206fc047800102a211142c7834f019e2ad42a286c3006e46c438782e50f9a17bc08183c711721b2c9de8944806f054422280cf1d2207340d785ef006e257a118c1bf011e00040a884451d2204e42a49403061106fe9bb808e81d70be42a286c317720ba2048c63b0a91023e00080eb0122023c0df815106ba1b6c06781af03ff17bc08183c70d9a22e20dfc09106ba0d5437280cf0a921c2c368408f811e0242097c1030d9e1b72048c12f06ba0abc9038e910122000426081510bbe17bc4b1412f86ba0abc7488549012203ac000815128061b6c17a812f02420522097c6cf04821e32090cb1d14da2ba43c98afc81d700040364091a3ca0d72047c05f01f901b621281cc806f17bc3584001800204842a48151006e255c1ac8177068e1c2c55a841301324c5433e927e806f0d741aa92cb27ca1c2c30e927f005319f49d94001824215240a8823d25de453c9ce94210c3e19fc34084f70a2a0fec1fc83f30122023c370806d0b1e0d6437e80b1068e1c2c4a089530c0e00a420181750cb608c43b98103074a049c07584d3025e23f4248830921b600dc0ff8001243a06fc256856302c63e4a075c6fd0cb60e940ba80b101d600d401083672712046c86d8725000101b62a494210a2a0fe4370809125de04840a8835d1d22481c03688f30bbe258c2ec835b1146066c0b184051cc1258e081812712c625a60a18141181d258e73e85610d9e3eca4abc0c70b1d2036677877702050486090937706b9043e4ab87be81c7043c089801b01c64d02392c72524391b6e40686da92bf0f1c4194917880a437c32490808247048c48b495ba73a187c8ed93b2916322c460949578bea040c38c8b608ac73afc7608eb71d96158c64c4953844e177c033830892a33b846d681611f61253e7d88ee102c6427a4a6c6fb0dee01b424c4935a0d22d8a3e8c6610cbe0ebc31c838c8e9308cc209426780861d2422f85f504cd141661b82bf8e2e141212bc2bf04ae3d7416190648edb508437d861d1049099e133810284f724d464d42678e321c9a0adc5670aca376c0ad87d084071ebc07e41eb8406099c13d81eb0eda1e124a4c061087524369de830e918b17e491748bb9b92422c121905491171b54a188abe901f4e743dec0c90f792036406816702f23aa2406cd4902c635ba160c8c502c6059c6ac42bf84ae0b0415f8f3e8f7b24448ba426981fa03ec02f838e84cb3b7c6d5817b214505ae0bf816b1a8104a613281291afd09960ae81731add04a60b38f8682470994134411f8252048c77540f1826a07f2000c7d90002057475340299a4203c44454025804a1f64014921c804b3fd475d80252439046e08d811e88af115c15180ea894f19fc24a44998cf619fc24c440f9b7e24347e1440ba2423c04232910287433c2c8968465221d0e7e406880f11761ef2093c003196d02ee05d840b081e3a0208fc127094e047c74c439d873a0e7c89283a1220124d649a8d5302b63aba49ac16d02b235d2014c02500523afa3ecc9351f091bf637e87d8873b0e8c1ce493fa01e24fc7e0488991122fc23c6c9cf13a6278405689cc874f3bd40b18fca8147028c194878c873b0e741d2910a873f0e7c1d391068ebb1d7480749459f8236f40b08eea8fb31f64806494180a60144184493f82b636f2134c2691c9524de7df8ee902c236ea49ac1631d7124be0b38d868ebb3bac0b68dbc8b07160c3ae46fd8dfa05740b78eac8dfb3e440b18ec28cb71bf432d4929951e2abc0568a78924b25340a44921a73a45d248ecdf502b2387a013c02727f9246ea1b921a9233438c23b8f64922f4d7c72849159f8a3bbc0b08dc0804f153c01392a4922303244d69314921b0584776490b9dae36740b08fa29203058478248f980c60252477c71700b123965948089015a2b9246bcb2315e602b456f455f995a02b45d5455b8ab6157c6c4817b1d89232e8da849c917b05e4871450780b230bc38e8c3088f3141c2848c4a88e711cc23c8f62916b333463b81db1a29136e35384da9093199c14a42a1854236da26dc6a909b514ae313852a8ee308b492587712262459c42440798c1e08b40a28c630a060f14045807884eb0f1413a8329062d02be28080ae916333f40568bb09153323c0568b86815f0ca4057489d96460fd451143178cce0c5a295c6a70a56116a44acc3d015a2dda26dc69d174d0c5e339866b0cea0c5c26d4889993e32140568b9090d701ac436845c88eb436486b84751ebd)) (q (ReplayFast.packedGroup 6 0xf4444540b18ca22a9a04fd10d00f9020e6f089011fc501be2d7806f013e0004058812b259203c4340927f010503c6964839b064a17fc11c874912224f945bd40b1800201bc96b4083a59602648a38b7a80df027c039800100de3a4406393e301061d2431086fb09c60efc98a8761054647640ee8351108501be04f8001016203ec03780f1284103ee04f8001017e0d0c3d840b1813e000407d810f0162506a087d41509ca0d5a037c2dd16f601ba07dc0bf10220b74037907f0c32018c03080ea81e306b406ec2bf00b1027e04f8001258a007408740b5819a0a3200ec01d013e4b14000401d813e000400e80b5046204cc07c82d50546231419240b58a96000404f801d016a0c843408664816b000404f93131d224b249038351016a115c08386650d02164c2a48325242221c42ed850c816b094409688c5259a043200ec09f088a4ddc06e809f088a4b74103800126264b2420b811b0d9e052404791fb24aa43e433280fb01fa164c00e80b481bb027c22280010a8e03741ab86d32179037604f844500024b2406e811b069a03c485e850d2599046e0948b3281bb027c22292dd040e1b3c2518148816b019c1c64081810213ac0a740b189c60dfa04fc09f000202c473f80590b9e1efa058c4e306fe048204fd41b0002141402c406d9e0205e46ee403785be365c0fb4025813e09842e486e702da34ea004c64910e5000601b8009004a080c0008037001201b413490f9004a0a2c8f292dd073e1384332861701f64ddc33d867d0d02006c00a823b26b21634303808f03e218ec22f40a781461b3c85340a38d9a1b2c8504009806e00040368009000200dc012828523ca01b496e828721f2081c8a78c6f274203f441f91c700ce0ddc0478149085618b431b86cf07be04a46d5408f840e436c0ad88150ac224ba036d381006f00940368e91019a029c14680a7000201b401280cd11e600dc04792ef055e0d4c1a88e91240e028c2a191b10e8e13040fd8c6f016202d40bf86dd093e22fa05ac3a70446253a058c8bf016a095c135826500f9028e01280a3014f0004012808f050e4fcc8a3408f80da00940668e91011e0a34047802500da0d4c01b86db019a0abc47983511d22481c05891b1014e13042ee815d058204bc32388be8163023c01280a380da0334479835306a2453c33d868105c6099a047c02500da0d443d58025050e01b41a980370db6033415788f306a2481c0008665213219ec34082e3011e028c21d8160811f251441986cf065d00de012827724ca1db4932806d004a0334479835306a20004a0d87550df24fcc33d86810f7e141423c82e3006e0f32036c08f0002009403680b118de05dc17480270df902c60bb82870a22451a047c00100da138c0b4406d89261112012c08f00da255c9bb802480eb1fb4330863927690096047806d000207fc0128ab500ea31bc04c407580da00940008075011e2ad40ff80dd06b101d60128a0e806b019c03483088053247471b402586b201b417d82f903fe023c000834705a20b3c0bb84e109be00943f386fd005231bc04c81af02ea160c01c871909ad00a60bb87e7118a19840148063066d00a63988863076e126c2a54025800207fc036817709be0b3c04792ef059a00d401482cb05a20d1c11e82e5060202c437e8c6f00ea018c0d793bd06ee05d432d839d0236040c10880250ace049a03ac095002e01d430f937104b50c06174817685cb0be430d82e50cc230ac3f485910c721a2c2a585a9003e1bcc3e8859285cb0be40f783f9002e077418941ff8002138c0478169a7e65084408408f80da4ddc047800105ca150c03681ff088a3a44903858f069e4c042608ab523621af42ee870f0bde1f341e38169128907fe00082e500da138c0ff8754811f01b49bb806d05ca500c55a858f0002150c04784450b1e150c2718c65252607fc89d81910ab605fa172c06d05ca0cfc1808e91240e163c06793770bbe17bc85c433f80da0c04903858f019e1b544628661066f16349da430180da4ddc22282e58002138ca0d810e83ff0d3c2f640b5a18a128c492406d86ba01b400080b527e64b2a05ac35506ba01b406380b505ca000406ec70b18de187c490406d80da0d7490380dd09823a4405a93830bbe07fc36d42f58d961b3c857415d8db625140ae893685d30fe421c4265866a0c020bfc14900061fec19a8bf682d3040c95b8126816b0004172835d240e02d42a192730716217498080f51d221adc2718355068e11642ee81692842020a0b4ce9103ea481c260816904ca0f1c2f2817f0eed0996132880d0822040c03e86cf0f2105a674881cc82c305a40b042e581ba043a111c15d117d06061fc937281bb02d41ae92071d220004637811101ba33e20b4c95102ba17ea0b0cfcb1b92058477a415d8d9e23da09ac0d71a9605a475541118f0e0b52083d3bd055d03ae32f80dd8cc2032631c85da816b0004271941a805302d43ec815d02de3a9a004cc6f01f64d9407e400182a20004004835300524ddc2224029800200241a6854900521eac1f1402982a200040048353069a088c2a4802902ee46c40648255050e4bbc43085d507f60fe42a28311020e23f424883bc805343e485e81350036037407583088013000401481111d2203341468111000203344798549001200a40c082af229e187c33d867f10c2) (q (ReplayFast.packedGroup 6 0x2c4434e92d514c1046e02c84f70a1e144c05f844906ee47dc42887f90f7614cc1e293530086069424e8b55023629a20d2c00b1ffe2782093c513024e05869a98b02824f143c9a98b2309ee0f14299814309b247dc428935300862cb4531811b8d3a4b52069cf971f8a05cc0b78d7902c23aca012c7ad004902fe3d6861f04664b5c8b9881700c2087473340258fe24b42003c5130a1e00942b680bf02a2010c27b800701a6046c38b8bdb18b214cc0a1874507e601f41798b0e82372f7462d8533034a0fd458840d382a2010c63c878118ba312c0a1925b18aa1b0c054c11b01960bdc8a7919f094d001e0a8804309ee001c05480d3181e0504081811b0e060bda069c0430286054420d80d3078a040c08d919d05ee4bb43fc861f07ea465c5a940d382a21e8c3a18cbf0ea6034a054c0430206333467d8143089246743fc87f710161f5466684f7173e3452003c151008613dc30680070e2e02a46088141024e32c49e98cf506da3eea093c32904e902a620d8043028602a41e2841b0086021406582f707d2453c3da919f0cf619fc8988495233a20bc65240a98286054411180a9078a46743fc87f70ffa1eec3ea91b907d211bc61185330fea05cc7cb40a982a24e141ce400782a2010c27b80071966304c0a08cfd0836046c67b8085263a0db413740078c1a054402181430152046c1e2841b010a032c17b83e9229e1ed48cf867b0cfe44c424a919d000e329a08dc2070d961b3c093811b07721e92069c3c509b23e5c3fc87bb071a0fa2054c043015102fe012856d0a26143c64480bf059a06d402c804301a62d1438b8b42859b0b4c96b82f6817f4e049bb80fd25ae12e2012c5850a26143c27b802524ca02fa0d2c413142a1ff48dc8b5882171ff48dc8b591ffe002a05fc5850a2e02fc085869d034a0b3431a87170d6a311c62c93eb0e0d0b3638b8a9c834b1a740d286350e2e1ad4383884b23ea0b34607916d25b10b361e287830f4613620d2c717155e2ae47ff8ac68217145c0858c5d17be2a846258143066a4aac3fe91b90f8e34a450b410b817e145c0858ad1199a33ec61786b105c61124117847b03e23452085c5170c1a042c31581a518261bc40a0822f059a0b3c64841a58a2e050c1e284d90ff21ff48dc862b0c1a0c6460081a50ffe2fc218cc22f256a19d432c410b957a2acc0a19137159102fe28b804325ce040c05480bf153e2f7462d84130ffa47dc8dc8851198e4ad205fc627008602fc30686270a2e010c0858c11028208bc647841f059f02841e08d27104109d651f83f51689042e3068517078a050c26c91f710a24b54335874f17fe096c3ff8bee817f2a4455d81e313920fd453640a999fa31e46678ad31862050c1e282670c1a1124315822f10924ba2012c50f0086144c13a82cf25923d5405f834323fe204405492f525e20d5c1ac810b05f20092167c0591912145c02184f7080a0c9c081862707fa2c4416786a90f662e3c1638bae859f189c383840d109e1eec1678c8f063232c2167c6270e0e213c91e845b059e320a1feca7b0d520ff213ac50f0086144c13a92c9017e0d0c8ff881125ea0d5c1ac929f05f2471c012c7630bbe009213ac0591912010c27b85170806101431a84db064e1c1c42591f50826104413a8cd6882731249568c5a88232d14226883a84eb509c0a18274881b33d4a138cc08807100c202c7170359100e1938103153e2adc55d852b15610ff61938a9f1576116c55843fb88ea11cc48c43f9868a15a20d5c1ab1f89007e939801e85970b2c367842e860314ec180439d8a660e721f9cfe50d9e3eda07dc5af01f504be2d7812e816316bc058407b8b5e01ea1f7c5af12210f8e2d786d687c316bca1443d38b5e45d21e8c5af27290f262d7873a856f16bc15b43c38b5e0f2216dc5af05b50efe2d7935880ff16bc03f43a98b5e181a1cecf971af20e360b98fc487171f14414874087132fbc3e58be286ff27244dd89c10f96270a0eac1d502050dde0a1941884eb2ac4652834107c100963e481ad0c8e00920f1c14504e9007e00c801f07a6219a094c12903c50d9e3bc879486b7162433b4029888a01c4014433f894a20c4076827a866f074c394432f86720d0454843018a72321a17dc14305a1029e17a884521ed028e05180a721c90ba633784650c6d075667d8bad03aa303a172c143067a174c26c83c518690b8e28b81430ba613641e28c3a85a33e347c883df1ad50b3e20f8414859b317420f8c9085970b2c7ac81970326384a165c8e120650a168e3862c825304a40da426795a60cd461842658dfe147a0f9c38903e5098632d86470df906ae255818d03263c4a0ccc5af0baa4c3435c93be825306640d5812884b72fbc20f8bdc825304a471b41a597e2107c5ef418b84b6062c0d281990356386a0c5c25b03163e5c0d08e4484b7096c13086851f1509860c681971c41096e0c5901c84a30bcc0ca423984aa451a03cc32900f108c6288875a844703b422240d18bee0342108c0b30819080e19886b283ff0f0c0bb41fb8a5210620f8c61108d105fe2718fd282eb19942ea416da76a0d720b4c579055d05869c7807104350576977821a82b70ca43b84127824e3f1a087c00f021d04be06583f9079104a66f881791a6d049e6bd81731f3104869a9806e821f014407b40fb8d864c9c24791a081e3) (ReplayFast.packedGroup 6 0x2242125c44b1911080e73f8202846b07a42d091e11055088e2b582038ade00b2097d3530c2e508414387e908ba04bc0e6418d850e20d48ed83c280571284026802b00fa2d0c0a18203031a284c1738a34840730141738bda831b08b4403879923ee2c3c6318b36831306247648df103463a920c4c18d1bfa0624759418d832e06346f741fb896e12ec43641cf8282050c60941bb8ad6001a0dcc72b06b906666028c0f17da056c04441838d020b820adc37b03f5042608483010a660422093c8a917c9045e53a8cf3157501e68e583ab022e49ac22a40758a5a14c463d400780f2001c03a802d0086143c9a9940311ae2d1208dd35315e5042e9a98b2280f3001c03a802d00f2144c3cd810b024e010ca01851326a6046a093c51302c1042e5e78bd12806010c5b287cb17b902a657e83f5140901e60038075005a01e401680a90a1e0544a0193170ffa46e43fb87d50c2e18ec3cd851309ee4d4c3a8804307a2042c574833f15b9042e0e7878c8153500c3cd84f726a61d4402180a916422b6c350844d0fd61b241c840a994562e6c6528329045a0cc4226852d08f501e603c8143233a1fe43dd8751059d01e69a98af0805b01e42878513005a2f4c61f804318b602b45bc8853160d00b603c850f02a213dc0548141005a042c0218853068e217c1c58b45094a2cc2085c50f195e31f455590cf068e107c19a856d1f9100b627b850f0a2601e405481510216054401688d700862d12016c04302821a641fa8199005a02b45d689eb03722ea2016c3f50086040c51f8baf005a2aea085c141008632c446b8043196232bc34c83f5113a32ac0cc81b88153303c5fa804318221a445f283c1083e302c1b6818280f3143c0a8851309ee02a408580791606050c0218127045a2c3c08d860f22362c042648b0c824f049c5b2834710be088c1c5410b815213dc289850f02a201e40a1810b03c60ca411686230056056c057839724de01f20adc15b03c6050c04586150376073c56d41bb878a1e5c3cc87bb23ee0fa42e986451901042e0a1808b0c2a0f140858449233a1fe43dd83e90836161428b8afb04ba2bba085c143021502a627b85130a1e054403c80a90086143c0a885130406433c88d834710be15b41c58b030376453c1ab85d5274209845874223979e2f742528bd08407010c5768b0302372b5c0568b10815313dc289850f02a201e405486bd0a1e054428990cf22360d1c42f85170ada1c3c2f985ff0c46010c1e284f707160b943fc87fd2372046c0dd914f232e0d5c2ea93a104c22d4a0ddc9e1094a275208dc143008613dc08589d3229e0d5c08d85d527420c641308aae815301e405441838b861f82054c0a90306050c8ce87fd2372010c0dd807d15d244dc57141bb828602b42588a6c8307050c0218afb030644dc5f482c71515060e5f7825b0ffe2a42054c14300861e348a7867b0d1a042c08d80a9172e2e141ad8a72823718343088cbe8153050c021811b0d460e44339844d03061504054858483072aa433b8c7a82372ac4660835b1905042e1e28bfd15062f84315853101421edc2e9407990a60fd403c810b0a9e046c1fa869900864ac42f981990286060c5b2807d16fa2e040dcc3290b863f1a0ccc199035e23020c1c127089208b4056875f0a2e14b49028c52824f050c53f8bdb067608ac13c92171799046e3778bcf188e2dd40a283290086073c1488f891a4a3f046248c430f2e46e436381b90d92202c33c82030b3a114411a410b93ee282c429804313ce02b450a407990a6050c03c919d0ffa46e43fc87bb078a0fd4085807d023612740578b6c823718344f289bb0c560c62085c14300f246743fe91b90ff21eec1e2810b0c2a022c24e81cf07d2106c2c2854100860e2420f8c2082174ac46768143233a1ff48dc83f500860dfc00584b103b6281425289fa80f30fd403c89e916ce2e64539862b03c501e60a183c50dde042c95885f31482050c1e280790456046c5f9802d1945046e377844d0a5a0cf43af87f917fa2fe431585e080f32a0c55780791551042e1fa8a2913f2270431584b1045e002c2f0879680eb39fc003c0070236144c03a850f02161dbc287851309ee4d4c0218b23024e2c1c19c81410c7e22dc4eb88b3063e2d145ac808b0c2a0ca411681830d3a1e5c0dd81b922da1eec3ba85e70c6a0fac125824d06d609f2093d3530a1e2bca03ac3f50c2e010c143835d0626097c1418817002e07bc03a410b8a1e05440a181270a660b34093850f02a209bc27b81430a664aac3fe91b90a264d4c0858aed04462742085c1430a664aac02193530ffa46e43fc87bb0a66050c167833902161f1c4f042cf878a4d4c4e7849d15ed09be29981430a2613dc13782cd87ea185c2898043050e0d7418980d304be0a0c40b856d002e01d647c807484df14cc0a1826f179e282c5ac83290f3247dc1bb84d90cda179c36c426f828614cc1e284d90ffa46e49a98af113a6088e19c87c6824f144c09383f51626049c3cf851302860fd418981d30b322d5a093c513024e06969a98b12824f1e7c0a19353233a1fe43dd83c513c612745ab411b800e143c289935302362c1c02c850f0a2602fc9a989d7063e010c5a2869d0dda4d4c59f858914ca18d496a822b109e401c58b411b800e0164093851309ee046c22493530a660ddc8fb88510086))))) (q (q (q (ReplayFast.packedGroup 6 0xec01e837883130f8c0fe40bb8176120a013c8230df6052c57e814116aa231c0c4850f0a222cb40a4806f162206f400f836d06ea06ec19489e103c62d8c3e7891b16b610e434185d5004e441a0f1c3390a4e3f5481190ed1d224f8c1a881cc83770624288814b118e143c037801f06ea2d545968b1106da05240dd8b630a4e434a0ddcb5502962bf437887cf16b629b41178631183e2c720c4c14b15fa05045aa8b45031205242898b2d162246740f887fd23723a145364189829605445a28afd0282153c0de851d00de3e5c9038fc52706041c7598fe502f215846bc81811fbd052e0a5805882e315bc0dd416f8dce14bc2a9415d84ca0d9a098c21b271e062208acf971f8a05bc0b98eb31af24e3c0ae402983563e247e2938f032e00a2086c50303c50386021800281bf038446f40d9825a036406f810c80bb0ee402e4113844e218a068c5191c2d01ae0e181c100d5026e86883df21b9023e516853b143101e64bc893911261654044406780324f9201cc04301360d1c1a28351007200ac0898115000601e4068802b06a20d1c01c8113022a0d1404d800300f2023c9b6876300ce508203cc6bb0e1618f431d8078822b00e4015811301361aec1a283510006054439182b7028205dc037844503da486c2d541138d760d141a88541026212ec0a882b7047101e603c830e81a3019ca0d408f8a6a019e00181510e46063c0a0820700de0baa015c067068e44448e38039068a0d440a8821b0e1615142b5804d23d6061ca0e9421078e00aa033c039068a0d440338545000e161c0a891eb28420bdc1cf406786a20d141a3803900ce04c40014067a38e153c2a2815104360454089911100360054033830f0aa24db49b7863b050e034411d83be80730d441b480390e16000c2a184c527e601bc090941d0872063c271808e80730da400191c712360da41a393f308721f3c1a68351061e079c10d82ab02e200e43748d2f278a20da0f3d1110726211a0b8c42f05961b340b885f0837f24a408140798f5e01e20cac71d00f9026e1a3834506a2026c0ca8b6b00862dc40df871d16dd06fe02186650cf606e6090921a832b061c5b7804306d247ac5b88b6d16d22d9c5b28143226d061e31d8665283619ec12e409b8086026a098c0070b01026e04d867b0cca0d1404d86b901121c241a68351026217540c38683037e30820c3c5d1037217c2098c09b0d7619ec1a38113229e0ae204dc345032a1f3c044870d0be60cb41a883470136061c06c827706364ac409892390226079c11c823503d2000a11cd1eb096e21bc04842359522308c0818bef014230320f4c71d15f5079e003807903cd04c609880070f5e079e1878003800605220cac195013506fe2e085bd18450656385834701b20d140ca92650b6e482a0cac35102ee02440c7c1bf07de08e20c3c0d924361224090879b000e482c0bb409b868e0d141a8809b01121f3c31e818f030e1f3c31e8103032a15049eb81e917de052411a878b0846079c142419582061f3c6038195009a04140a4823517ba109c0f38f770aca3cc20f3d30507720eac678418f86a20d1404d8089068e063c31e87cf03ce15049eb81e90f1608d41358439050908d6992806e83d3116420b8387104d079e3e7819503ce4fcc1358439050a138c26285350007000c04e41e7832a15143e741958c7a09748f594210ec60ae42658bd90b0d063e1a883450136022431e87cf030f506c12e812081370d141a8859b01362a4454585bf01862a3c2ea91c70be21c7454483690a822a1c542862f1501030e9a98a5e81370d1c2cd9183068a0d4413b832d0136308c2e6859b0baa1a0c0ca409b83d20d1c2cd9183069a0d141a886ff04ee0cb4061809b0e5609cc0c786cd1e7a061c7ce418f8d9a3fba061c63103d2166c13b81e70d9e1b34139924d032a206c39780c30456063c7f88171050e195495889ce831f098c0c78f3f1e863d0419581710ace1e7431f881d0e3d079e7f78e49031e3cf20cac1e9032900b61a3834506a209dc196805500a600f401f84a9005a022443d88d103d2010c48385db11f616fc0cac2731fe6063c7a3402d869a0d1c1a28351065a010c25481e711b600ec01e805300aa239c2ed88d90b7e17c40ca804f00a6238c146871d284223542b5802c83cf12a4021823503ce226c0568882846b269c056895483cf08bc14886ad03d218c4061877d0ef61e248a582c923ba00fc01d8759033638c20cad353269a22bc45080ad118d03ee8f580be81870d5c1ae832d248502760618cbb013a39fc5fb40c38dfe03ea04ec2cf196e0b1c55682cd013a2e541988291059e32dc0f38ca1032a47740618c7e83cf010c0a4809d172a0b3c65b8331059a08d465a87cf0a2e08b40f38c7e859b2c9434c914f14490656592813f028e13c4654409d813a03ee16782cc813b433c592834705e6027407d85a503290b3e9a98b24859b0b1c65b41e7814205040f342c78c7e215a141d1b50bc509f68a7800a84bf010c6298a9904f2315434e8c3504be30f413e8c51283613dc2878407189909f613c871718a909e60218e7f18a62f4444a88531609097e627804318a6097c0218c531cfe2f4444a826f8086214c03790ce84bf1c6462a425d985a001a12dc51308661b143f291410cc218e49d883b50032176c0308092825f18e4097424d886e) (ReplayFast.packedGroup 6 0x3e009801d009e0154220400d80860044009806f0d32003c006814d00a2013c0e2927f012a0812009c03f0022013c007800d002601540178fd30102138c0208571021e0dcc02285ec808300740278055008e161a017c04100f211c401f801100a2013c007800d007600f40dd80bb25a24b5c07c8093005d010603c8471007e0044007800d029a02ec06880410b0d0346008803f00f211c4007800d029a02ec0278013007600f402a8513012a0dc4087863703c609ec337846511e102ee02880550ad6043c265815f03f24e2a017c66f04f600bc23b926280f3004403c803b007e00f405d80ff0ad615b4027800d002601542878513012a0dc4087827b0cde0ba4017894b05f6243a05dc011003a013c02a8fd309c6011c05d407989ee01e405d803f021e05da05dc03f00220074027800d1fa614f4496896d23d60254489841f081101e600e804f00aa011e8f5843c808300442b88047003a013c020803d00aa10f442a867f0b26346c2a64047807e0044007800d007600f4254853f0a82053c0dd8239008e03fc2808079128d011e0088541095200fc006800f0a7e053c0dd8047009a0074101407980221504254803f001a003c29f814f0376011c0268239003a013c02a84f70a02161c21e81f91256255439f862e808f00744b681e7127900fe008856f0aea0344023800d001e053c0278051003a014c02a80431cfe19a405d803f114600e43aa403f802215bc2ba80d1008e39fc021801d007e040a023c10f001a003c0a7804f003a004c01d803d00a60154021942100f20dcc2ef8093079e011c2859253033a227c4cc835111d1034600885750ade15cc29f810f003a013c006801300a60154021941d28420dcc2ef80930462011c03c850b0742102c32388c280f300744ac89610e2e2572023c01d123e249c38b8922807f00442b9801d02ae24f2008c041007a01e424b801d00a2013c02a8011038a110401f8047061e259a023c5370a4224ca01fc04f00aa0074008844100a20714020803d00f2125c11e81bd12ce011c499401180a2013c007800d23d60254077822b23d6015400e804f087a03bc073804700f200fc01d803d002208ec0688e171e8a09b443f40d180f2010401d81a701c9004602780e701de00348f5809500f2010401d803d07f600440b38d69033634fa008c0e701de013c1a8801300220034007801d00aa47ac21e8047090203440a68fdf0c9a3eaa068c1b700260044006800f003a12041a1834511a618a406a8942808f01e4020800f001a00ec01e804701a211dc0828e830142066c0d38fd9047605341a1887881cf03bc02a801d009e47ac21e8041007a01e424b803b122624b44b6841f01ce3a22077c041007a01e424b825d06d203bc2968537126103be496853112c9039e05088868177050c0a088f480f301e405d805100aa133c15484c6817702ec03c876900aa01440fc84ca80f30074028804f0082003c006803b007a014c02a814f043606dc0e2857d01ce12a486783f900f20474103814103fa4d2c2108669021e00e41a788a30096230a073c00d009e014401e803b001e053c10d81c50af2039c52b89430a62261a073c10f009e0144006800f029e014c02a80ef28421cc205dc051009e003404a826501ce07142be857904d60844006800f029e00ec020810f01de295c4b08943130e13fc05d4211801a003c135814f01ce014402781c50af206dc25483f900f20844103c01d009a081a135c0e700a2013c90a81c481cf014400780f701ce003401e803b04363f4c02780950a1e130a073c03d0076086c7e9804300a2015407342658086014401d803d00aa248c132821b1fa609ac073c4cd089e039a135c03d0076010c491826504363f4c287803d0076010c4918265001e0034027809500a203dc2614265803a247c028804f038a15e438b8927009a08462428624840f25b444b82071279039e02a801d009e10f401e803b001a025400793a501ce06d4108864e84bb29f44a1853712e508f6020803d204e3cdc81984fb241d08ae07b81b48423149c29d8932840b03dc22241e38a9e00ec01e821b037619bc31b81410ada15ac017815305a23e4c5c48e1b04223c3a00ec051009e0104007800d0022014c02a81e30086506c9a9825d0cca03e4049867b0cfe1a04115834322e2176c00e850f029e0c94048850c803b014c02883430612003c07c804f008201540e2801d061a000c102844506ba0c3c7e9831d09ce0efa115c04300a2013c02983211e5a3f4c184850f038a0d5a0f1c04300a2013c007800d00764d4c07c814d04ba024c11e940303c6216c132887b120e2424044822b06821a742c588ed0a76028496a9251109e00043bf867104e223ac13b825a84cb21dc46780270c6a1a748b6853b1155098e38c80e0847b09749a9823d10b509769a9800d0022014c8a79421050e4e7c61581ef039908f69a988a126a62294194805300a20c2401f803d04ae4d4c027800d047a024c029800f029a014407c805501220d2c25485db1a3108ee020803d21e23db423b90f4847325944bc837b126108d644688970e3a010c44d4157920612a44d18041001e00342a0853f12da26040ab837b0c5e051c3658fd6840f0284020803b110907f6020803d0a820bb20f4c6bd06920a6c79641e786f6268a0f1c041007e18e41c041bb8082)) (q (ReplayFast.packedGroup 6 0x47ac28783d701621b3416040578c2e015a0b5c17102c348540a8411da8360122080c1010d823972024c35306a2012437c94210cf61a04a0282e080930d441a9804b01b204d48f581c101fa05c42bc850f02a21b6c0b0828124f200c48a7861f00f60ea433d867f0d02021c02482e1232a05ac084811d0e5a1b3c197826682d70a7c0f9849482c302d4112816103460f1a0b0c0a3004d04d667f81710ea9039e09a840e81b3012c1a98351043a03640be914f0d020aea06cc04b06a60d4433d86c30d82072c16f91350036453c1be40d782c2035c0b5813480970d4c1a8804b04021a24128821501cd012e0e0835306a203640d381ad0e564bd41588253109a012c343871102ba06260c482d902f2373469c81a91ac106b60d68351236e069c1a980d902ba180c0bf41ad86a233fc0d3c69902e21be2050c1430282304204fc42d0142191c04f88448143028417a86cf20c60b147ad41a3804e059e38b80b79026309405b8c1282c7054436d80270e2e1b3c59790410105049686290c31dca430485f812502c60d7c17740c1a5de0e7c0b380c1055a4c420d0c141114d059e0d0840f120a059c6aa41a19d6235dc0bc840e833f0a64152419d8af60b520cdc801032347ac9f1401d844a00720c4d0c91eba06a472f4187a15a06a472c417f852605be0b781a3033e382a0b7ce2103523c520b1cd01217d05861e682d7081e06846bb81791d61057e27f828324f9051e19a83cb0a62051c33b86730cce19ac33a8ce082af15ec003405b89a202dc02d8059165e14040a1804302ae01bc26e815108920ccc27c92ab1fd21fdc3ea815f03da0bac7cb843103021c54236415f820e24d47f24157a3d602da0a5c1091229016e05b91eb0086016c26e40b796262cbc05b820f02c2201205bcb13165e02dc3fc883c816f16ec59783330c2213fc1b683c51192233440587bb097e0f9495e820d016e0e940af814b0eca1ccc0ab87d302c344c441e415f965e0db430887bb078a13fc1f2841b0b121964320862311322d820abc44909fe0db4237812508d5052e0e4823f03ad036e08082e0817f010c02c808f017e036c12587171659036e047804301b902fe02180bf07aa036c095c24b004d036e477808e817f016438d808f8086023c8f5800300b2010c1d6805900864d4c38c802681774e0c9c08130811f055c73f812b02e2092c08780bf0f5a077c06d80590086057c332867b0cfe1a041cd814b0176023c2998161004d023e0478a2b143227040a181b50d3a06dc055414b80b2010c0a5869d02c6275c4dc942713a1058e332867f0cf60c8c0b0c1b5060e15e40e081c306a60a2424a88630d2d057e5958b43161e277c5a98449078a050c4658ba48257055c1258043283604ac081813f16862cac58784490a022e943fc87f710161f545cf8b5282af016402186e5075a135a06dc0bf01b639fc08440db8f5a010c06d941b0c2e4d4c33286e5021e05c433d867f0d020e6c0da85790382014408e8027036a057c48a86cf0d9642940ab90e882bf057c6ab81670d9e1b2c7598ee302ae3c320afc16302f235e436786cb1b6637ac0abd0b3069e1f7c0c4411d9bc622f478340db8086040c64480db00fa2d0c0ab811d16a5055e040814d8f96097a08ecfff1655043e96e9383000d036e02c804302061a743d6834325920a6c7aa84bd25061d2c09f85f903be036c430915d0cf605c40da87df036e50141838a1d0156271a085c3610b6103fe0a185a281f31424285850300060da404940c394be03e40618a8926a603fa061c10b14fe297c07c80c3151e0fd422589bd15062a1c1ed8a8a8217318452f41058d7606e207fc71d151d03e60218a9081df058c80940d580860afa043c67b010d028685d907505863e0204ec67f0cf60e1424a408181aa010c624808101ca01645e78a971896027413c8c3301420da442f933701262dd436f8c44813b2a5c0728059179e08bc2388c4b01de0d1c5ba80f9013a0da4049852d089a1d7c27b941d160503e60218c490e3a0352077c0e50086312c8d88c4901aa31142e088ad06d20202073c2f323a60b7c36185a481cb035438b8043189103560b08c4680ab05c4a0d405180ae18e4028806100a9015e31c843500ad024e049941d1645024e08580431962024c0218cb119560354659802b195e170c05d8bf50282088c05d8bf5219e1f3c5558b9323aa32b2015c0430c761e6c48d87ab0c2e061c015848681ab010c08586aa81a32314029850c8177010c5918cb126a632bc73f87171965024e65780818e3a0272035c36f25fa0d72006c00d00d501e600681fa803f003400f4055801a0932029c00d07290146006886a809f003439e4047801a12ba022c00d0851010600686be800b0034002403f801a220201ec00d0cc500ee006887c805f003443a402d801a10da010c00d054d0076006921e802700344364011801a21a2007c021001b0074027805500261104028804f0026071400e805300220a341ac800d068a003a008c00f001a0d140088051009e004c0e283588023003400781e9095201440278013038a007401d803d005a05bc18886eb1fa600bc147844f032208d42ae89671266263418188d4801f00340278013003a014c008800f09aa00bc96b828c80230034028804f00260714008801d007600f400784d5035a0bfc017c17f0021) (ReplayFast.packedGroup 6 0x4b2c9f2861d1071019e22180672721017e02e875701010176a1083d9002206dc019d41d0066119c1cf4033a83a204413481768047507496e858680230044021941d01f2506c2858b2f004e1c5c59540118022008c019808b010a506c00080430182507402f8a2900da033c04184ef00f638ac7d486491fd64cb498685d51f3601742cd8f9f038e07aa041c57500dd01b6514800100861ddc98681af038a01b403d836914561c5c516407b817e0682036cfa90c9a3f7202fc0010086002c1ec941d06da4e0c77e8edb27720d8c99593d306ca020c06284f30012017c7f5403380465074008808b0066010c000941b017e016437c915d0df6061433d867f065a0d0c1a785f30bee13b428b806f0aea14f426d8707109e202c0368a2b0e2e28a2036c00b07b2083c2dd86830eee01b40858a5280db0db485890931276443a019d41d07b2054493983750086008c07a8011010a000437c941b0df619fc2fb84ed00de15d41ee809b078e193403640238022008c042941d08cd008e0088085073d00461ec80110046362c40881411f29008e18592cb01564b2c04f941d0616010c965807b1bba025c05a853d06d202342b98de10746153c35b80f526b621740ef8d55004634f408c8d9306ea00cc059809d000211946d28b2f0c9a082439c873723ae1e14319824904fd02d6a0e8043259601ec6ee8097242a0c2c055c151013f05046bb409780de0bc4001407ba596507406780970b1e01ea04bd2cb0afa37840008da5012e37a4a0d8008812f5074029807b812e36c2008c3d9283a506c008809f259600046d280430c9219346f48ddd00a636c4986807a812f025c03dc2d50afa01ea04fcd8b05ee2094326902a812f04e409d8db100f701ec6f0406380c6018406780cd01d501de17b914701324e34330806300c20322008c09f002202fa02fc1431479004604f83d903ca00446c592ef1022026404b805f00ee0ec2008d2cb1bce004496584eb283a1814081806f237e15cc59b92e11655027ea0e8afa813b40849658dd4810f010c0ba405187ea0732020c79b020900de2f58316804315dc0ab400f86aa00041ab400d8c320ffa000c043001a000c02080210cca0d443d58001001a03341a9800f0e3200dc575400f808200849c1828705120d4c007403791e6021a010c351001a010401b802100de33fa010c35106a600dc8d880210276171a01bc04300020034028800d008203341a98351038a3a44157812d261a00dc043914f0006009c38e83c7014501460288bb702061c645e44041819a00341a991e50081014615f84fc806f08dc01b404b86720d0452f40418e020102024d353270500060008133004101061fa81b280030d440008237057a46ac0008353009621340218351057a01241a980411ea60d4400680cd06a6123403781868083009c36686cf00a20b0c7b480411edd012606f804880af2cac0568afa801f06cc013400180960af400680cd06a60d440218001038a481c74882af025a003c34c800300ae4c3405385f50205015e021800d06a60d44143941b07e2009c053878d0c2e19440c7806f129a0fb425190c5048e4152000c35119fe1eac021800d019a071415c83f50001014636686cf20de0104836404b8e420cc419d80c28043003491f40198086009a006c351001a05c48ae800d02e20d443aa8019004200342b9817100960d4c0e080fd23d6010ca10941b0df61be496583c70bee19fc7328162803300342ba857302e200641a9835101be1adc8d5805100865084a0d80e90ec60dbc04f4051801a054429e853f027e012c00c81b715ba2bac52e8ad90d4e02aa010c00d0aea15cc0b881c1009603f400c854f06a60d4401090c3218e427c77290c50746047c23186cf096a1fbc3c7820b02ca413c7dc848b01be095c9e89064804300641a8813502b9003602181c1009603f400c8351001a0144010805700d20a0410b801d23d604d490a86fb0df221bc0ae81510be619ec2d9802711ca039c1e385c11031015e0068051284202d2010c041004215fa028d41b001b0074006804b00320d4c1a88579038203f48f58135242a05740a880270d2e014497793e9002a237c0b7405190660bd41d340318036205a00ed215017d0036112800d0cfe003e8a7866501690036112800d019a0704431801d0af215ec02580fd00320d4402891b10b960a34007815d013a015a007c23722c21bac0fa81dd0d0e0a8c2dc80310fba01cc007409d80a20d448d881c10af2012c07e801906a6057490a8151074e253c03dc6cf004d014606682250382218c2bc801900a232348e5867b02e9015e09290c880a318042ea801906a21954328805102ba485403d815102fd014631f9215011d012619082a311bd006602180510092006414391eb25950066028804300920364066835306a2015c146809d04aa093c00680cd23d61bec04a874d0af615e41e4801905b607dc1ba85ad07790276066828d229e19ec0c14057838201a48f5886e80a307041a983510ed60a6c1908051016a501406d85a680a33d542fc835105360c8411b81c106a60a240288101281a0b82024c1c1009603f40248013023a05ac02b86650cf60d44a0181710af20d4c36d81a30cca1a0414481c100260a74071809d05c207dc00b81d102f9068e48a8833128a1c14367826682fb0d4c36d804b004e))) (q (q (ReplayFast.packedGroup 6 0x2ffc5ee8c230116109c349836d07ce1ee43da87a90faa44f425f8c2903a6301c10093d716e22fbc2598c30806f010c00c8a0500b2009c9a984e88033010c00c803700a6012401e814880a7010ca10805d14290126021850f04e900f601b8043009200f42a780370de2010c02e85090a2a014c0058a2b14b609bc4f9829100aa288451b86af088d015637893d70c46175c60f8a1e80a7010c029404980a6285201ec043007a040c9a98026807b153c06a40378086009c01b805d0032010c9a98103007a024c2878149057e333c1378735173500f60219353020600dc02e8019009233d42878149057e1cd468b826f007901260a0804326a6040c01b805d09ee022c194822d0e52074c0d8820122ce201c18a8a7a806f00640218c5b010231ac2c48693004e4d4c958844b020617cc0a482bf18f209bc9eb8b810b3e097a00cc0430092015401b814500321a641fa827d142a166498b81d30ffa08048dc8a4913e500de021802700aa14040a2822d08920124268830b00864d4c958941d0e46040c0108609015e00dc0a88fbe806f040c01b8643052a0f2c61c405580920c2c021805f09a214540b8938502a23f142988c828093010c02a80490652014c51540558652002c029c3f5004d01261948043004e0fd450a81f1262d011e07884f4807f050c0a08c0a807700ec5d0803d177e010c020403b808600f45df9353007e00ec5e1854f008b01bc48d403f97821c6401dcbb3007a2efc01d8bc30c2e0da45cb8ba9008a0fdc90d87cf178219ec34d8bbd094a1bd427b803e808b05c4a0e8ae2807f056c5c5403d9716010c5e0871d176600f48f58b7c807b00f40218bc10e3a2ecc02c803d17860da45d48b6d028a01740a8802102e2305201ec717007900ee01d803d80862f0201dc22917162ea45cb84490d3a14041c18339017e2db2008c139002100d628a805c806300c436786cb1b6900c66d786cd1bc900b667d805b1a290076049853119010046004819b002200740ce941a803b010c008801d00aa01ba00ec001002203441a7801d235e0bf400481510c2e4854031858e803b00440008661044e010c18440118086007400480f5069e00040db802d00de15cc0e18051006a01bc0b8815124e614fc8f5801106ea017c23083c7004e1c5c4098bde805b00b40048161005a070c1a78034805b007418490cf001203d4000858f05aa42e401681af122d00b60d7803e8013002400e8030801300244ab8001007619844c5802d2596087c189403b844e00c60048957018e47ac01887f301290076030821f1d220074018c001001247ac965895b0129007617c8305044e3a4400080310076245c041801d02c100ee748819100020d3c10c82f901be00c403e803b043e3cec07a8305044e018403487db05424d6c01e824300f6271a01ed35b01ea037c9d58083122e01f41508f3b0076090c4e385e902f6398a01dd07b1e920b1482e4031860a3a44030834f036e06443ed8031006b00749d5915c806305441e380270a1e0da48f58011006100260228001008600d41848ab51d22089c3ed91eb01fa002401e843d0bde0f1c01d80be807b00f4a0d40098002039c004803d833a00f2022c34f00020be417e92c900a60124023805100e601e40e1804480f30d3c03982fd0b1e01bc0d79377106624542f7870516c101ce09a826e808f014c0ce804680930be4024802d05a90126000940300a60bf417c86610daa2314a0d86170cca01242c685db0e2619ec33f9207075e39942b784950295014e96482fd05f20d3c00080732806014ca0d86170cca01240ce80630e2619ec33f86d50cc2071408991eb1cca15bc24a80b70212012c39640538f9a291402987ec80e70be4000805126ee180c1a78073033a035a039d2c9078e0bf4013834f0c0600042f781af0baa071488d91eb01ae143c0b3404f800206dc1e385d50bde0b040ce80110171011e9bb80e6808b4ddc0e2834f0002039c4858833001206740b4856f008e044c49b8945122a02f43268705185e29640a08d711f763ef404587a08013039c4858169128a002445c40318e2e1e02017c02f0062007474840318cba031c11993c727c61884018865d00e64f8c9f9814e805f00bc05f403f8bca05e42ec40139162024a006c04f007e0a1c144800103fe04dc009804507660eec2fe8079001a451a03cc04f00020a1c01f81ff278a0e7a027c03f050e0a241458043000201e409085870cae10cc21a82f70ca600b4046804f010a03cc03f408d800207fa03fc35700fe0e7a042c001008601e4090803f0b0e10cc14382f727020e7a03cc03f008600042c08551000500fe0218085011a1cac01f80ed26a602ea01fc08d011e139c395828705ba01e40008043010a024401f80b126a6000c3e1858d036a1f242938522807f17e42ff803e81231cac32b8653077e00fe048803f0251024614b83e0811f023431f808f02a102360008043010a471c10d938f0002010c04291c70316023401c8079050e02448a393f309f1023608a813102b203ba03cc00100860214145800700f2023404b809b04364bbc05283990889026e143828b271e41dc1c78090812f023401c8001000e01e40218085050e0b749e281b5242a0422046c001000e010c0428287011a0b7439593c5025102368e3818a810b05c4090407b8312003c432812280db) (ReplayFast.packedGroup 6 0x743268fdf02a63e440cb80711c4d00760aa8fab1f0a01c40cb8e1c8037001431f80110026003c02e80070a1e008402c804307ea043c0a88261077601aa002c0110026003c02e80070a1e00540108043003600141fa802d001a19841db812f02d9006e00a8059185e4d4c57f40058022004c007805d000e1284287801507b2001467d814511690016009800f00ba143c00a802126a6185c006865f0c462d1c08689e2800700140078043000605c402e4011801e016402e80130a1e05442b78010802700140704011803e003c02e8001002a0f6402c80190a1e00842bc81cf00264d4c4628011021e457c015401380b20054007805d0a1e073c2bc81c10042007c0008019008600741fa801b05e61c9c0098c151111006e01780f70036067c0ec88a30062022c52c402f84a206cc23e88a30e4d007602c8015001e017428781cf0af2008400f800107b20064008810f003a00ae36d80b70d9e3f0200ec01500a20964110801c803f003c02e8001000a00541ec805900864f8c96583c9018e4fa430f914f07ea0f4c00b91db0cfe000c2d484f50042073c330801d914600b2002c00f07b2010c2a7801f26a60034037805d000a007401586d5005e0c3c9f184f50cfe1992017d3bd098a4bcc229804680571f9c0f7818101960634332801700d24e7a002c01f26a6003430b854f002a016400c8043000a00ac0178e9106b20d7417c834a805f07340f08b2f102641a41208a068057010c2a7801f0c2e00349a98005001e017403780150056022c0178e91039a278a017c35d26ee06d42aa875c800b4564389810704260012015cdc10aae15642aa8dbb1b02192c6de401f802a007c01b87a6803f006438e800f002a01640218c2f06521c9c6668b6105e61a9419b8d14802b005400f84d1001e00761ec8034802b007c268800f00b2010c00a869926a6214c958941d07ea00842f98171026a29043e7803902a2021c00e8143114500761e284d100fa447c4b481bf174a1fe43fe87bb237212c46108bfd093a280a00ac00f003e134402c80190086005409a8039068e054402e81710f9e00ac010803b007e175459388a311b9005609a802f001e01740b887cf021e016400f84d102a20d1c01c80190086010490280210baa00540038261094225a400e81db17f900562f980430baa003c02e817107b2016400c81c10af2004405186f70932237c00a93e90f9a013a017c00f00ba05c43e78059003e13440a8804301f20d1c01c8019005e001c008802b0baa1a5c051807503e220f2017c7cf0d3e12842bb804d00ca1bcc2da801d0331007e017801f001e01740218003008a00f40379353009100f600783d900ba010c0018045007a012601b807c803f00bc007805d008a007c308858900b20064021836902e22da404987cf0de2157c08b90b5045e201440f8126805f007c017800f00ba0f6402c80190a2a024c0b880ad0f9e030c4018088807b1f3c021863b001a346467c83b91292176a017c0190086003c02e850f005e01bc00180591236015c01bc71d003100be007805d0a1e016400c804326a64ac41fa85f300064f5c01780ad0e3a0aca017c71d17fa30143eb8bec803f003c02c80190086007c34c935310a609f401d802f0896000c39a8036805f00bc00c401f801e007c02e40378e3a3082017c8ff0125007e593804500b2006401d80ad15ed003e02c800f003e00dc01e91eb00920064021806f000650f40a88af3028600ba024c01900860124056805f0a2614440018151028200bc0494049a3d609bc01d403d807a2f5a022c26f02e2433a01ec019010202b401d834700e500de00c932510a62df45eb80ad0101007e00f800f18d9007e007801e805f01bc28e81bd1f2e041c00883f2803f4c945ab400f80b2003c00f8bdf27e6304c01e8037185e4d4c017403d98c2016a01bc05900321c7460e402f80b6304a00fc019003e00bc9a98bdb006e1c745ea4037a56217cc4298b6500320da45208081029a2f4a017caed003f00640219325005e47ac03780030f9e50f404485d502a216fc38e8c0f12d214747f6400f80b2003c01b801f23d64c9400c804304de01bc00187cf287a17540a8871d003b1f3c03e8969015a007466285bf1fd9007e01b801f007a214c00c8043010210ac0568194807b5074429801900860da409a8171004202040a880390f9e02b42ea807d0282228a00fc01f161e182c1b48b0714c2051c580401f8032010c001826f003d00de021935300560112017d353008647ac022400f8086003c9a9802f00b647ac037943d168d00be0d2800f805e2c4c0178c770032003c62e844b0d29003e0178c770c1600642e1868f00b2010c1fa87810102285c17986a50652003c0e9832d0b2e1b8c402402fa7e600bc992805a805f4c945a3401f810202b438e8b7e8033010c00c9325004d006600f80430256007c00c804317ba010c02e850f18220f145ff80a1233a1fe43dd80a9093a308a00fc0190086007c26880bf0a2a01745ee401f8086052400c8049006e0fd4037802f17fe2f7400f8c23037a0dd41b68bdd02922fbc20e8525220a0444811402f808600dc1fa806f229e1a04a1080190092052402c92d7242213a400687c1005e07bc48692f2806f00f401b4049808602fc608403d8086009c021814900324d4c958941d0e46040c2f984f701ba)) (q (ReplayFast.packedGroup 4 0xcc4478025017e010c00b802b0a26001c04c914700c200a45a1825103a900a630b8712803f02fc0a8938f004605c4087935312d206aa004c025002e00ac0048579283a019c02e806d08022c1a004c019000600240128029069e007a014c0bf0e2e046c607401f804a005c185814102a200048f592cb003e4d4c014871725b100a6194813d0fc5007e96593830db6275c36787e28013005c012801f017e006400181c102a20ad4004802913fa0ce40164029804a010c00b80290096000a014c1c102a200240008019014e4cb40148005005e3ec483c89690486185c12d80771b5900be0a880050d9e3f2c45d896904b64b2a014c0a7265a00a43679054805b0504675401f804a02fc00f4029a09a4cb4053401f8086009400c88d726a6007a00bc04323d6009400b83f50051005e30f802b229e1fb414383130f9a19842d48221002e23e4075402b80425074012805d160e10cc014c0051685009623f850f00ba08a4287941d000a2c3a00fc00503a900760028c0e8037050c2998d78802b1bfc00a401381f60092008c1031452280c05689f0801f00641318002800b006438b8003802a003c1ec80590022000c009805d0042143c003800500364ee41ec81cf02a200a4069801f228e223c00e401f888a0b449c781730326356a00ec151039e) (q (ReplayFast.packedGroup 3 0x2bb4010805c800f0014003800b00022c6a005c0212835001e010800700be002c004841b0002057c008800513bd0046000843313a1001e02180010012009c34e8007164e216421f91f2800f010c00080270d3a08b4319800907961bbc2c486131012213c42c400187ea3184a0e8013000e4b2c0108171001213440218019017e000c000935302a2050c299801b1f560fcc7ef8fc50c9a0bcc1228010802750740b8800909a215e4001801309a205440a185330229002601280bf0012007405f811a8013000c0128009003200ac38b80170052008c00f810f06524d4c96c4029817e210200bc0190012000c38b801723d6) (ReplayFast.packedGroup 2 0x1e005400391eb0012000400c80030a66002c0028b2a80171c5c5a98fff161d001e8f580010006006434e800909a202fc003800d19f2188c299814300961c1c42591f501fe305c07240078012134405f80212842000c003800123d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31557 : (runProg 6 (evenMask 217) (s31557,get4 s31557 0) p31557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h26 h64 h78 h79 h87 h94 h96 h103 h106 h114 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31557 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3761,Z7437,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z5110,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,(R Z5550 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2747 117),Z6902,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4214 u87 87) u106 106),(R Z7646 u94 94),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R (R Z5224 u87 87) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2215,(R (R Z5713 u103 103) u106 106),Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z7018,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4406,Z7803,(R u15 Z500 15)⟩,⟨(R u96 Z1433 96),(R (R Z5352 u26 26) u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u14 Z2355 14),(R Z5839 u114 114),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3218 64),Z7159,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u14 Z674 14),Z4636,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1789,Z5451,Z1789,Z1789⟩,⟨(R Z2503 u128 128),(R Z6783 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3542,Z7285,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,Z7464,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z5148 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2035,(R Z5573 u114 114),Z2035,Z2035⟩,⟨(R u117 Z2789 117),Z6923,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4256 u26 26),(R Z7692 u94 94),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),(R Z5257 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z5754 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z7048,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4502,Z7833,(R u4 Z557 4)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5373 u26 26) u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u15 Z2408 15),Z6138,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7185,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4694,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1834 4),(R Z5475 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6823,Z2635,Z2635⟩,⟨Z3620,Z7330,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R Z7502 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z5171,Z1087,Z1087⟩,⟨(R Z2081 u103 103),(R Z5665 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2865,Z6941,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z365 68),(R Z4298 u26 26),(R Z7734 u94 94),(R u68 Z365 68)⟩,⟨Z1347,(R Z5294 u87 87),Z1347,Z1347⟩,⟨Z2285,(R (R Z5776 u106 106) u114 114),Z2285,Z2285⟩,⟨(R u121 Z3040 121),Z7075,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4550 u103 103),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u15 Z1573 15),(R Z5392 u26 26),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2433,Z6732,Z2433,Z2433⟩,⟨Z3375,Z7221,Z3375,Z3375⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5063 u87 87) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1874 53),(R Z5496 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,(R Z6845 u94 94),Z2671,Z2671⟩,⟨Z3680,(R Z7357 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4150 u106 106),Z7582,(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),(R (R Z5196 u26 26) u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2147,Z5688,Z2147,Z2147⟩,⟨(R Z2910 u128 128),(R Z6995 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4355,(R Z7759 u94 94),(R u65 Z424 65)⟩,⟨Z1389,(R Z5320 u26 26),Z1389,Z1389⟩,⟨Z2323,Z5801,Z2323,Z2323⟩,⟨Z3098,Z7119,Z3098,Z3098⟩⟩,⟨⟨(R u14 Z657 14),(R Z4588 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),(R Z5414 u26 26),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2471 64),Z6755,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3465,(R Z7251 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z916 u114 114),(R Z5085 u26 26),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1939,(R (R Z5532 u103 103) u106 106),Z1939,Z1939⟩,⟨(R u53 Z2724 53),Z6874,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3721,Z7386,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7444 u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z5127 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,Z5559,Z1976,Z1976⟩,⟨Z2753,(R Z6907 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u14 Z243 14),(R Z4222 u87 87),(R Z7650 u94 94),(R u14 Z243 14)⟩,⟨(R u96 Z1226 96),(R Z5228 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,(R Z5724 u103 103),Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z7024,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z522,Z4420,Z7808,Z522⟩,⟨Z1444,(R Z5356 u26 26),Z1444,Z1444⟩,⟨(R u14 Z2363 14),Z5844,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3256,Z7167,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z707 15),(R Z4650 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1805,(R Z5457 u103 103),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6788,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3575,(R Z7297 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,Z7474,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5153 u106 106),Z1023,Z1023⟩,⟨Z2052,Z5578,Z2052,Z2052⟩,⟨(R u53 Z2809 53),Z6927,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4270 u26 26) u103 103),Z7699,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1328,(R (R Z5268 u87 87) u106 106),Z1328,Z1328⟩,⟨Z2249,(R Z5761 u106 106),Z2249,Z2249⟩,⟨(R u57 Z3012 57),Z7057,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4514 u103 103) u106 106),Z7838,(R u4 Z566 4)⟩,⟨(R u14 Z1508 14),(R (R Z5377 u26 26) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2412,Z6273,Z2412,Z2412⟩,⟨Z3333,(R Z7192 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z723 15),Z4706,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1848 68),(R Z5482 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z6827,Z2648,Z2648⟩,⟨Z3641,Z7339,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,Z7509,(R u4 Z156 4)⟩,⟨Z1099,Z5177,Z1099,Z1099⟩,⟨(R u57 Z2089 57),(R Z5669 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2877 64),Z6960,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4309 u26 26),(R Z7738 u94 94),(R u68 Z372 68)⟩,⟨Z1367,(R (R Z5302 u87 87) u114 114),Z1367,Z1367⟩,⟨(R Z2291 u106 106),(R Z5782 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3064 64),Z7079,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z644,(R Z4558 u106 106),Z644,Z644⟩,⟨Z1592,(R (R Z5397 u26 26) u114 114),Z1592,Z1592⟩,⟨(R (R Z2451 u79 79) u103 103),Z6737,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3418,(R Z7228 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z817 1),(R Z5070 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1883 53),Z5505,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2697,Z6851,Z2697,Z2697⟩,⟨Z3686,Z7364,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4166 u114 114),(R Z7593 u94 94),(R u68 Z173 68)⟩,⟨Z1137,(R (R (R Z5202 u26 26) u87 87) u114 114),Z1137,Z1137⟩,⟨Z2156,(R Z5693 u114 114),Z2156,Z2156⟩,⟨(R u57 Z2918 57),Z7003,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4366,(R Z7766 u94 94),(R u65 Z431 65)⟩,⟨Z1393,(R Z5324 u26 26),Z1393,Z1393⟩,⟨Z2334,(R Z5817 u114 114),Z2334,Z2334⟩,⟨(R Z3103 u128 128),(R Z7131 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4598 u114 114),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1718,Z5423,Z1718,Z1718⟩,⟨Z2476,Z6761,Z2476,Z2476⟩,⟨Z3495,Z7260,Z3495,Z3495⟩⟩,⟨⟨Z935,(R Z5092 u106 106),Z935,Z935⟩,⟨Z1948,(R (R Z5536 u103 103) u114 114),Z1948,Z1948⟩,⟨(R u53 Z2729 53),Z6879,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3726,Z7392,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R Z7449 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z5132 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1995,Z5563,Z1995,Z1995⟩,⟨(R u53 Z2759 53),Z6911,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z270,(R Z4234 u87 87),Z7662,Z270⟩,⟨(R u57 Z1248 57),(R Z5232 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z5731 u103 103),Z2233,Z2233⟩,⟨(R u57 Z2949 57),Z7029,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z543,Z4478,Z7815,Z543⟩,⟨Z1469,(R Z5360 u26 26),Z1469,Z1469⟩,⟨(R u126 Z2382 126),Z5851,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7176,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4670,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1816 u103 103),(R Z5463 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6801,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,Z7479,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),Z5158,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2068,Z5585,Z2068,Z2068⟩,⟨(R u53 Z2819 53),Z6933,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4278 u26 26),Z7708,(R u4 Z340 4)⟩,⟨(R Z1335 u94 94),(R (R Z5274 u87 87) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2266,(R Z5765 u106 106),Z2266,Z2266⟩,⟨(R u121 Z3026 121),Z7064,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4524 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1565 15),(R Z5382 u26 26),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2416 15),Z6623,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3341,Z7196,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z729 15),Z4712,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1857 68),Z5487,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,Z6835,Z2660,Z2660⟩,⟨Z3647,Z7344,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R Z7526 u94 94),(R u68 Z161 68)⟩,⟨Z1108,(R Z5182 u114 114),Z1108,Z1108⟩,⟨(R u57 Z2100 57),Z5676,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2892,(R Z6972 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),Z4316,(R Z7744 u94 94),(R u68 Z379 68)⟩,⟨Z1374,(R Z5309 u87 87),Z1374,Z1374⟩,⟨Z2295,Z5789,Z2295,Z2295⟩,⟨Z3072,Z7091,Z3072,Z3072⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4566 u106 106) u114 114),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1640 96),(R Z5402 u26 26),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2457 64),Z6742,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3427,(R Z7238 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z5076 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1905 117),Z5523,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2709,Z6857,Z2709,Z2709⟩,⟨Z3692,Z7368,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4186,Z7609,(R u65 Z202 65)⟩,⟨Z1153,(R Z5208 u87 87),Z1153,Z1153⟩,⟨Z2189,Z5699,Z2189,Z2189⟩,⟨(R u57 Z2923 57),Z7007,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4384 u106 106),Z7779,(R Z464 u26 26)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5330 u26 26) u106 106),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2345 u125 125),Z5822,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7135 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4618,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1760 u106 106),Z5428,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2485,(R Z6769 u94 94),Z2485,Z2485⟩,⟨Z3527,Z7266,Z3527,Z3527⟩⟩,⟨⟨Z952,Z5098,Z952,Z952⟩,⟨Z1954,(R Z5541 u103 103),Z1954,Z1954⟩,⟨(R u53 Z2736 53),Z6886,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3732,Z7418,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3791,Z7456,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z5138 u103 103) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2003,Z5568,Z2003,Z2003⟩,⟨(R u117 Z2782 117),Z6915,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4242 u87 87),Z7680,(R Z280 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5249 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,(R (R Z5739 u103 103) u114 114),Z2238,Z2238⟩,⟨(R u126 (R u121 Z2979 121) 126),Z7038,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4490 u114 114),Z7824,(R u4 Z548 4)⟩,⟨Z1473,(R (R Z5366 u26 26) u103 103),Z1473,Z1473⟩,⟨Z2403,Z5863,Z2403,Z2403⟩,⟨(R u64 Z3270 64),Z7181,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4680 u114 114),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1825 4),(R Z5469 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,Z6809,Z2585,Z2585⟩,⟨Z3595,Z7305,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,Z7484,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5164,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2077 u103 103),(R Z5660 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2833 117),Z6937,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4286 u26 26),Z7724,(R u4 Z351 4)⟩,⟨(R Z1339 u94 94),(R Z5288 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2274,(R Z5771 u106 106),Z2274,Z2274⟩,⟨(R u121 Z3036 121),Z7070,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4536 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1569 15),(R Z5387 u26 26),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2420 15),Z6722,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3355,Z7200,Z3355,Z3355⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z5057 u26 26) u87 87),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1863 68),Z5491,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,(R Z6840 u94 94),Z2665,Z2665⟩,⟨Z3674,(R Z7353 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4126 u26 26),Z7558,(R u68 Z165 68)⟩,⟨(R Z1123 u94 94),Z5189,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z5683,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2904,Z6983,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),(R Z4348 u114 114),(R Z7751 u94 94),(R u65 Z415 65)⟩,⟨Z1378,(R (R Z5316 u26 26) u103 103),Z1378,Z1378⟩,⟨Z2319,Z5795,Z2319,Z2319⟩,⟨Z3088,Z7112,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z653 14),(R Z4576 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5408 u26 26),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u64 Z2464 64),Z6746,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3456,Z7245,Z3456,Z3456⟩⟩,⟨⟨Z911,(R Z5081 u26 26),Z911,Z911⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨(R Z2715 u114 114),Z6861,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3713,Z7380,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4196 u87 87),Z7634,(R u65 Z212 65)⟩,⟨Z1186,(R Z5218 u87 87),Z1186,Z1186⟩,⟨Z2207,Z5706,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z7013,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4398 u114 114),Z7791,(R Z490 u106 106)⟩,⟨(R u96 Z1425 96),(R Z5335 u26 26),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2349,Z5832,Z2349,Z2349⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),Z7142,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4632,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1765,Z5446,Z1765,Z1765⟩,⟨Z2493,Z6776,Z2493,Z2493⟩,⟨Z3536,Z7279,Z3536,Z3536⟩⟩,⟨⟨Z967,(R Z5105 u106 106),Z967,Z967⟩,⟨Z1965,(R (R Z5545 u106 106) u114 114),Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z6895,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3738,Z7430,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7438,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5111,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z5552,Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z6904,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,(R (R Z4216 u87 87) u106 106),(R Z7647 u94 94),Z225⟩,⟨Z1221,(R (R Z5225 u87 87) u106 106),Z1221,Z1221⟩,⟨Z2216,(R (R Z5714 u103 103) u106 106),Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z7019,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4408,Z7804,(R u15 Z506 15)⟩,⟨Z1436,(R (R Z5353 u26 26) u106 106),Z1436,Z1436⟩,⟨(R u14 Z2357 14),(R Z5840 u114 114),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 Z3219 64),Z7161,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u14 Z676 14),Z4638,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1790,Z5453,Z1790,Z1790⟩,⟨(R Z2504 u128 128),Z6784,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3543,Z7290,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,Z7465,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5149 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,(R Z5574 u114 114),Z2038,Z2038⟩,⟨Z2806,Z6924,Z2806,Z2806⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4258 u26 26),(R Z7693 u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1280 121),(R (R Z5261 u87 87) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5757 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3003 57),Z7049,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4504,Z7834,(R u4 Z560 4)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5374 u26 26) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2409,Z6213,Z2409,Z2409⟩,⟨Z3317,Z7186,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z720 15),Z4696,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1836 4),Z5476,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z6824,Z2639,Z2639⟩,⟨Z3632,(R Z7333 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,Z7506,(R u4 Z152 4)⟩,⟨Z1088,(R Z5172 u114 114),Z1088,Z1088⟩,⟨Z2082,(R (R Z5666 u106 106) u114 114),Z2082,Z2082⟩,⟨(R u64 Z2867 64),Z6942,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4300 u26 26),(R Z7735 u94 94),(R u68 Z366 68)⟩,⟨Z1349,(R Z5295 u87 87),Z1349,Z1349⟩,⟨Z2287,(R (R Z5778 u106 106) u114 114),Z2287,Z2287⟩,⟨(R u121 Z3041 121),Z7076,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4552 u103 103),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u96 Z1580 96),(R Z5393 u26 26),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2439,Z6733,Z2439,Z2439⟩,⟨Z3412,Z7222,Z3412,Z3412⟩⟩,⟨⟨(R u96 Z804 96),(R Z5064 u87 87),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1877 53),(R Z5498 u114 114),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2677,(R Z6846 u94 94),Z2677,Z2677⟩,⟨Z3682,(R Z7358 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4154,Z7586,(R u68 Z170 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z5198 u26 26) u87 87) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2149,Z5689,Z2149,Z2149⟩,⟨(R Z2911 u128 128),(R Z6997 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R Z7760 u94 94),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5321 u26 26) u114 114),Z1390,Z1390⟩,⟨Z2325,Z5811,Z2325,Z2325⟩,⟨(R Z3099 u128 128),Z7125,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z658 14),Z4590,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u65 Z1692 65),(R Z5416 u26 26),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6758,Z2472,Z2472⟩,⟨Z3467,(R Z7252 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z5087 u26 26),Z917,Z917⟩,⟨Z1942,(R Z5533 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z6875,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3722,Z7388,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7445 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5128 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1982,(R Z5560 u114 114),Z1982,Z1982⟩,⟨(R u53 Z2754 53),Z6908,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4226 u87 87),Z7655,(R u14 Z248 14)⟩,⟨(R u96 Z1228 96),(R (R Z5229 u87 87) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,(R Z5725 u103 103),Z2224,Z2224⟩,⟨(R (R u121 Z2945 121) u125 125),Z7025,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z535,(R Z4470 u103 103),Z7810,Z535⟩,⟨Z1447,(R (R Z5357 u26 26) u114 114),Z1447,Z1447⟩,⟨(R u14 Z2366 14),Z5846,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3257,Z7168,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z708 15),(R Z4652 u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1813 u103 103),(R (R Z5458 u103 103) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6789,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3577,Z7298,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,Z7475,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5154 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2053,Z5580,Z2053,Z2053⟩,⟨(R u53 Z2810 53),Z6928,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,(R (R Z4272 u26 26) u103 103),Z7700,Z334⟩,⟨Z1329,(R (R Z5269 u87 87) u106 106),Z1329,Z1329⟩,⟨Z2254,(R (R Z5762 u106 106) u114 114),Z2254,Z2254⟩,⟨(R u57 Z3013 57),(R Z7058 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4516 u103 103) u106 106),Z7843,(R u68 Z574 68)⟩,⟨(R (R (R Z1522 u26 26) u32 32) u62 62),(R (R Z5378 u26 26) u106 106),(R (R (R Z1522 u26 26) u32 32) u62 62),(R (R (R Z1522 u26 26) u32 32) u62 62)⟩,⟨Z2413,(R Z6454 u94 94),Z2413,Z2413⟩,⟨Z3335,Z7193,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z725 15),Z4709,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1851 68),Z5483,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,(R Z6829 u94 94),Z2649,Z2649⟩,⟨Z3642,Z7340,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,Z7510,(R u4 Z157 4)⟩,⟨Z1100,(R Z5178 u114 114),Z1100,Z1100⟩,⟨(R u57 Z2093 57),(R Z5671 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,(R Z6961 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z373 68),(R Z4310 u26 26),(R Z7739 u94 94),(R u68 Z373 68)⟩,⟨Z1368,(R Z5303 u87 87),Z1368,Z1368⟩,⟨(R Z2292 u106 106),(R Z5783 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3069 64),Z7080,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z645,(R Z4560 u106 106),Z645,Z645⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5398 u26 26),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6738 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3420,Z7232,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R Z5072 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),Z5507,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2698,Z6852,Z2698,Z2698⟩,⟨Z3689,Z7365,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4168 u114 114),Z7599,(R u68 Z174 68)⟩,⟨Z1141,(R (R Z5204 u26 26) u87 87),Z1141,Z1141⟩,⟨Z2157,(R Z5695 u114 114),Z2157,Z2157⟩,⟨(R u57 Z2920 57),Z7004,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z436,Z4376,Z7771,Z436⟩,⟨Z1394,(R Z5326 u26 26),Z1394,Z1394⟩,⟨Z2336,Z5818,Z2336,Z2336⟩,⟨(R Z3104 u128 128),(R Z7132 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z662 14),Z4606,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1723,Z5424,Z1723,Z1723⟩,⟨Z2481,Z6764,Z2481,Z2481⟩,⟨Z3498,Z7261,Z3498,Z3498⟩⟩,⟨⟨Z940,Z5094,Z940,Z940⟩,⟨Z1949,(R Z5537 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2731 53),Z6881,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3727,Z7393,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3786,(R Z7450 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5134,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1998,Z5565,Z1998,Z1998⟩,⟨(R u53 Z2760 53),Z6912,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4236 u87 87),Z7663,(R Z275 u78 78)⟩,⟨(R u121 Z1265 121),(R Z5234 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,(R Z5734 u103 103),Z2234,Z2234⟩,⟨(R u57 Z2954 57),Z7031,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4480,Z7819,(R Z544 u79 79)⟩,⟨Z1470,(R Z5362 u26 26),Z1470,Z1470⟩,⟨(R u126 Z2388 126),(R Z5856 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7178 u94 94),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4672,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1817 u103 103),(R Z5465 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2576,Z6802,Z2576,Z2576⟩,⟨Z3591,Z7302,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,Z7480,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5159 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2070,(R (R Z5653 u103 103) u106 106),Z2070,Z2070⟩,⟨(R u53 Z2820 53),Z6934,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4281 u26 26),Z7713,(R u4 Z341 4)⟩,⟨(R Z1336 u94 94),(R (R Z5276 u87 87) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2267,(R Z5767 u106 106),Z2267,Z2267⟩,⟨(R u121 Z3027 121),Z7065,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4528 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1566,(R Z5383 u26 26),Z1566,Z1566⟩,⟨(R u15 Z2417 15),Z6666,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3351,Z7197,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),Z4718,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1859 68),(R Z5488 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6836,Z2661,Z2661⟩,⟨Z3651,Z7347,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R Z7528 u94 94),(R u68 Z162 68)⟩,⟨Z1114,Z5183,Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5677,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2895,Z6976,Z2895,Z2895⟩⟩,⟨⟨Z384,(R Z4328 u103 103),(R Z7745 u94 94),Z384⟩,⟨Z1375,(R Z5311 u87 87),Z1375,Z1375⟩,⟨Z2299,(R Z5790 u114 114),Z2299,Z2299⟩,⟨Z3076,Z7092,Z3076,Z3076⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4570 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),(R (R Z5404 u26 26) u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,Z6743,Z2459,Z2459⟩,⟨Z3428,Z7239,Z3428,Z3428⟩⟩,⟨⟨Z864,(R (R Z5078 u26 26) u106 106),Z864,Z864⟩,⟨(R u117 Z1914 117),Z5524,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2710,Z6858,Z2710,Z2710⟩,⟨Z3707,Z7373,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4188,Z7610,(R u65 Z206 65)⟩,⟨Z1154,(R (R Z5212 u87 87) u106 106),Z1154,Z1154⟩,⟨Z2194,Z5701,Z2194,Z2194⟩,⟨(R u57 Z2926 57),Z7009,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z469,Z4388,Z7785,Z469⟩,⟨(R u96 Z1421 96),(R Z5332 u26 26),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2346 u125 125),(R Z5824 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3201 126),Z7139,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u14 Z666 14),Z4620,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5430,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2487,Z6773,Z2487,Z2487⟩,⟨Z3530,Z7274,Z3530,Z3530⟩⟩,⟨⟨Z958,Z5099,Z958,Z958⟩,⟨Z1959,(R Z5542 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2737 117),Z6888,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3733,Z7421,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,Z7457,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z5142 u103 103) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z5569,Z2030,Z2030⟩,⟨(R u117 Z2783 117),Z6917,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z281,(R Z4244 u87 87),Z7683,Z281⟩,⟨(R u121 Z1274 121),(R Z5251 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R Z5747 u103 103),Z2239,Z2239⟩,⟨Z2999,(R Z7043 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4494,Z7825,(R u4 Z551 4)⟩,⟨Z1485,(R (R Z5369 u26 26) u103 103),Z1485,Z1485⟩,⟨Z2404,Z5865,Z2404,Z2404⟩,⟨(R u64 Z3272 64),Z7182,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4682 u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1827 4),(R Z5470 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z6815,Z2613,Z2613⟩,⟨Z3596,Z7316,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,Z7486,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u87 87),(R Z5166 u114 114),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2078 u103 103),(R Z5662 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2834 117),Z6938,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4288 u26 26),Z7725,(R u4 Z352 4)⟩,⟨(R Z1340 u94 94),(R Z5289 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2275,(R Z5773 u106 106),Z2275,Z2275⟩,⟨(R u121 Z3037 121),(R Z7072 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4538 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1570 15),(R Z5389 u26 26),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2421 15),Z6725,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3357,(R Z7205 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5058 u87 87),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1864 68),Z5493,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,(R Z6842 u94 94),Z2666,Z2666⟩,⟨Z3675,(R Z7354 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4128 u26 26),Z7564,(R u68 Z166 68)⟩,⟨(R Z1124 u94 94),Z5191,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z5684,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2906 u128 128),Z6985,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4352,(R Z7754 u94 94),(R u65 Z418 65)⟩,⟨Z1384,(R (R Z5317 u26 26) u106 106),Z1384,Z1384⟩,⟨Z2320,(R Z5796 u114 114),Z2320,Z2320⟩,⟨Z3092,Z7114,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z654 14),(R Z4578 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5409 u26 26),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2466 64),Z6748,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3462,Z7246,Z3462,Z3462⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5082 u26 26) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1928,Z5528,Z1928,Z1928⟩,⟨(R Z2716 u114 114),Z6869,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3716,Z7383,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4200 u87 87),(R Z7643 u94 94),(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),(R Z5219 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2210,(R (R Z5708 u103 103) u106 106),Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z7014,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4400 u114 114),Z7797,(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1426 96),(R Z5336 u26 26),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2350,Z5834,Z2350,Z2350⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),Z7143,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z670 14),Z4633,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1782,Z5447,Z1782,Z1782⟩,⟨Z2495,Z6777,Z2495,Z2495⟩,⟨Z3538,Z7280,Z3538,Z3538⟩⟩,⟨⟨(R Z968 u87 87),Z5106,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1968,(R Z5546 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2742 117),Z6897,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3739,Z7431,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z7439,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5112,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,Z5555,Z1974,Z1974⟩,⟨(R u117 Z2751 117),Z6905,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R Z4218 u87 87),(R Z7648 u94 94),Z228⟩,⟨(R u96 Z1222 96),(R Z5226 u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2220,(R (R Z5716 u103 103) u106 106),Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z7020,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4410,Z7805,(R u15 Z512 15)⟩,⟨(R u96 Z1438 96),(R Z5354 u26 26),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2359,(R Z5842 u114 114),Z2359,Z2359⟩,⟨(R u64 Z3221 64),Z7163,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u14 Z677 14),Z4646,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1793,(R (R Z5454 u103 103) u106 106),Z1793,Z1793⟩,⟨(R Z2505 u128 128),Z6785,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3808,Z7470,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5150 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2039,(R Z5576 u114 114),Z2039,Z2039⟩,⟨(R u53 Z2807 53),Z6925,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4260 u26 26),(R Z7694 u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨Z1282,(R (R Z5264 u87 87) u103 103),Z1282,Z1282⟩,⟨Z2245,(R Z5758 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3010 57),Z7053,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4510,Z7835,(R u4 Z561 4)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5375 u26 26) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u15 Z2410 15),(R Z6253 u94 94),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3319,Z7190,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z721 15),Z4698,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1837 4),Z5477,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2646,Z6825,Z2646,Z2646⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,Z7507,(R u4 Z153 4)⟩,⟨Z1090,Z5174,Z1090,Z1090⟩,⟨Z2083,(R Z5667 u106 106),Z2083,Z2083⟩,⟨Z2869,Z6943,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z367 68),(R Z4302 u26 26),(R Z7736 u94 94),(R u68 Z367 68)⟩,⟨Z1358,(R Z5297 u87 87),Z1358,Z1358⟩,⟨(R Z2289 u106 106),(R Z5779 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,Z7077,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z609 14),(R Z4554 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1583 96),(R Z5394 u26 26),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6734,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3413,Z7224,Z3413,Z3413⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5067 u87 87) u114 114),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 Z1879 53),Z5499,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2680,Z6848,Z2680,Z2680⟩,⟨Z3683,(R Z7359 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4158,(R Z7588 u94 94),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z5200 u26 26) u87 87),Z1134,Z1134⟩,⟨Z2151,Z5690,Z2151,Z2151⟩,⟨(R u57 Z2914 57),(R Z6998 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4358,(R Z7761 u94 94),(R u65 Z428 65)⟩,⟨Z1391,(R Z5322 u26 26),Z1391,Z1391⟩,⟨Z2328,Z5813,Z2328,Z2328⟩,⟨(R Z3100 u128 128),(R Z7128 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z659 14),Z4592,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u65 Z1694 65),Z5419,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2473 64),Z6759,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3489,(R Z7254 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z924,Z5088,Z924,Z924⟩,⟨Z1945,(R Z5534 u103 103),Z1945,Z1945⟩,⟨(R u53 Z2726 53),Z6876,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3724,Z7389,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7447 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5130,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1984,Z5561,Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6909,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,(R Z4228 u87 87),Z7658,Z251⟩,⟨(R Z1231 u87 87),(R Z5230 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2225,(R Z5728 u103 103),Z2225,Z2225⟩,⟨Z2946,Z7027,Z2946,Z2946⟩⟩,⟨⟨(R Z540 u79 79),(R Z4474 u106 106),Z7812,(R Z540 u79 79)⟩,⟨Z1448,(R Z5358 u26 26),Z1448,Z1448⟩,⟨Z2376,Z5847,Z2376,Z2376⟩,⟨(R (R Z3258 u125 125) u128 128),Z7170,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4656,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1814 u103 103),(R Z5460 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6790,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3579,Z7299,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3832,Z7476,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5156 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2055,Z5581,Z2055,Z2055⟩,⟨(R u53 Z2817 53),Z6929,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4274 u26 26) u106 106),Z7702,(R u4 Z335 4)⟩,⟨Z1330,(R (R Z5270 u87 87) u106 106),Z1330,Z1330⟩,⟨Z2261,(R Z5763 u106 106),Z2261,Z2261⟩,⟨(R u57 Z3014 57),Z7062,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4520 u103 103),Z7844,(R u68 Z577 68)⟩,⟨Z1553,(R (R Z5379 u26 26) u106 106),Z1553,Z1553⟩,⟨(R u15 Z2414 15),Z6589,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3337,Z7194,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z727 15),Z4710,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u68 Z1853 68),Z5484,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6830,Z2658,Z2658⟩,⟨Z3644,Z7341,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,Z7513,(R u4 Z158 4)⟩,⟨Z1101,(R Z5179 u114 114),Z1101,Z1101⟩,⟨(R u57 Z2095 57),Z5672,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2879 64),Z6964,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4311 u26 26),(R Z7742 u94 94),(R u68 Z377 68)⟩,⟨Z1372,(R Z5304 u87 87),Z1372,Z1372⟩,⟨Z2293,(R Z5785 u106 106),Z2293,Z2293⟩,⟨(R u64 Z3070 64),(R Z7085 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4562 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1637 96),(R Z5399 u26 26),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6739,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3422,Z7235,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z5073 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1887 53),(R Z5521 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2699,Z6853,Z2699,Z2699⟩,⟨Z3690,Z7366,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4174,Z7600,(R u1 Z176 1)⟩,⟨Z1146,(R (R Z5205 u26 26) u87 87),Z1146,Z1146⟩,⟨Z2159,(R Z5697 u114 114),Z2159,Z2159⟩,⟨(R u57 Z2921 57),Z7005,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,(R Z4380 u103 103),Z7773,Z440⟩,⟨(R Z1418 u26 26),(R Z5328 u26 26),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2342 u125 125),Z5819,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7133 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4608,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1729,(R Z5425 u114 114),Z1729,Z1729⟩,⟨Z2482,Z6767,Z2482,Z2482⟩,⟨Z3501,Z7262,Z3501,Z3501⟩⟩,⟨⟨Z941,Z5095,Z941,Z941⟩,⟨Z1950,(R Z5538 u103 103),Z1950,Z1950⟩,⟨(R u53 Z2732 53),Z6884,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,Z7395,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R Z7451 u94 94),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5135,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2001,(R Z5566 u114 114),Z2001,Z2001⟩,⟨(R u53 Z2763 53),Z6913,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4238 u87 87),Z7665,(R Z276 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z5247 u87 87) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,(R Z5735 u103 103),Z2236,Z2236⟩,⟨(R u126 (R u121 Z2973 121) 126),Z7034,(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4482,Z7820,(R Z545 u79 79)⟩,⟨Z1471,(R (R (R Z5363 u26 26) u103 103) u106 106),Z1471,Z1471⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5859 u114 114),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3263 u125 125),Z7179,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4674 u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1818,(R Z5466 u106 106),Z1818,Z1818⟩,⟨Z2581,Z6803,Z2581,Z2581⟩,⟨Z3593,Z7303,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,Z7481,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),Z5161,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2073,(R Z5654 u103 103),Z2073,Z2073⟩,⟨(R u53 Z2821 53),Z6935,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4282 u26 26),Z7716,(R u4 Z345 4)⟩,⟨(R Z1337 u94 94),(R Z5278 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2268,(R Z5769 u106 106),Z2268,Z2268⟩,⟨(R u121 Z3028 121),Z7066,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4530 u103 103) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1567 15),(R (R Z5384 u26 26) u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2418,Z6715,Z2418,Z2418⟩,⟨Z3352,Z7198,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4720,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1860 68),Z5489,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6837,Z2662,Z2662⟩,⟨Z3671,Z7348,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3889,Z7534,(R u68 Z163 68)⟩,⟨Z1118,Z5186,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z5679,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,Z6979,Z2898,Z2898⟩⟩,⟨⟨Z387,Z4344,(R Z7746 u94 94),Z387⟩,⟨Z1376,(R Z5313 u26 26),Z1376,Z1376⟩,⟨Z2316,Z5792,Z2316,Z2316⟩,⟨Z3086,Z7098,Z3086,Z3086⟩⟩,⟨⟨(R Z650 u78 78),(R Z4572 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5405 u26 26) u114 114),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6744,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3430,Z7241,Z3430,Z3430⟩⟩,⟨⟨Z871,(R Z5079 u26 26),Z871,Z871⟩,⟨(R u117 Z1917 117),Z5525,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2713 u114 114),Z6859,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3710,Z7374,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4190 u26 26) u87 87),Z7625,(R u65 Z207 65)⟩,⟨Z1155,(R Z5214 u87 87),Z1155,Z1155⟩,⟨Z2196,Z5702,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z7010,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4392,Z7788,(R Z487 u78 78)⟩,⟨Z1423,(R Z5333 u26 26),Z1423,Z1423⟩,⟨(R Z2347 u125 125),(R Z5825 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7140,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4626 u114 114),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5444 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2489,Z6774,Z2489,Z2489⟩,⟨Z3531,Z7275,Z3531,Z3531⟩⟩,⟨⟨(R Z964 u87 87),Z5101,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1961,(R Z5543 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2738 117),(R Z6891 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3735,(R Z7424 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,Z7458,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5144 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,Z5571,Z2032,Z2032⟩,⟨(R u126 (R u117 Z2787 117) 126),Z6920,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4250 u87 87),Z7685,(R u15 Z289 15)⟩,⟨(R u121 Z1276 121),(R Z5254 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,(R Z5749 u103 103),Z2240,Z2240⟩,⟨(R u57 Z3000 57),Z7044,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4498,Z7827,(R u4 Z554 4)⟩,⟨Z1487,(R (R Z5370 u26 26) u103 103),Z1487,Z1487⟩,⟨(R u15 Z2405 15),Z5870,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3281 64),Z7183,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4690 u114 114),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1831 4),(R Z5472 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,(R Z6819 u94 94),Z2623,Z2623⟩,⟨Z3604,Z7321,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R Z7491 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,Z5168,Z1076,Z1076⟩,⟨(R Z2079 u103 103),(R Z5663 u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2843 117),Z6939,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4290 u26 26) u114 114),Z7730,(R u4 Z353 4)⟩,⟨Z1341,(R Z5291 u87 87),Z1341,Z1341⟩,⟨Z2276,(R (R Z5774 u106 106) u114 114),Z2276,Z2276⟩,⟨(R u121 Z3038 121),Z7073,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4540 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,(R Z5390 u26 26),Z1571,Z1571⟩,⟨Z2428,Z6727,Z2428,Z2428⟩,⟨Z3359,Z7216,Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5059 u87 87),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1865,(R Z5494 u114 114),Z1865,Z1865⟩,⟨Z2667,(R Z6843 u94 94),Z2667,Z2667⟩,⟨Z3677,(R Z7355 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4136,(R Z7568 u94 94),(R u68 Z167 68)⟩,⟨Z1125,(R (R Z5193 u26 26) u87 87),Z1125,Z1125⟩,⟨(R Z2131 u106 106),Z5686,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2907 u128 128),Z6989,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4353,(R Z7755 u94 94),(R u65 Z421 65)⟩,⟨Z1385,(R Z5318 u26 26),Z1385,Z1385⟩,⟨Z2321,Z5798,Z2321,Z2321⟩,⟨Z3093,Z7116,Z3093,Z3093⟩⟩,⟨⟨(R u14 Z655 14),(R Z4580 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5411 u26 26),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u64 Z2468 64),Z6749,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3463,(R Z7248 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z914 u114 114),(R Z5083 u26 26),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1935,Z5529,Z1935,Z1935⟩,⟨Z2717,Z6870,Z2717,Z2717⟩,⟨Z3718,Z7384,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4206 u87 87),(R Z7644 u94 94),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R Z5221 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,(R (R Z5709 u103 103) u106 106),Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z7016,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4401,Z7799,(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1427 96),(R Z5337 u26 26),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u14 Z2352 14),Z5836,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z7148,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u14 Z671 14),Z4634,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1787,(R Z5448 u114 114),Z1787,Z1787⟩,⟨Z2498,Z6781,Z2498,Z2498⟩,⟨Z3539,Z7281,Z3539,Z3539⟩⟩,⟨⟨(R Z969 u87 87),Z5107,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1970,(R Z5547 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2744 117),Z6898,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3741,Z7432,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7441,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5114,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,Z5556,Z1975,Z1975⟩,⟨(R (R u117 Z2752 117) u125 125),Z6906,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4220 u87 87),(R Z7649 u94 94),(R u14 Z242 14)⟩,⟨(R u96 Z1223 96),(R Z5227 u87 87),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2221,(R Z5717 u103 103),Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z7023,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,Z4412,Z7806,Z517⟩,⟨(R u96 Z1439 96),(R Z5355 u26 26),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u14 Z2361 14),Z5843,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3237,Z7164,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z706 15),Z4648,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1799,(R Z5456 u103 103),Z1799,Z1799⟩,⟨(R Z2506 u128 128),Z6787,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,Z7296,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3809,Z7471,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5151 u106 106) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,Z5577,Z2044,Z2044⟩,⟨(R u53 Z2808 53),Z6926,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4266 u26 26),(R Z7695 u94 94),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1316,(R (R Z5267 u87 87) u103 103),Z1316,Z1316⟩,⟨Z2248,(R Z5760 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3011 57),Z7056,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4512,Z7837,(R u4 Z564 4)⟩,⟨(R Z1499 u125 125),(R (R (R Z5376 u26 26) u106 106) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u15 Z2411 15),Z6269,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3331,Z7191,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z722 15),Z4700,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1838 4),Z5478,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,Z6826,Z2647,Z2647⟩,⟨Z3637,Z7338,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,Z7508,(R u4 Z155 4)⟩,⟨Z1093,Z5175,Z1093,Z1093⟩,⟨(R u57 Z2086 57),(R Z5668 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2876 64),Z6944,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4304 u26 26),(R Z7737 u94 94),(R u68 Z371 68)⟩,⟨Z1363,(R (R Z5299 u87 87) u114 114),Z1363,Z1363⟩,⟨(R Z2290 u106 106),(R Z5780 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3058 64),Z7078,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4556 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1586 96),(R Z5396 u26 26),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2450 u79 79),Z6736,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3417,Z7225,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R Z5069 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1881 53),Z5503,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2691,Z6850,Z2691,Z2691⟩,⟨Z3684,(R Z7360 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4162,(R Z7592 u94 94),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z5201 u26 26) u87 87),Z1135,Z1135⟩,⟨Z2154,Z5692,Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z7001,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4360,(R Z7764 u94 94),(R u65 Z430 65)⟩,⟨Z1392,(R Z5323 u26 26),Z1392,Z1392⟩,⟨Z2330,Z5815,Z2330,Z2330⟩,⟨(R Z3101 u128 128),(R Z7129 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z660 14),Z4596,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1706,(R Z5421 u106 106),Z1706,Z1706⟩,⟨(R u64 Z2474 64),Z6760,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3493,Z7259,Z3493,Z3493⟩⟩,⟨⟨Z930,Z5090,Z930,Z930⟩,⟨Z1946,(R Z5535 u103 103),Z1946,Z1946⟩,⟨(R u53 Z2728 53),Z6878,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3725,Z7390,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7448 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5131,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1986,Z5562,Z1986,Z1986⟩,⟨(R u53 Z2757 53),Z6910,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z264,(R (R Z4230 u87 87) u114 114),Z7661,Z264⟩,⟨Z1235,(R Z5231 u87 87),Z1235,Z1235⟩,⟨Z2228,(R Z5729 u103 103),Z2228,Z2228⟩,⟨(R u57 Z2948 57),Z7028,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4476 u106 106),Z7813,(R Z541 u79 79)⟩,⟨Z1450,(R Z5359 u26 26),Z1450,Z1450⟩,⟨(R u126 Z2377 126),Z5849,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7173,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4664,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1815,(R Z5461 u103 103),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6791,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,Z7300,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,Z7477,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z5157,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2056,Z5583,Z2056,Z2056⟩,⟨(R u53 Z2818 53),Z6930,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4276 u26 26) u106 106),Z7703,(R u4 Z339 4)⟩,⟨Z1334,(R (R Z5273 u87 87) u106 106),Z1334,Z1334⟩,⟨Z2264,(R Z5764 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3015 57),Z7063,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4522 u103 103),Z7846,(R u68 Z580 68)⟩,⟨Z1564,(R (R Z5381 u26 26) u106 106),Z1564,Z1564⟩,⟨Z2415,Z6607,Z2415,Z2415⟩,⟨Z3339,Z7195,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z728 15),Z4711,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1854 68),Z5485,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,Z6834,Z2659,Z2659⟩,⟨Z3645,(R Z7343 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R Z7522 u94 94),(R u68 Z160 68)⟩,⟨Z1105,(R Z5180 u114 114),Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z5673,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2882,Z6968,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z378 68),(R Z4312 u26 26),(R Z7743 u94 94),(R u68 Z378 68)⟩,⟨Z1373,(R Z5307 u87 87),Z1373,Z1373⟩,⟨(R Z2294 u106 106),(R Z5787 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3071 64),Z7087,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4564 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5400 u26 26),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,⟨Z3424,Z7236,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z5074 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),(R Z5522 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2700,Z6854,Z2700,Z2700⟩,⟨Z3691,Z7367,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4178,Z7603,(R u1 Z186 1)⟩,⟨Z1151,(R (R Z5207 u26 26) u87 87),Z1151,Z1151⟩,⟨Z2161,Z5698,Z2161,Z2161⟩,⟨(R u57 Z2922 57),Z7006,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4382 u106 106),Z7777,(R u14 Z453 14)⟩,⟨(R Z1419 u32 32),(R (R Z5329 u26 26) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2344 u125 125),Z5820,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7134 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4610,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1734,Z5427,Z1734,Z1734⟩,⟨Z2484,Z6768,Z2484,Z2484⟩,⟨Z3505,Z7263,Z3505,Z3505⟩⟩,⟨⟨Z942,(R Z5096 u114 114),Z942,Z942⟩,⟨Z1952,(R Z5539 u103 103),Z1952,Z1952⟩,⟨(R u53 Z2735 53),Z6885,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3730,Z7412,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,Z7455,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5137,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2002,Z5567,Z2002,Z2002⟩,⟨(R u126 (R u117 Z2781 117) 126),Z6914,(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4240 u87 87),Z7674,(R Z279 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z5248 u87 87) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R Z5737 u103 103),Z2237,Z2237⟩,⟨(R u121 Z2976 121),Z7037,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z546,Z4488,Z7821,Z546⟩,⟨Z1472,(R (R Z5365 u26 26) u103 103),Z1472,Z1472⟩,⟨Z2401,(R Z5861 u114 114),Z2401,Z2401⟩,⟨(R u64 Z3269 64),Z7180,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4678 u114 114),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1822 4),(R (R Z5467 u106 106) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,(R Z6808 u94 94),Z2582,Z2582⟩,⟨Z3594,Z7304,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3840,Z7483,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z5162,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2076,(R Z5659 u103 103),Z2076,Z2076⟩,⟨(R u53 Z2822 53),(R Z6936 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4283 u26 26),Z7718,(R u4 Z347 4)⟩,⟨Z1338,(R Z5282 u87 87),Z1338,Z1338⟩,⟨Z2273,(R Z5770 u106 106),Z2273,Z2273⟩,⟨(R u121 Z3029 121),Z7068,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4534 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1568,(R Z5386 u26 26),Z1568,Z1568⟩,⟨(R u15 Z2419 15),Z6716,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3353,Z7199,Z3353,Z3353⟩⟩,⟨⟨Z758,Z4726,Z758,Z758⟩,⟨(R u68 Z1862 68),Z5490,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,(R Z6839 u94 94),Z2663,Z2663⟩,⟨Z3672,Z7350,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3892,Z7543,(R u68 Z164 68)⟩,⟨Z1121,Z5187,Z1121,Z1121⟩,⟨(R u121 Z2125 121),(R Z5681 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,Z6980,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u114 114),(R Z7749 u94 94),(R u1 Z389 1)⟩,⟨Z1377,(R Z5315 u26 26),Z1377,Z1377⟩,⟨Z2318,Z5793,Z2318,Z2318⟩,⟨Z3087,(R Z7108 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R Z651 u79 79),(R Z4574 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5407 u26 26) u114 114),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6745,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3451,Z7242,Z3451,Z3451⟩⟩,⟨⟨(R Z885 u26 26),(R Z5080 u26 26),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1919 u103 103),(R Z5526 u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2714 u114 114),Z6860,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3712,Z7378,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4192 u26 26) u87 87),(R Z7633 u94 94),(R u65 Z208 65)⟩,⟨Z1182,(R Z5215 u87 87),Z1182,Z1182⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z7012,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4396,Z7789,(R (R Z488 u78 78) u106 106)⟩,⟨Z1424,(R (R Z5334 u26 26) u114 114),Z1424,Z1424⟩,⟨Z2348,(R Z5827 u114 114),Z2348,Z2348⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),Z7141,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z668 14),Z4630,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5445,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2491,Z6775,Z2491,Z2491⟩,⟨Z3534,Z7278,Z3534,Z3534⟩⟩,⟨⟨(R Z966 u87 87),Z5103,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1963,(R Z5544 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z6892,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3737,Z7428,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,Z7459,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z5145 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,(R Z5572 u114 114),Z2033,Z2033⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z6922 u94 94),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4254 u26 26),(R Z7688 u94 94),(R u15 Z290 15)⟩,⟨(R u121 Z1277 121),(R Z5255 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R Z5751 u103 103),Z2241,Z2241⟩,⟨(R u57 Z3001 57),Z7047,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4500,Z7830,(R u4 Z555 4)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5372 u26 26) u103 103),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2406,(R Z5989 u94 94),Z2406,Z2406⟩,⟨(R u64 (R (R Z3288 u32 32) u62 62) 64),Z7184,(R u64 (R (R Z3288 u32 32) u62 62) 64),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4692 u114 114),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1833 4),Z5474,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6821,Z2634,Z2634⟩,⟨Z3613,Z7328,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,Z7499,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z5169,Z1082,Z1082⟩,⟨(R Z2080 u103 103),(R Z5664 u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2859,Z6940,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R Z4294 u26 26),(R Z7733 u94 94),(R u68 Z361 68)⟩,⟨Z1346,(R (R Z5292 u87 87) u114 114),Z1346,Z1346⟩,⟨Z2278,(R (R Z5775 u106 106) u114 114),Z2278,Z2278⟩,⟨(R u121 Z3039 121),Z7074,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,(R Z4542 u103 103),Z599,Z599⟩,⟨(R u15 Z1572 15),(R (R Z5391 u26 26) u114 114),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2430,Z6728,Z2430,Z2430⟩,⟨Z3373,(R Z7217 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5062 u87 87) u103 103),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1871,(R Z5495 u114 114),Z1871,Z1871⟩,⟨Z2668,(R Z6844 u94 94),Z2668,Z2668⟩,⟨Z3679,(R Z7356 u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4142,(R Z7578 u94 94),(R u68 Z168 68)⟩,⟨(R Z1126 u94 94),(R (R Z5194 u26 26) u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,(R Z5687 u114 114),Z2140,Z2140⟩,⟨(R Z2909 u128 128),(R Z6992 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4354,(R Z7757 u94 94),(R u65 Z422 65)⟩,⟨Z1388,(R Z5319 u26 26),Z1388,Z1388⟩,⟨Z2322,Z5799,Z2322,Z2322⟩,⟨Z3094,(R Z7118 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z656 14),(R Z4586 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u1 Z1663 1),(R Z5412 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2470 64),(R Z6754 u94 94),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3464,(R Z7250 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R Z915 u114 114),(R Z5084 u26 26),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R Z2718 u114 114),Z6872,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3719,Z7385,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4212 u87 87) u103 103),(R Z7645 u94 94),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),(R Z5223 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2214,(R (R Z5710 u103 103) u106 106),Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z7017,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4403,Z7800,Z493⟩,⟨(R u96 Z1431 96),(R Z5339 u26 26),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2353,(R Z5838 u114 114),Z2353,Z2353⟩,⟨Z3211,Z7150,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z672 14),Z4635,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1788,Z5450,Z1788,Z1788⟩,⟨(R Z2501 u128 128),Z6782,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3540,Z7284,Z3540,Z3540⟩⟩,⟨⟨Z970,(R Z5109 u114 114),Z970,Z970⟩,⟨Z1971,(R Z5548 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2745 117),Z6901,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3756,(R Z7434 u94 94),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31557 ok31557)
