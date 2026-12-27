import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s38714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 990910675210141716) (lf 90117)) (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 125356405981236) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 1022418280549646358) (lf 827491) (lf 827491))) (node (node (lf 1384593) (lf 3522871) (lf 7231979448788838760480) (lf 1384593)) (node (lf 3959791659) (lf 1135006070465789980) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 113262180548666) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 1022420481854636088) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 3457383) (lf 990899681972748336) (lf 10805715087)) (node (lf 105015105872015) (lf 927828389891850270) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465167) (lf 136354877866086) (lf 5436465167) (lf 5436465167)) (node (lf 1712305) (lf 6936642381429482881036) (lf 1712305) (lf 1712305))) (node (node (lf 10805780629) (lf 11543814188) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930775) (lf 9150503889449974857772) (lf 34638441930775) (lf 34638441930775)) (node (lf 972895731106496662) (lf 1144034160576036954) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1144050661371723990) (lf 7969714093854136991758) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1204357) (lf 3326223) (lf 6936804516513626652694) (lf 1204357)) (node (lf 99517413531813) (lf 6443139077) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1026919677798645812) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022420480244023328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1663115) (lf 3178821) (lf 8560226086891635212320) (lf 1663115)) (node (lf 26941055082509) (lf 786460) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 13690896460) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 882808887701962812) (lf 2056363) (lf 2056363))) (node (node (lf 12013707411) (lf 3506547) (lf 990910677626060856) (lf 12013707411)) (node (lf 11879702701) (lf 139648580960286) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 1144026463994544204) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 8560009903114404757516) (lf 2007251) (lf 2007251))) (node (node (lf 119859250970770) (lf 1035926879268028468) (lf 119859250970770) (lf 119859250970770)) (node (lf 101716906541208) (lf 11677384750) (lf 101716906541208) (lf 101716906541208)) (node (lf 136903762043033) (lf 1022407284762116108) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114361) (lf 7674692289463813898254) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 565253) (lf 3244321) (lf 6125057710773940551712) (lf 565253)) (node (lf 96218610196643) (lf 1117012563281772634) (lf 96218610196643) (lf 96218610196643)) (node (lf 97926681079912863791333380) (lf 13825065014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1022424878559035428) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3244369) (lf 7969840206738331500580) (lf 918828891447050372)) (node (lf 130304812916909) (lf 1144027563506122780) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 138552290541646) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 124809335259198) (lf 15906676909) (lf 15906676909))) (node (node (lf 83572884127876) (lf 3506557) (lf 990910678028714046) (lf 83572884127876)) (node (lf 837768498751226002) (lf 8412679154799943008286) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5704933443) (lf 981897974907617358) (lf 5704933443) (lf 5704933443)) (node (lf 8121131093) (lf 7010609501709550452748) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228128799) (lf 138547391594550) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 117659421818926) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832845004) (lf 1022405085873045518) (lf 14832845004) (lf 14832845004)) (node (lf 2072701) (lf 6789122476433113088020) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204817) (lf 3440941) (lf 7969786161343779700768) (lf 204817)) (node (lf 3825606697) (lf 810742494416699420) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 139646433132598) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757233557544) (lf 1022435873809694758) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 990895283255083046) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 136347495694364) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 139652339056726) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 120960775381080) (lf 16040911023) (lf 16040911023))) (node (node (lf 963857191810515078) (lf 1105948) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 981879282806997036) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486509076) (lf 136347495694420) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523817079) (lf 5903633721598635327502) (lf 8523817079) (lf 8523817079))) (node (node (lf 53328528793629) (lf 13825515598) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658617006051033448476) (lf 1135002771931267118) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6107619359) (lf 1022413882368851988) (lf 6107619359) (lf 6107619359)) (node (lf 17114783983) (lf 990888684977258516) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 90119) (lf 3260681) (lf 6936696430122569564182) (lf 90119)) (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 139650057355316) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876195) (lf 1022424877619511318) (lf 1876195) (lf 1876195))) (node (node (lf 1646761) (lf 3309881) (lf 990896382364074016) (lf 1646761)) (node (lf 11745468587) (lf 126450682740764) (lf 11745468587) (lf 11745468587)) (node (lf 5973286981) (lf 12483035194) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 882806688678707256) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 3260777) (lf 7231970454783723536440) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 7600896314765679738910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 139654620758136) (lf 131405666967751) (lf 131405666967751)) (node (lf 958547) (lf 990873291277369356) (lf 958547) (lf 958547))) (node (node (lf 14563942553) (lf 11678031918) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 1116987273641623596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 1135032458745249888) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66527500640313) (lf 7674593210272011567118) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335431) (lf 3277077) (lf 990893083158052886) (lf 1335431)) (node (lf 6641602578041397330052) (lf 136348368306260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 1144013269855109172) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 1022424878290599968) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 24740957921293) (lf 3342661) (lf 6789149506826970382372) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 16912449564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 125358016593996) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 1022431477239513148) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 3408249) (lf 7969849227131725791292) (lf 14161207443)) (node (lf 11879686289) (lf 7896134291938117009438) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 1117004865827766348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 6936723446222775697420) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 102263507337270) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858360472) (lf 981880382318624814) (lf 136351858360472) (lf 136351858360472)) (node (lf 1117012018962432152) (lf 846753702403866636) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712016057) (lf 7969849201842958352398) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1613957) (lf 3178789) (lf 990882088712699936) (lf 1613957)) (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 786486) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1022435873675477028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81604190059559036492267526) (lf 3375445) (lf 6789194543922755797030) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 981902372551442460) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 786516) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1022431477776384068) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 3408255) (lf 8560226106682844512324) (lf 47832447049751)) (node (lf 33538930286613) (lf 9150566932148176764958) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1135020364117311566) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 990895281510252556) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (node (lf 9224227824150620029098) (lf 126455514972206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305367) (lf 1022420479036063758) (lf 6510305367) (lf 6510305367)) (node (lf 1711436586065690684) (lf 7969714097152671875092) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 598041) (lf 3178801) (lf 7010591498306157215776) (lf 598041)) (node (lf 11879653543) (lf 1035922479140667420) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 1117010363385823286) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 846773493613166640) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3539291) (lf 990896382766727206) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 1117018059967332380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 136354072559706) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958121) (lf 127558584336488) (lf 1958121) (lf 1958121))) (node (node (lf 3825410071) (lf 125351036682247) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025317) (lf 113261241024556) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401623) (lf 1144040757645852756) (lf 5973401623) (lf 5973401623)) (node (lf 8523800679) (lf 7010438366023221690382) (lf 8523800679) (lf 8523800679))) (node (node (lf 10625756950164750401552) (lf 14362386518) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100906021037) (lf 98961684086836) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523538511) (lf 1022420479438716948) (lf 8523538511) (lf 8523538511)) (node (lf 17114833145) (lf 7674674278363839266836) (lf 17114833145) (lf 17114833145))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 7969714098252183502870) (lf 155659)) (node (lf 88255274378863047984037892) (lf 17046741118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 1116991671688134708) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 124809334931478) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3473723) (lf 7969876233336327274528) (lf 9597722763)) (node (lf 11745452195) (lf 12482723868) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 138550948364346) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 972878681226281016) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 3457387) (lf 8560136028093227171896) (lf 14027202705)) (node (lf 1450033) (lf 10603888670) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 8486430127586663841868) (lf 131405532684431) (lf 131405532684431)) (node (lf 974899) (lf 7969669056758351577100) (lf 974899) (lf 974899))) (node (node (lf 14698143891) (lf 12080685108) (lf 14698143891) (lf 14698143891)) (node (lf 66524279136297) (lf 9371909854331165917228) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 124805308178464) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 7010555459613533536270) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597579) (lf 3211543) (lf 7969840199041750106134) (lf 1597579)) (node (lf 8412526040113757855876) (lf 139646903238740) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 9150620987438333214772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 124809335013408) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 7231916400593078714404) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1035940071326973980) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 139651667968076) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 124809335242812) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190509587) (lf 3506553) (lf 7969885255928744820796) (lf 46731190509587)) (node (lf 3959857203) (lf 8486430102297896402974) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 963883575726997582) (lf 14027448521) (lf 14027448521)) (node (lf 2056371) (lf 6936768482219049484300) (lf 2056371) (lf 2056371))) (node (node (lf 1279055281669775372) (lf 113258623778870) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 11585104751533025091634) (lf 102266258800686) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1558312547387064394) (lf 1022424876948422668) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1024123) (lf 990906276760911886) (lf 1024123) (lf 1024123)))) (node (node (node (lf 581639) (lf 3309861) (lf 7010510433512864399392) (lf 581639)) (node (lf 1384489) (lf 10603446300) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 16912449590) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 1022418281623388198) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96216999387275) (lf 3490133) (lf 6936804525309719674918) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 1135024762163740700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 16912449620) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 1022431477910601798) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546408279848181766) (lf 3539327) (lf 990910678565584966) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 9298194927933650157598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 981902380672499858) (lf 981902372551442516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980582645) (lf 990896381021896716) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282391) (lf 927843786745823290) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860085) (lf 9150503890549486485550) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510272591) (lf 1022431474152505358) (lf 6510272591) (lf 6510272591)) (node (lf 16980549821) (lf 6936714443421567451156) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1253511) (lf 3309873) (lf 990893083829141536) (lf 1253511)) (node (lf 12416524453) (lf 11677319196) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 136347495694390) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016041) (lf 1022424879364341808) (lf 16712016041) (lf 16712016041))) (node (node (lf 5435957263) (lf 3490145) (lf 8560118009296671146032) (lf 5435957263)) (node (lf 105015240155303) (lf 1144052852273938460) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 15435874400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040730801) (lf 7010402336126691033100) (lf 16040730801) (lf 16040730801))) (node (node (lf 5972893717) (lf 10604290078) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 11543511084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 9371927891819419615318) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 8559964868217642598414) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805821584) (lf 786437) (lf 10805821584) (lf 10805821584)) (node (lf 138551150198956) (lf 1144013269854765108) (lf 138551150198956) (lf 138551150198956)) (node (lf 12913153246644708950046) (lf 1022431474555158548) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 17047716088) (lf 7231970434992514236436) (lf 17047716088) (lf 17047716088))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 6936723451720333836310) (lf 548883)) (node (lf 99517145063587) (lf 963883579015348302) (lf 99517145063587) (lf 99517145063587)) (node (lf 139650796044446) (lf 981883681256456244) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076771388835266596) (lf 1022413883174158368) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171595) (lf 3244349) (lf 990900780410650656) (lf 1171595)) (node (lf 12550758539) (lf 13825064988) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 9298140900131284402234) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 120958628094008) (lf 1958059) (lf 1958059))) (node (node (lf 3422724115) (lf 3359091) (lf 990899682509619256) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 125354929586206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071971074416656526) (lf 112156629172300) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111830139851395718072385586) (lf 7010483400919983849484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698373267) (lf 963869285229969460) (lf 14698373267) (lf 14698373267)) (node (lf 11511308765289750265880) (lf 9372062976718496792620) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048106303450790821912) (lf 1022395190134030348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775456473) (lf 6936804512115580141582) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 990896381692985366) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1035945570965700694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 1026922976333217846) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 1022413883442593828) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 3457357) (lf 7969822192339821985828) (lf 112711552868493)) (node (lf 103915728511141) (lf 113256140750876) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 13825212494) (lf 13893198019) (lf 13893198019)) (node (lf 1941709) (lf 1022424880303865918) (lf 1941709) (lf 1941709))) (node (node (lf 83418980840614172431630340) (lf 3391869) (lf 1044956072446328892) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 86867861733406) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 8412679181188222074958) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224480056518695862450) (lf 6936804511016068513804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121431) (lf 125353251864630) (lf 34636831121431) (lf 34636831121431)) (node (lf 105016045559979) (lf 837765194645454894) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569931) (lf 124809334849548) (lf 14698569931) (lf 14698569931)) (node (lf 2072827) (lf 7969669061156398088212) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1630343) (lf 3260711) (lf 6789194540624220913696) (lf 1630343)) (node (lf 7046766631) (lf 1026907583170199580) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 1035940071326974006) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 1130507971215212582) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96217938911371) (lf 3227993) (lf 8560118003799113007142) (lf 96217938911371)) (node (lf 1433647) (lf 1135026961187029020) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 125358687682646) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958095) (lf 1022435876628267088) (lf 1958095) (lf 1958095))) (node (node (lf 711652314142883974) (lf 98965106622492) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 1117010363385823316) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 5903624714399380570126) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819095695) (lf 1116994971095728186) (lf 12819095695) (lf 12819095695)) (node (lf 33538661785629) (lf 9371873826633658515502) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510207007) (lf 1022399588717477908) (lf 6510207007) (lf 6510207007)) (node (lf 139104127525053) (lf 6789149498030877360148) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253509) (lf 3473717) (lf 7674692299359418548256) (lf 1253509)) (node (lf 15637881001) (lf 98962489376796) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 1144039658134208566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 124809335144496) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3424613) (lf 990895283926171696) (lf 3288604689)) (node (lf 131403519221903) (lf 95668115193886) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 126459138850916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906513073) (lf 5903624713299868942348) (lf 15906513073) (lf 15906513073))) (node (node (lf 10268893333) (lf 1144001175831429150) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 138550008840236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 8486529212276024311894) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 6936696425724523053070) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 12080283700) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 1044959918052671508) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 8560136008302017871892) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1044956069761974292) (lf 155653)) (node (lf 12013854883) (lf 16644087928) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705567) (lf 126455917625396) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 846759199962005526) (lf 843875) (lf 843875))) (node (node (lf 1646737) (lf 3178809) (lf 7305766425083811184672) (lf 1646737)) (node (lf 3959808043) (lf 442396) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 12482936890) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 855785090914435128) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3178857) (lf 990906279042613296) (lf 11879456911)) (node (lf 131404458745999) (lf 86867861487646) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 138553901154406) (lf 5302181903) (lf 5302181903)) (node (lf 1071986469257216176) (lf 7010429357724455305228) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12416393365) (lf 11543830572) (lf 12416393365) (lf 12416393365)) (node (lf 31339772698647) (lf 8043708252224643252268) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 9298194960918998990938) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2039929) (lf 990879888481452046) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335429) (lf 3178773) (lf 7010591492808599076886) (lf 1335429)) (node (lf 125905692598437) (lf 8926265428) (lf 125905692598437) (lf 125905692598437)) (node (lf 5033730115) (lf 1035926877187604532) (lf 5033730115) (lf 5033730115)) (node (lf 134705543946405) (lf 1130506871300915232) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3195205) (lf 990910676015448096) (lf 1155085)) (node (lf 33538393350157) (lf 15301640220) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638077641) (lf 117661435084876) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 1022424880169648188) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 3539315) (lf 7231979464182001549372) (lf 14161191059)) (node (lf 11879702697) (lf 8412634118803669221406) (lf 11879702697) (lf 11879702697)) (node (lf 12396644407632502292552) (lf 963882476886474828) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007219) (lf 6493992581253686394892) (lf 2007219) (lf 2007219))) (node (node (lf 119859250970762) (lf 1116991672560844852) (lf 119859250970762) (lf 119859250970762)) (node (lf 136351858458792) (lf 918829986595913774) (lf 136351858458792) (lf 136351858458792)) (node (lf 136354006221000) (lf 1022408384273760268) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641238745) (lf 7969840194643703595022) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1155205) (lf 3277089) (lf 6789140497428692369440) (lf 1155205)) (node (lf 127004935774371) (lf 139646433230853) (lf 127004935774371) (lf 127004935774371)) (node (lf 97926681115941660810297348) (lf 688182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 1022425978070679588) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891648401540) (lf 3260753) (lf 990895283120865316) (lf 918828891648401540)) (node (lf 130304007577741) (lf 117653516222492) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 139651802185806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484301) (lf 138003474792510) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 3539325) (lf 7969885260326791331908) (lf 810731505810817156)) (node (lf 1482805) (lf 9150548917749667250206) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 9150566958536455831630) (lf 5704933395) (lf 5704933395)) (node (lf 8121131061) (lf 7231970430594467725324) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080563215) (lf 139646903238710) (lf 2080563215) (lf 2080563215)) (node (lf 12819325107) (lf 119858445107246) (lf 12819325107) (lf 12819325107)) (node (lf 16913244378) (lf 1022408384407977998) (lf 16913244378) (lf 16913244378)) (node (lf 1711436586065756268) (lf 6936696429023057936404) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 335889) (lf 3457325) (lf 990888685782564896) (lf 335889)) (node (lf 7046832169) (lf 94561624227868) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768159698950) (lf 117654187327542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257893) (lf 124809335062566) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 8560136018197622521894) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 138546787385372) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 14630518874) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718415) (lf 124809335472216) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 113258757996572) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 94564442882092) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 138546787385428) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 6124994650483552600078) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625473221738958618640) (lf 13825531982) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11658900734476825231388) (lf 1144009971320225838) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 8523571279) (lf 828743701940862996) (lf 8523571279) (lf 8523571279)) (node (lf 17114783935) (lf 6936804515414115024916) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 7010483406417541988374) (lf 155655)) (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216607263) (lf 963869282075836468) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 1022425977131155478) (lf 1892579) (lf 1892579))) (node (node (lf 7379454317793767374980) (lf 3359035) (lf 8560145022098342395936) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 136347495350300) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 125356808634426) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 1022424879901212728) (lf 1941731) (lf 1941731))) (node (node (lf 14026940557) (lf 3309929) (lf 7674692312553558081592) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 837756398552432670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 139654889193596) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 8559955859918876213260) (lf 958515) (lf 958515))) (node (node (lf 14564139161) (lf 11678048302) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 8043744281021662281772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1144039658134208608) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 7969741115451901263886) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597575) (lf 3293461) (lf 7010609507207108591638) (lf 1597575)) (node (lf 8412490009117514285188) (lf 136347495596039) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 8486529193584326639668) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1022425977802244128) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42333143965709) (lf 3162439) (lf 7010510435711887654948) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 17046683676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 126457528238156) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 972880880249536572) (lf 7315693645) (lf 7315693645))) (node (node (lf 1466515) (lf 3424633) (lf 990896384243122236) (lf 1466515)) (node (lf 797232803100295312) (lf 8043708244528061857822) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396644407632368042000) (lf 1135019264605683788) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023603) (lf 7010510422517748121612) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477269) (lf 1089590) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116994424494424216) (lf 95663954509870) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 1022420478901846028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16711884985) (lf 990896381156114446) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 122887) (lf 3195173) (lf 8560027928508030550048) (lf 122887)) (node (lf 1035920284480454790) (lf 1135043454465704056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 918844288368394372) (lf 15301640246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 124809335046180) (lf 1908841) (lf 1908841))) (node (node (lf 81605370651179753903570950) (lf 3391829) (lf 6936768496512700645414) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 117654187327516) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386436) (lf 15301640276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143))) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 990910678431367236) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 9371927861033094037534) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1144027563506270286) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 8560136003903971360780) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805829775) (lf 12482723847) (lf 10805829775) (lf 10805829775)) (node (lf 1548349) (lf 136351119769646) (lf 1548349) (lf 1548349)) (node (lf 6510305359) (lf 1130507969604599822) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050675347516) (lf 990879888884105236) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598057) (lf 3211569) (lf 7305739403486046912544) (lf 598057)) (node (lf 12416524455) (lf 1116987273641295900) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 1026940568519524406) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712016101) (lf 1022420481317765168) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140973581) (lf 3162463) (lf 990906278371524646) (lf 1140973581)) (node (lf 97318524510375) (lf 1144039658134208540) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 138553095848026) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 138004280344680) (lf 16040927441) (lf 16040927441))) (node (node (lf 5972893719) (lf 126450682527751) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025301) (lf 11543412780) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1144050653250650196) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 7231799294908138962958) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521290481808) (lf 14362402902) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100905971885) (lf 98962489393204) (lf 139100905971885) (lf 139100905971885)) (node (lf 5839118367) (lf 1130506870495608852) (lf 5839118367) (lf 5839118367)) (node (lf 2089213) (lf 7969822183543728963604) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 286731) (lf 3260685) (lf 990879889018322966) (lf 286731)) (node (lf 88255274414891845003001860) (lf 17046683655) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551768223) (lf 8043744285419708792884) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 1044959918186889238) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155211) (lf 3506491) (lf 990899680899006496) (lf 1155211)) (node (lf 12550791339) (lf 981886979388424220) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 139650460008506) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1022435875017654328) (lf 1958115) (lf 1958115))) (node (node (lf 7674638256168252850316) (lf 3539307) (lf 7674701319752812838968) (lf 7674638256168252850316)) (node (lf 26941189365801) (lf 117658348077086) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071971074416656582) (lf 9298086866831360507980) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 811091) (lf 990874390789013516) (lf 811091) (lf 811091))) (node (node (lf 12550660235) (lf 918833288956182580) (lf 12550660235) (lf 12550660235)) (node (lf 66524279136281) (lf 9371927868729675431980) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 138001326563388) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130793) (lf 7674638246268285353998) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1335443) (lf 3227927) (lf 990895282181341206) (lf 1335443)) (node (lf 1368103) (lf 117654187327493) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 138003474546720) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 990888686051000356) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 1117004865827602460) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 13825114190) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 138003474776124) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 3187075) (lf 7969930291925018607676) (lf 46732801187861)) (node (lf 3959873587) (lf 9298086841542593069086) (lf 3959873587) (lf 3959873587)) (node (lf 14027448465) (lf 113256140800078) (lf 14027448465) (lf 14027448465)) (node (lf 1859795) (lf 7674638245168773726220) (lf 1859795) (lf 1859795))) (node (node (lf 1279055281468375052) (lf 8926167094) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11585104751533025091626) (lf 7600896323561772761134) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 121510733439179) (lf 1022425976460066828) (lf 121510733439179) (lf 121510733439179)) (node (lf 1040507) (lf 5903633724897170210836) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1171591) (lf 3162407) (lf 7969741125347505913888) (lf 1171591)) (node (lf 2751782949) (lf 927828389891653660) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 17046683702) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500755017) (lf 846767996055027750) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 96217938927759) (lf 3424599) (lf 7231952430489609371686) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 1144031961552699420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301387) (lf 17046683732) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449731119) (lf 1022435875957178438) (lf 7449731119) (lf 7449731119))) (node (node (lf 118207768879251) (lf 86870478536732) (lf 990910679236673616) (lf 118207768879251)) (node (lf 93091568007182266614972436) (lf 9372062969021915398174) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972369477) (lf 117654187327572) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114405) (lf 990899679556829196) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282383) (lf 102263507550266) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 7896134300734210031662) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523620439) (lf 1022435872199081998) (lf 8523620439) (lf 8523620439)) (node (lf 16980484317) (lf 7231862348601457147924) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1384583) (lf 3375413) (lf 8560118000500578123808) (lf 1384583)) (node (lf 15637749925) (lf 98959670804508) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 138546787385398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 1022425978875985968) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731789) (lf 3514795) (lf 7010609521500759752752) (lf 2214731789)) (node (lf 97318524477583) (lf 6641602572536254922782) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 16643981408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941737) (lf 7674485122781442850828) (lf 1941737) (lf 1941737))) (node (node (lf 3825475609) (lf 10603446279) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 125355869110316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1026938369496318038) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 6125039686479826386958) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521290481808) (lf 1089632) (lf 88521290481808) (lf 88521290481808)) (node (lf 1135011022429913260) (lf 102266661453876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12913288357932064948254) (lf 1022435872601735188) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3162371) (lf 7674692292762348781588) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 7674593214670058078230) (lf 548899)) (node (lf 99517413499043) (lf 113258758144078) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196232862) (lf 8412697181293080428596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307766132933) (lf 1130500274231050272) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476787339) (lf 3277117) (lf 8560181050895361425440) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 688156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1116994970223116346) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1044959920468590648) (lf 1859787) (lf 1859787))) (node (node (lf 5570207763) (lf 3391859) (lf 990900782021263416) (lf 5570207763)) (node (lf 1369121227842846736) (lf 126454441230366) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071971074416623758) (lf 1026932871938080844) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023669) (lf 7674566187574735667212) (lf 2023669) (lf 2023669))) (node (node (lf 14698373259) (lf 981883683739484212) (lf 14698373259) (lf 14698373259)) (node (lf 11511308765289616048152) (lf 810743594062610478) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 1022398488668962828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456441) (lf 7010591488410552565774) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 106501) (lf 3490077) (lf 990900779739562006) (lf 106501)) (node (lf 88859811084653856798556166) (lf 1035945571099918422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042054213) (lf 1035930175722176566) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 1022418281489170468) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 774698310208405636) (lf 3490125) (lf 990893084097576996) (lf 774698310208405636)) (node (lf 97318390243469) (lf 1026933971449659420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 125358150811726) (lf 14698537163) (lf 14698537163)) (node (lf 1941677) (lf 1022431477373730878) (lf 1941677) (lf 1941677))) (node (node (lf 83418980840616371656237060) (lf 3416479) (lf 990899682912272446) (lf 83418980840616371656237060)) (node (lf 12148170899) (lf 1116979577060229150) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8486466157483194499150) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7010591487311040937996) (lf 2007157) (lf 2007157))) (node (node (lf 2214846487) (lf 126452763508790) (lf 2214846487) (lf 2214846487)) (node (lf 12819341499) (lf 112161863598126) (lf 12819341499) (lf 12819341499)) (node (lf 1126020867820241098) (lf 138003474382860) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089211) (lf 990874391325884436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 57349) (lf 3309863) (lf 6936768493214165762080) (lf 57349)) (node (lf 3288670245) (lf 1035914782559158300) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 1117004865827602486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 1022424878693253158) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124955787) (lf 3277145) (lf 7010609516003201613862) (lf 113810124955787)) (node (lf 34637904994343) (lf 1144034160575987740) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 126458199326806) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958063) (lf 124809335406672) (lf 1958063) (lf 1958063))) (node (node (lf 7895918115861830975622) (lf 102263507337244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 7527082324569524437036) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308436063486623812) (lf 1035947767908483156) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 7010429358823966933006) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014031999119) (lf 1135009369605242938) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570810925) (lf 1144009971320127534) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523620383) (lf 1022405086275698708) (lf 8523620383) (lf 8523620383)) (node (lf 9335178535360133824700) (lf 6936723450620822208532) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384581) (lf 3506485) (lf 7969840204539308245024) (lf 1384581)) (node (lf 8560118009301034123428) (lf 1026919677798285340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489704943750) (lf 1144040757645852726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 138003474677808) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 3457381) (lf 7674701315354766327856) (lf 5436088337)) (node (lf 105015105904807) (lf 7600842271570151194654) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 1908945) (lf 6051198665889813790732) (lf 1908945) (lf 1908945))) (node (node (lf 10805780631) (lf 810742494416699399) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930803) (lf 139649520484396) (lf 34638441930803) (lf 34638441930803)) (node (lf 118211661586583) (lf 9150611998930776129622) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 7010483402019495477262) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148511) (lf 117659824472116) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 1022405086409916438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3449251) (lf 7674701299961603538964) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 6493974572352735019030) (lf 286725)) (node (lf 12013887651) (lf 16644104312) (lf 12013887651) (lf 12013887651)) (node (lf 34638307647519) (lf 136351522422836) (lf 34638307647519) (lf 34638307647519)) (node (lf 811075) (lf 1022420479572934678) (lf 811075) (lf 811075))) (node (node (lf 1384601) (lf 3227961) (lf 7674701306558673305632) (lf 1384601)) (node (lf 3959775267) (lf 113254932594716) (lf 3959775267) (lf 3959775267)) (node (lf 7047028807) (lf 117660227125306) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1022421581366280248) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 3211625) (lf 990910677089189936) (lf 14026940559)) (node (lf 7010555477762724118670) (lf 1035914782559354910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 139653412798566) (lf 114912858300615) (lf 114912858300615)) (node (lf 974965) (lf 7674512144379207122956) (lf 974965) (lf 974965))) (node (node (lf 14563877013) (lf 1026915281966759980) (lf 14563877013) (lf 14563877013)) (node (lf 34638307581975) (lf 963864884029325356) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 9372063002007264231514) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440164409) (lf 8560009904213916385294) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1138823) (lf 3195157) (lf 7674674279463350894614) (lf 1138823)) (node (lf 125906229469349) (lf 6443139079) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 1116991671688233012) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 1022421579755667488) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 15944059559947) (lf 3227973) (lf 8560262115688654241824) (lf 15944059559947)) (node (lf 33538124849165) (lf 15435874332) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 119860458373196) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 891816086956720188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237139) (lf 3252619) (lf 7305766440476973973564) (lf 1237139)) (node (lf 11879702673) (lf 8486421095098641645598) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 9150548943038434689100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 6789140486433576091660) (lf 2056439) (lf 2056439))) (node (node (lf 119859250872458) (lf 1135006071070359604) (lf 119859250872458) (lf 119859250872458)) (node (lf 136351858458776) (lf 927837185984872494) (lf 136351858458776) (lf 136351858458776)) (node (lf 119311374549144) (lf 1022413881831981068) (lf 119311374549144) (lf 119311374549144)) (node (lf 136905641238713) (lf 990895281644470286) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1220741) (lf 3293473) (lf 6936714450018637217824) (lf 1220741)) (node (lf 127005338427555) (lf 139647037456480) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713432342723) (lf 14362001462) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 1022431475628900388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3293521) (lf 990896382632509476) (lf 1171471)) (node (lf 103915460010125) (lf 6443139100) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 14362001492) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 1044959920871243838) (lf 16980484269) (lf 16980484269))) (node (node (lf 98966046916740) (lf 3359103) (lf 990900782826569796) (lf 98966046916740)) (node (lf 31339638579221) (lf 9371909846634584522782) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107619411) (lf 9371927887421373104206) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 7674692288364302270476) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228112407) (lf 139647037456438) (lf 4228112407) (lf 4228112407)) (node (lf 12819325099) (lf 11677728814) (lf 12819325099) (lf 12819325099)) (node (lf 138553297944780) (lf 1022413881966198798) (lf 138553297944780) (lf 138553297944780)) (node (lf 14020088513050675347516) (lf 7010483405318030360596) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598033) (lf 3457327) (lf 8560081971703559094304) (lf 598033)) (node (lf 7046897705) (lf 11543085084) (lf 7046897705) (lf 7046897705)) (node (lf 118210990497987) (lf 1026938369496236086) (lf 118210990497987) (lf 118210990497987)) (node (lf 136904835916005) (lf 1044959919260631078) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842271574581174406) (lf 3473755) (lf 7674701309857208188966) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 139646433230876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301325) (lf 125358956118106) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 138003475005528) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 117656804573212) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 102266124582956) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 139646433230932) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 6789077437138304417806) (lf 8121147479) (lf 8121147479))) (node (node (lf 87046200935750735069642768) (lf 1089620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399665325) (lf 837768490630168628) (lf 103916399665325) (lf 103916399665325)) (node (lf 6107553823) (lf 1022418280415428628) (lf 6107553823) (lf 6107553823)) (node (lf 17114718399) (lf 7010591491709087449108) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 7231844335302459260950) (lf 286727)) (node (lf 55528894341157) (lf 16912539772) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911243935) (lf 98962489638964) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 1022431474689376278) (lf 1859779) (lf 1859779))) (node (node (lf 1138699) (lf 3391803) (lf 7305793446681575456800) (lf 1138699)) (node (lf 12550774955) (lf 138546787041308) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 126456320278586) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1022425979412856888) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 3342697) (lf 7969840217733447778360) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 112160789856286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 8043708269816829296716) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 6936651388628737638412) (lf 974947) (lf 974947))) (node (node (lf 7969822190145161576596) (lf 1144009971924451374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 963864884700430380) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1144052852273938528) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164280) (lf 990883187016384526) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1204363) (lf 3326229) (lf 7305757412386998288406) (lf 1204363)) (node (lf 8412526037914533249156) (lf 136348502523988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 9150611980239078457396) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1022431475360464928) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217805837) (lf 3211591) (lf 6789194542823244169252) (lf 42334217805837)) (node (lf 97318390292645) (lf 112156629106716) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996939) (lf 136353133035596) (lf 5167996939) (lf 5167996939)) (node (lf 7315693613) (lf 1022435875286089788) (lf 7315693613) (lf 7315693613))) (node (node (lf 1728659) (lf 3449251) (lf 8560145037491505184828) (lf 1728659)) (node (lf 1466419) (lf 927828391100006430) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 1144026463994642508) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 7969741114352389636108) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477261) (lf 1105974) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 1035923578652377134) (lf 1531963) (lf 1531963)) (node (lf 136354006106264) (lf 1130506869958737932) (lf 136354006106264) (lf 136354006106264)) (node (lf 136904835801273) (lf 990900779202691086) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 188423) (lf 3227941) (lf 6789149504627947126816) (lf 188423)) (node (lf 1035923583082487942) (lf 1144050653720461432) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412634141899923931268) (lf 15435874358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1044959919126413348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723237347941498886) (lf 3424597) (lf 990888686185218086) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 1035945568885194780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386380) (lf 15435874388) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 124809335308356) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 8560262135479863541828) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 1144001175227203614) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 9298194954321929224270) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 7674701295563557027852) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819112095) (lf 12483354682) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504365) (lf 138550143057966) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523620443) (lf 1022424877082640398) (lf 8523620443) (lf 8523620443)) (node (lf 1711436585663037500) (lf 8560009907512451268628) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 79791760605869320014184452) (lf 3244337) (lf 7674674284960909033504) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 1135001672419213340) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 1035947767908483126) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 1022421580829409328) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731791) (lf 3277151) (lf 6936804530807277813808) (lf 2214731791)) (node (lf 105015240155307) (lf 1117019159478976540) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960629901) (lf 139652607492186) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958097) (lf 5903597691702104670220) (lf 1958097) (lf 1958097))) (node (node (lf 2214797333) (lf 136347495137287) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839052823) (lf 981902372954128470) (lf 5839052823) (lf 5839052823)) (node (lf 8523800631) (lf 7969669057857863204878) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521290481808) (lf 14630821978) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 1026919677798301748) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523538463) (lf 1022424877485293588) (lf 8523538463) (lf 8523538463)) (node (lf 2089209) (lf 990893083023835156) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 548875) (lf 3293453) (lf 8560009908611962896406) (lf 548875)) (node (lf 88255274414894044227608580) (lf 17046757502) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105015844126878) (lf 963869282746941492) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 1022407286104293408) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3522875) (lf 8560172043696106668064) (lf 11476770955)) (node (lf 11745452171) (lf 1144016568389681180) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 7896134307331279798330) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 120958627897400) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 3285391) (lf 7969849224932702535736) (lf 1204243)) (node (lf 26941189365777) (lf 119857371365406) (lf 26941189365777) (lf 26941189365777)) (node (lf 936862535504150670) (lf 9371873843126332932172) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 811059) (lf 6493974566855176880140) (lf 811059) (lf 811059))) (node (node (lf 14698143883) (lf 927840488210939956) (lf 14698143883) (lf 14698143883)) (node (lf 11511025036863824265240) (lf 1116987273641721900) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865737) (lf 124807724097604) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130777) (lf 7969786151448175050766) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597587) (lf 3277079) (lf 7674701301061115166742) (lf 1597587)) (node (lf 30239724216359) (lf 117656804655190) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530505150531) (lf 12482723894) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 1044959918857977888) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136398098436) (lf 3342663) (lf 8560081973902582349860) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 1144026463994478620) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 117661569302606) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 1044938474623098940) (lf 1941733) (lf 1941733))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 990906279847919676) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 9371873817837565493278) (lf 3959840787) (lf 3959840787)) (node (lf 14027432137) (lf 8043744299713359953998) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 7969786150348663422988) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 117656670355510) (lf 1302559) (lf 1302559)) (node (lf 11585104750433446281258) (lf 7896044228741662457902) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853203) (lf 1022431474018287628) (lf 14832853203) (lf 14832853203)) (node (lf 1007707) (lf 6789077440436839301140) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1237127) (lf 3211559) (lf 990883188224344096) (lf 1237127)) (node (lf 3288670247) (lf 963857187447488540) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 963882476215304246) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1022420480646676518) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113810124972175) (lf 3178841) (lf 7674674288259443916838) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 119853210615836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 119861129461846) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958119) (lf 124809335324742) (lf 1958119) (lf 1958119))) (node (node (lf 118208171548823) (lf 98964972404764) (lf 8560262142076933308496) (lf 118208171548823)) (node (lf 93091568025196665124454420) (lf 9372080983420424912926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 1026938369496236116) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114357) (lf 990910674673270796) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546511) (lf 963872583764852794) (lf 10671546511) (lf 10671546511)) (node (lf 68723570860077) (lf 8043708253324154880046) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510272543) (lf 124809334865934) (lf 6510272543) (lf 6510272543)) (node (lf 16980353213) (lf 7969732111551181389844) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1646727) (lf 3391797) (lf 7010609512704666730528) (lf 1646727)) (node (lf 12416589993) (lf 12080021532) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 139646433230902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1022431476434206768) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3375461) (lf 7674692308155511570480) (lf 3288473613)) (node (lf 105015240155279) (lf 94568603549726) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 16912449632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941713) (lf 7969633027961332547596) (lf 1941713) (lf 1941713))) (node (node (lf 5972959257) (lf 10604306462) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 126455380754476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1135024762163822678) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 6493974567954688507918) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805772432) (lf 786439) (lf 10805772432) (lf 10805772432)) (node (lf 138551150149804) (lf 112162266251316) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510288977) (lf 124809334915092) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 7969840197942238478356) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 990883187553255446) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1144027564110495822) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650795946142) (lf 9150566944242804670516) (lf 139650795946142) (lf 139650795946142)) (node (lf 134705812644037) (lf 1022418281220735008) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624270987) (lf 3350935) (lf 7969930276531855818784) (lf 13624270987)) (node (lf 1417261) (lf 14362001436) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1144016568389992506) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 855787289937690684) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 3424627) (lf 7969930289725995352120) (lf 10134659219)) (node (lf 1369121227708629008) (lf 136350046027806) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1071970524325265550) (lf 1035940071327039564) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056437) (lf 7969714092754625363980) (lf 2056437) (lf 2056437))) (node (node (lf 102265185779850) (lf 1026919680013271092) (lf 102265185779850) (lf 102265185779850)) (node (lf 136901614280873) (lf 98967723868206) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 1022399588180606988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114409) (lf 990893082621181966) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 172037) (lf 3178785) (lf 990906277297782806) (lf 172037)) (node (lf 88859811120682653817520134) (lf 1117010363385823237) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 1116994970222805046) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 846766896543399972) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3178833) (lf 8560118002699601379364) (lf 918813498284261508)) (node (lf 130304007577765) (lf 1035941170838618140) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 126457662455886) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 972881979761164350) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516071190675) (lf 3441021) (lf 7969930293024530235454) (lf 99516071190675)) (node (lf 12550824099) (lf 8043744273325080887326) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 9298122896727891165262) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 7969822179145682452492) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 126452897726518) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685107379) (lf 113261375242286) (lf 12685107379) (lf 12685107379)) (node (lf 139103053766861) (lf 1044959917515800588) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056411) (lf 6051252713483388846100) (lf 2056411) (lf 2056411)))) (node (node (node (lf 139271) (lf 3326247) (lf 7010555469509138186272) (lf 139271)) (node (lf 3825541157) (lf 1116979577059786780) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 1026933971449659446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1022425978204897318) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198828687) (lf 3293529) (lf 7674692302657953431590) (lf 113811198828687)) (node (lf 26941189316623) (lf 125351037239324) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 136353804124246) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 138003474939984) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 1089564) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995749) (lf 11543167020) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623764) (lf 125351037239380) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1135043461982748852) (lf 7969660050658608447502) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 855771900802154638) (lf 13691297868) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570810909) (lf 8043744282121173909550) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107619407) (lf 1022407285298987028) (lf 6107619407) (lf 6107619407)) (node (lf 2089087) (lf 990883187419037716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646725) (lf 3408183) (lf 990895282852429856) (lf 1646725)) (node (lf 1400875) (lf 1035926877187244060) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1144050653250650166) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 1044959919931719728) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 3506533) (lf 7969849220534656024624) (lf 5436219409)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465223) (lf 138553766936676) (lf 5436465223) (lf 5436465223)) (node (lf 1908913) (lf 6493920523659648335884) (lf 1908913) (lf 1908913))) (node (node (lf 12416393367) (lf 94566925910060) (lf 12416393367) (lf 12416393367)) (node (lf 31339772796951) (lf 7600977387255553949740) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 7231844330904412749838) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 119858847760436) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 1022408384944848918) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 7969849205141493235732) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 6789122477532624715798) (lf 548869)) (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 138550545711156) (lf 69823216672815) (lf 69823216672815)) (node (lf 811043) (lf 1130507970141470742) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3277113) (lf 7969849211738563002400) (lf 1646745)) (node (lf 3959775243) (lf 119852807667740) (lf 3959775243) (lf 3959775243)) (node (lf 5436416069) (lf 119859250413626) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 1130507972423172152) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715085) (lf 3228009) (lf 7010609525898806263864) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 102265185058846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 138555109113976) (lf 114912858300559) (lf 114912858300559)) (node (lf 958563) (lf 7969660049559096819724) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 95661135872005) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 94564443127852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270018969750) (lf 9372081016405773746266) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66528306077753) (lf 6936723447322287325198) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1204359) (lf 3227925) (lf 7969822184643240591382) (lf 1204359)) (node (lf 125906229502117) (lf 125353251864660) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1135006070466150452) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 1130507970812559392) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 42333143932939) (lf 3293509) (lf 1044956070567280672) (lf 42333143932939)) (node (lf 90673421238059478307651620) (lf 16643981340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 13690994764) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 936852083230507068) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3375481) (lf 7674701321951836094524) (lf 12013723795)) (node (lf 11879686313) (lf 9371864810638310735902) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502292496) (lf 8486484170782192386124) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 6936714439023520940044) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952547978) (lf 1144013269854748677) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1116994424494424216) (lf 963865983540707374) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136354006220952) (lf 1022418279878557708) (lf 136354006220952) (lf 136354006220952)) (node (lf 16712016089) (lf 7674701296663068655630) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1351813) (lf 3326241) (lf 7010501426313609642016) (lf 1351813)) (node (lf 783718705347707014) (lf 1035953267547095140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840311491) (lf 14630469686) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 972867686110003236) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 25840603766799) (lf 3342673) (lf 990899681167441956) (lf 25840603766799)) (node (lf 130304812884133) (lf 139646433132572) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 14630469716) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1022425980218163268) (lf 15906480301) (lf 15906480301))) (node (node (lf 98966248267908) (lf 3383707) (lf 7969930296323065118788) (lf 98966248267908)) (node (lf 33538930286629) (lf 981871586628550686) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 1117005965339394126) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 7969840193544191967244) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228112399) (lf 12482723845) (lf 4228112399) (lf 4228112399)) (node (lf 12550824107) (lf 125356003328046) (lf 12550824107) (lf 12550824107)) (node (lf 16913244364) (lf 846754801915494414) (lf 16913244364) (lf 16913244364)) (node (lf 1711436586065756220) (lf 7674566191972782178324) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 335897) (lf 3522863) (lf 6936804522011184791584) (lf 335897)) (node (lf 11342766245) (lf 918828887084204060) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 1035945568885194806) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 1022418282294476848) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574514024582) (lf 3490139) (lf 7969849215037097885734) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 1035953265466703900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 126458467762266) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040714415) (lf 1044959922616074328) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797335) (lf 9060483100) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401671) (lf 1117018059967332436) (lf 5973401671) (lf 5973401671)) (node (lf 8121147447) (lf 6936651389728249266190) (lf 8121147447) (lf 8121147447))) (node (node (lf 10625756950164884619280) (lf 1106004) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021045) (lf 12080037940) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523571231) (lf 846758100450377748) (lf 8523571231) (lf 8523571231)) (node (lf 1148555360443678910) (lf 7231952420594004721684) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 7674566193072293806102) (lf 548871)) (node (lf 88253503491431971867082756) (lf 17046683653) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 1026919677798547508) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 1022435872735952918) (lf 1859747) (lf 1859747))) (node (node (lf 1006739467) (lf 3440955) (lf 7674728328156437577760) (lf 1006739467)) (node (lf 11611234443) (lf 139646432886812) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 136351925076026) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1022431476971077688) (lf 1941707) (lf 1941707))) (node (node (lf 14027071633) (lf 3359083) (lf 990895284463042616) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 113260301500446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 927853679867445324) (lf 113813078204559) (lf 113813078204559)) (node (lf 974931) (lf 7010438364923710062604) (lf 974931) (lf 974931))) (node (node (lf 12550660243) (lf 98964972421172) (lf 12550660243) (lf 12550660243)) (node (lf 66524279136309) (lf 9150548925446248644652) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 9372063007504822370404) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466033208) (lf 6936768483318561112078) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335435) (lf 3162391) (lf 7674692293861860409366) (lf 1335435)) (node (lf 8412526040113556504708) (lf 138547391594580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 9371972909123995729972) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1022435873407041568) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 6936768495413189017636) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 1026932871938015260) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 138552156323916) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 120958896332860) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3473785) (lf 990899682778054716) (lf 1220629)) (node (lf 3691421747) (lf 8412643126002923978782) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 9150621000632472748108) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 990883186882166796) (lf 2056403) (lf 2056403))) (node (node (lf 33537050976269) (lf 112159112134710) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 1135002771930923054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1022421578413490188) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 7969930266636251168782) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 319495) (lf 3260709) (lf 6936723457217891975200) (lf 319495)) (node (lf 1035923583015338118) (lf 774706000279355420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 16643981366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 1022413883576811558) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590043142) (lf 3473749) (lf 8560081975002093977638) (lf 81605370723245044590043142)) (node (lf 8707709976289488486564) (lf 1117010363385823260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 16643981396) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735119) (lf 1044959921273897028) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 3506559) (lf 990906280519008326) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 9371972897029367824414) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 9372062995410194464846) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 7969849200743446724620) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357582479) (lf 918836587491065914) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504349) (lf 139649654702126) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305311) (lf 1022425976594284558) (lf 6510305311) (lf 6510305311)) (node (lf 16980549853) (lf 6493992585651732906004) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1187975) (lf 3260721) (lf 7969822190140798730272) (lf 1187975)) (node (lf 11879653541) (lf 810743593928343580) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 1117012562409111606) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016073) (lf 1130507971886301232) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473615) (lf 3318163) (lf 990893084902883376) (lf 3288473615)) (node (lf 97318524510351) (lf 1144050653250650140) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 15301640288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958065) (lf 6789041407241773760524) (lf 1958065) (lf 1958065))) (node (node (lf 3825410069) (lf 10603446277) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 119858310889516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 9298140915524447191126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 990874390923231246) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805821592) (lf 14630838362) (lf 10805821592) (lf 10805821592)) (node (lf 138551150198964) (lf 1116991671687888948) (lf 138551150198964) (lf 138551150198964)) (node (lf 8523472927) (lf 1022425976996937748) (lf 8523472927) (lf 8523472927)) (node (lf 2072825) (lf 7010609506107596963860) (lf 2072825) (lf 2072825))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7010501420816051503126) (lf 286739)) (node (lf 95119098552483) (lf 1117004866700378188) (lf 95119098552483) (lf 95119098552483)) (node (lf 139650796044462) (lf 9371909858729212428340) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 1022408385615937568) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3195197) (lf 7969885240535582031904) (lf 13624254603)) (node (lf 12550758563) (lf 13690830876) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 102261024522298) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 124809335210040) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 3482023) (lf 990896383974686776) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 10603986974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781587041621250719886) (lf 963882476215369804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 6789122472035066576908) (lf 679987) (lf 679987))) (node (node (lf 14698373279) (lf 98964972666932) (lf 14698373279) (lf 14698373279)) (node (lf 94300641405253634983526424) (lf 1135001672419639340) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103971162662587912732344344) (lf 138003205611608) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130745) (lf 990888684574605326) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597603) (lf 3293463) (lf 7969849206241004863510) (lf 1597603)) (node (lf 56628540203047) (lf 1026938371845161046) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021443) (lf 102261024309302) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 1022408385884373028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112711552835723) (lf 3440973) (lf 7231952429390097743908) (lf 112711552835723)) (node (lf 103915460059277) (lf 981897974504865820) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 119860592590926) (lf 13758980235) (lf 13758980235)) (node (lf 2072813) (lf 1044959920737026108) (lf 2072813) (lf 2072813))) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 990910677894496316) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 963857187447930910) (lf 12550840499) (lf 12550840499)) (node (lf 14027432081) (lf 963883576398102606) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 990888684440387596) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 119855693643830) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751532957909034) (lf 8043618181331607306286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853195) (lf 1022435872064864268) (lf 14832853195) (lf 14832853195)) (node (lf 1007675) (lf 6936651393026784149524) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3227943) (lf 8560036935707285307424) (lf 1368199)) (node (lf 3825541159) (lf 86867861291036) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 981896874993221686) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1022421580158320678) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198713999) (lf 3211609) (lf 990893084231794726) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 1117012562409111580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 14362083414) (lf 121509793849541) (lf 121509793849541)) (node (lf 2089199) (lf 1044959921408114758) (lf 2089199) (lf 2089199))) (node (node (lf 118208171532435) (lf 98959536390151) (lf 1044956074325377112) (lf 118208171532435)) (node (lf 103916265447603) (lf 95669054717996) (lf 103916265447603) (lf 103916265447603)) (node (lf 46734814781461) (lf 1035945568885194836) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 1044956069225103372) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819095703) (lf 1026922978548154426) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860061) (lf 8486430111093989425198) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620431) (lf 138003474399246) (lf 8523620431) (lf 8523620431)) (node (lf 139104664395965) (lf 990882087907393556) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1187973) (lf 3424565) (lf 7231970441589584003104) (lf 1187973)) (node (lf 15637815465) (lf 918833285130780700) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1035953265466703926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1022435874480783408) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3391845) (lf 7969840213335401267248) (lf 5435957261)) (node (lf 131404458762415) (lf 783713200205316126) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 17046683744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941681) (lf 990869992742436876) (lf 1941681) (lf 1941681))) (node (node (lf 5973155865) (lf 927828393717252126) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 136350985551916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1144031961552781398) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 6789122473134578204686) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 1106016) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 113261777895476) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 138003474448404) (lf 6510288929) (lf 6510288929)) (node (lf 3227907) (lf 990895282047123476) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 7010555464011580047382) (lf 1138821)) (node (lf 125906229436579) (lf 117656804573268) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019321196232862) (lf 9371927873127721943092) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 134705812644005) (lf 846764697520144416) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1400971) (lf 3547567) (lf 990906277968871456) (lf 1400971)) (node (lf 33538393350181) (lf 14630469660) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 113263388508236) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 1022421581634715708) (lf 2056395) (lf 2056395))) (node (node (lf 1220755) (lf 3473779) (lf 990906279579484216) (lf 1220755)) (node (lf 97318524526761) (lf 138549069316126) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 1117004865827668044) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 990879888347234316) (lf 2007267) (lf 2007267))) (node (node (lf 119857371824266) (lf 1026919677798285319) (lf 119857371824266) (lf 119857371824266)) (node (lf 136901614280857) (lf 9150395804158429397038) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043081) (lf 1022405085738827788) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114393) (lf 7010609502809062080526) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 303109) (lf 3211553) (lf 990910675344359446) (lf 303109)) (node (lf 88859811120685952419553286) (lf 1117010364392734806) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926090784102505085681668) (lf 13690830902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 1022420480512458788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 7010609514903689986084) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 1117005965339246620) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 136353267253326) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 1022435875420307518) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 3473789) (lf 990906279982137406) (lf 810731505810817156)) (node (lf 12550824083) (lf 963857188119035934) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9371909873022863589454) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 990893082486964236) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214846479) (lf 136348368306230) (lf 2214846479) (lf 2214846479)) (node (lf 12685107371) (lf 11677630510) (lf 12685107371) (lf 12685107371)) (node (lf 138553297944780) (lf 1022399588314824718) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056379) (lf 6493974571253223391252) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204807) (lf 3375405) (lf 7674638256163890004000) (lf 204807)) (node (lf 7046766629) (lf 1134993975837704220) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 6443139126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757367775272) (lf 1022431475763118118) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 7969840207837843128358) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 126450683084828) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 138552827412566) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 1044959922079203408) (lf 16040911055) (lf 16040911055))) (node (node (lf 963857191877664902) (lf 229383) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103915996995733) (lf 918828887084285996) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308434414017740820) (lf 126450683084884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 990873291411587086) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 13691314252) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 8486484154289517969454) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523571287) (lf 1022408384810631188) (lf 8523571287) (lf 8523571287)) (node (lf 14093884496544902529086) (lf 6936768486617095995412) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253521) (lf 3424567) (lf 8560136014899087638560) (lf 1253521)) (node (lf 3154485291) (lf 1116991671687872540) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 112162668904506) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 846777891659677752) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 3359079) (lf 990896383437815856) (lf 9731956877)) (node (lf 105015105904783) (lf 10603642910) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 139653278580836) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638077617) (lf 6789068428839538032652) (lf 15638077617) (lf 15638077617))) (node (node (lf 14563877015) (lf 837764097616855084) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930791) (lf 8043699245025388494892) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068102) (lf 1135026961187078234) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 7674566188674247294990) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 15436128358) (lf 12013838499) (lf 12013838499)) (node (lf 34638576082975) (lf 12080382004) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859683) (lf 1022413882503069718) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 990896381558767636) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c439c52a586821ce247dc7b705060fe41d7487991f6245c43c52a38086011c190828905a145b68b68718a543083471f529f84a6399293ed27d00d94a76036927d016942a602380492152436430990d2a5371b5432246258c121d4c3358624a533245c47d5297960e102461a52958f761efc17a8416a52714a4948c1e7118624544214807924a201c0364847918e079444e8846a49b14a4926806ca4a701b4929820ea51f1d14354860106ea0dcc10483cb0c2e1f14946c8f9125a24f2945c17d01154a261788248a50f15dc0ee526183ce49842cd528591aa20be499882ea4b3061c92c491b9276246c38c528396ae0f545d8528180da201c492886d0635497e92f8832a4ff0e1416d8ba08b3b167409b88d7104b24d4412459d8912167293ed25d1009236646c892524f721040f4527990e223bc40f5277822e0532938c7bb24e249d693a85c90b96173469f5275a4ea352c2ee8d76a4eb177c2f18d36a4e31ef43dd92711b0249ce6a085e91ad949c63de87bb1a6a49be6b885d11a8934d62e985d71a6949b667b8ce324d7177c66b526982fe05628e2c88510d9203e8e2880ea4cf11dc28e487f925a21fa48ec92d123a1c6243ac93b10e9499649288d8a4c720f440bc933102d498646c925f924a210292ec935101d496e0c49259821a022a92bc10f011549563de85c2a4a7212c402480980da202446d525182ea17ec927c06d0a56493640389251181492e029830e909b24944265249820a022a0d1c18b011506860d1802d0341491e67e86b116e5491614083d50765490e19092418db60c2a91fc547085a11ca91ec7bd0dc612ec3f387290b750cfe19f833d23f1234e49688d2a4770444045518b8f6e462a44ac89f1129240648b8900a3c31edc1fe91e0a4731edc19983fb075d48de2388642928b251444587df8f661f7c38883aea46b45fc49b5233a3e21a92918c10301c148be35980ad099948b67ff81ab211148ae2968516a453127c045522790864896404806c910b24944425223894a022a444c8ef1111488631f867292232444343521f8d7612ec907521d8db60c1a49cc54d00711fe63fc89389003200449b87c4a4370a4c35252198962485e06e8518a42b1efc149840f0dca0f2439587e691bf251c46f52138106021c0f648f18db246ca3fec7fd11e1474603691d10735169e09281608b47168c04385a68b0f1efc20887e68b03161c3948580a4231b443d9876d080e1f7a907c6d90d49483625e84b90071482e3d987c310ce1da63d987690d961f7a904c2770ce518de3018636a40f182c36f84710efe1922902c4b123dd1f3635787470f99480e13682670c4d47ae34d808904da099c8f552018c16183c124490f9002243c34351ff8d0e24dc4a3890ea3fb1aec84d82cf06420922473c7fd11cd238649d88e0a3f702840cc84bf007147e625b84b3007147de01a819ea3eb1ce48f9c0a1085e04b401c51f18c1a183c01c48b9922e22e28f7c6c7236547b63d987dea3d71a3c25884b9089618a28f4c6090eae1af431351e781ba0a4c206830aa3cb0a4c1854867a3b625123ffc7ff10cd478e14182e4a3c30ccc1d751df85060ccc1db51dd91be476e4a3893690cb245c43251d990ca245c4a651d7848e1b8412551d580ae091c3709192a3a70e6403691d1910e202648a8808a39f109423a4379808e099c0fd822c86df0dbc3918378a39b04340fa51cb80ae09a41788246a3931e5c1d440bb80860afc05d51c7904a471649a883e824703cc0f141218246048439c51c3866e0f22852c0450eaa051a839d07320b20994832507384c2098c83950a1a1424294247909ca143124424690a0a38301140c1808a8c83182c32086a4a37f07ec11582290eb60dca8dec1fb045546ee02c842b096211ca8dcd083090a422a84dc26904ce0b3a84ace2b090238b2846d08d213611fc84a508d890a122c84651b78926125427751b584c6097c82c82bb208546ce3df828d0d49469e0c584a52361412e14491a6a083410482b82532095410612c825f208146c602b826b011546be1308394827f047c0c1813ea35b1ef48cb80bd23570a2436391a9896a1a928d3c6e10611469602c84990115468e1629196a3430ea41d0875506ed467e08f8367027d46768cb80bd0d8e0b3a8cdc3bb0339466608381eaa32f010c05d484b926a212a8c9c267232546560c381f2a327015c0fd824aa3230bc48c7c05704d209328c6c01500120004036845b100622ae49988aaa3170ed438b85b08ff708341ec87faa313128c04547cba3121f2c49b8801111624641d786830e31462633b86790e320ebc8b6c91d125a223a45bc11d028921863de916c8ff710f43a580ad0c02186447c87fb10c222dc8b38685099d461e03f85a4a30b1b9c28e51838ef2167c2bf51818322065401c517f928e222a8bec7b306661db41db91690fbd133629084a9099945ee2358038a2cf1acc8b351638c021d343569162a2f30cdc1bb51778c1218928bac833124a206a8b9c20906220a9a8b8c447007145be3de854722db12ec2dd516b8e921ac41ed87c4a2d32524446c93b1119459e05682aaa2cb0cc41d75163841a18621d2c5930f1d0e8e1d280850745458639e86af0f89457e19983b4a2bb0cf4125515b884a124c3a9844e83e3251c4a241b1815a06c20f7c1ef00fe07c28acc42b08f5) (ReplayFast.packedGroup 6 0x189a998c42508e54cbe3e2932da46a0ec2995c6ab0b1a1d2c29e843d0ab6132c994c8b9119d4c9e36e877b092e129432140d1852a0344185532584da091a991c3dd0f894c863a392cca63f10fc44e806ca63b23fc49344498d7e11248bb531b85260c3a978c6bd25e14c6604c80dea62f1fe4494531584e20ea2989c125262305f40ac530f831616b2986c73f0c9a1e32985c27507414c26402885b04714c1e185830d0522092a982c29307914c0e19883b08f2319343c853018132039a97fc64d23bf1aac8ef52fd844e0dc297dd1dd0f894be635887c4a5ef10f42c6853d0e96156a97ac7f510314bce0a7882f0fed4bc63ab9176a463026491852ed81320382975c12503394b5e2588512836307840d852cd8d5e1f0a94ec28307ae1f14947d23507654a2608280e4a4ef043c0f65267824a056292cc7410b261e2a922c80510e20c728fec5470b75477e21e8614a37f16443c545158d2e14528dac42508ed46b62c7878aa33f0144976519d8f7e4b5a8cdc03b2539462e3d8928e8f971ec43e5517d80a64baa8b2c6092599457e0129266928f12ac8c5493b80ae47f249ac047237d24ce02191ac925b010c8ce492b84ca46d2492c3fd22f9248e3db91649243013493b491f80ae4a2248cc27524b1245e3db9244922b0fe48ef49118306467a484c09323350ece3db83b28c2b180430a4135807a04d2319c6030c65084601f8210842700fc109420f807e083a220c041088110fe020843e8887010422140b3807602ca057c03b015d02c601d80b0816b00ec05a414f809a053a0a6c04d029905460268150829701340a54139807a04e2064c04b0191033602580cc8197012c06540cf8096033a11dc04f047508f6027823c8473013c11c413b807a04ea10ac03f042908fe027823e826f00f409b49078f6e457a22ec05108b9117e028845e88b7014422d446380a2118a230c05108c1232e49d88ca91ef24ec47b480b928e202a47fc94711fd216648a8858909f24544274813922a204a479c915121121be48a886e903b245440e48c3922a230a458c91511610076492801c915f249448348a5924a229242bc92510ad20ce4928832904f2494413489f924a22ba440c89f1101234647988d0917723cc45d483b91e620ea486c917122123e6496892a90ef24b443b48cd925a2332454c92d11f1227644e88a89217227448648c7913a231a45ac89d116923be477890a90e323bc438485b91de216a428c8ef10a11fd649a87f4914724d44514897926a225a3f9c9330fe523ae49988ea90a724cc429471992461c62489c9210e31203648f87189017246438c468792261a1a036c80d00d92016405806c9007201403647f7900601b200ec7f700391fd63fa801c875f1edc1d743b78f6e0eda1d8c7b707610ed63db83b48f871ec43e147c98f621f228b0c7b122c116c63da85b08c2f180430b46198c0218623fdc6b30ff54b7602c92dca5bf016496f52db80a64b6a961c60d258549a602a9268a463014c918529b8c164a6a960c52d258148fe02c923ea4870a2492151d584ce47528ebc05723ad02ee08480baa407182490151eb80f647aa8e7c059239d479e37391e68b4f01542d351c38f7e470a8dec267237904fe022813ea5df024c8d1424780ae091a124c0570491092e02b824a849f015c127447780b211da23dc05908f511d602c847488e70164239447980b211e28acc05922b11f9e3dd87e6849b015c126422b808e08aa8aec05722b916ee3de85ba8183010c06040bd808602f2103c60f040d10c63068430828b01140a24141808a0502071c05301c5039e02980e68c93182c32448b7808a22da0adc05502b5057602a815c82c301540b0415f80aa057a072c05301c9037e02980de81c3014c07040bf808602fa061c0430185050e022814282b301540ac4147808a051a313c6090c4d18ae304862a8c8f182c32346458c161912321c60b0c8508a602382288463011c118422d808e08b2117c047045d1136024844c88970124225445180921142227c049089d114e024845287931efc1e4516b8f6245aa314c6090c5118b6304862c8fb71ee43ed52e180a64b8264cc7b119314b463d892d0a577011c95d46258d6a1892951c6bb2545480602b9200a2b701248ad47f38fe60072976c0fd09024932975c0df01364ba604e86a4a5cf11dc306842d0e714b9634e8299052e1ce4971c5490a9600e22cec17100821672970c1050a0e4b6a96fc50525bb10ac23a52db813a038296cc05300ae0c2264cc7b50f6e32628ecd1d905d14b5e25a92d5878a1a92969c6ad041a0a9a968c7b50f66361a91bc7790db2182c3339236a5934b24967c0590b014b36307869d045a0b42965d0930c264122933c031097a499a964c7790b02160c2168474a58f3d447ff81a921114b160c481f4a587125c24e8430a5831b6495fc4b10a314af62d08580a57701cc014822ca5730094013819ea56f2c7c67a81e1155120063d888008c6b180c36687710c694ad635487450506100495a4635846e18d295ac6d123b71ec48ed52b38e8a1aa43e2c7b10f894ab630592aca5630a3416852af815a3c7a431c91710c51f1e3d887c6a2cb0a0c8b252ad8cce1ddc94d42af855e1a92955c23306220b928edc7c5128b476c4a2488ba25a184c89148019002222a954c4f713b916762ac859ca54f)) (q (ReplayFast.packedGroup 6 0x187630e844ea80f024407f80e08fbf1edca02890d112225343ef54058e1a1c54a01d1ed27d745a41d753e7812a042c05e517ba5c64fb42bf815722f54f8e137822ca79f09c411553c9821a4652914c04924514b5624685fb01f6493294ac62108a50f0636c852d096214641e087bf0f7630ee20b80dd083118ce2a3858287831b6429684b10a321ae496a86a505fe144c94a87030f5209e424c93e30ce60f0461d8633279e0e8a61dc7e3082d18ce36c852d0d7212c42898519252a1c0c3d4827925aa1a9404d93f900b24f249f6858303fa081439083a30db214b435c84b10a26146494a87030f5209e424c92d50d4a4f8c33983c105fe09f43258633082e0fdc3f5838d0752060c1bb83cb1a02340c39e87c7127a24dc47c917f0f1a1c443b383af18750f0602c84b127920f041d193eb0eb61f8c97292e6a7c71b6429684b10a321ae496a86a505fe026c28992950e061264236866327ce03fc0ec80dea26744cc2fc907aa79719d48f652958db214b425885190a264b5435c86fd04ea040c9e99403252a1a9414593e323961f8c32293caa52b1b642969294a8071b6429684b10a324b5413a93d323de0bd43f68416a7a303bc076905ea5af03ec0788f748a4f00f4020803f1fa5148e29180650a4d4b56258852d0db2182c30492d50f5209e433984990a254b56393872d0c16183c38f852d0d7212c49e486d90e064b5c960805302060bd406d81db0a264fb49e892d4a7ab1b6428c52d789624b5c9ea8518a803123476f48c591de23129ffc18306ed4ff6304860d09e6124c22753d58e4e1cb430584b102060bd49ea80df236a024427946338a5a12c436c86330a254afe7698e610c623b9a94ad295257d4fee4288804a7ef20144778660a7eb021c04483a8a7d302049f453d18d7214b436c87ed0fc60e8c9e793cb0e054f3e8da805904f21264339875b27ed18ce02c862f09621ae429686d927a24f3c381864b04f2126433986090a324fd43dd87eb0fc61a941d1875b0c6646d49fbd2e706b218b2319d3f901360bfc1d1875b00b2115425893c90b064fb439b93f703fa1d8c1c683a903060ddc1e593fb0c661e343a08cd08c6724bc48086330d9a2f329fdc7630e7a1e34497892912021fe431986750f894fe60be83a8a7ef026c1d187bb09624f241fb87210a761cdc2a392e325ca07f49fb80d523820ddc1e58c4f191e341c66783330e8e1dc43e553f7963a33cc2e78ce8a7eb14b436c86b9279e1c0c31793d1093209e49f58672a7e7418c88285fb22054fc698b87c6a7db4b8c2c153eb89621464304805927920e8c1d4875b00fe05f49f593ed27df1cac39b8582a7db4fb439286a505fe07648be53ed8b061cbc35282ff25ca105a9f5c3a30eb646d423b84f30c5a00c41139196a79f4f4413a93cf27d301fc1d453cf8dfa4f4431786b90a5a1b649e793cb84ea12c43dd87e30a320bd49e993d5236a13cc15880910d4a037c9e593d7810e0ea28dac49323694f5613a805909624f242358467011605f42c187210e6e1ccc9ea93d727cf113c27953cf84ea14b435c84b10db2146417a93d3279e47bc20b53cf8c5e4f3a9f2c8f912954f3e393871f279d4f8e35282ed082e46cc19553e183f2083a9efc2bb04554f766fc834d1c994f6e1e98a74a7b34f641e683cf14c94f665b283d915214f5e352851905624f4a9eac0590c12189c352873903fa146404d92e2a7a31fb43d487a10f2e4f429e9c2f502060caa9e8c52d0db21ae4381862f279f12c496a82f50a314f361ee8a64a793012402184f2a5ab12c420b841d0f7e4f2496a93cb8c1a1ccc23b851903b6160a9e4c27500b201f4041808709260cac1d084f323660f9419b80b7057647c408f8376a78f0f7c9e2c6b10f914f0e0c28146a783163409993bf8a7a15729dec1352777209441853b98126067a9dbc13306a14ed639e87c6a7670f7c9d8c74725f14ebe3559392a75b204c414442d885a15422ccd2250b314eae09685510062067a2ccc8db0b314ea697283c8a74f1abc3e453a5844e0dd29d1c6df0efe11c4321474d841a1d3430b53a1865e24729cfc3d112454e763a387c6a7370a24169539985120c2a9cbc2890d494e56372840f0fcd4e4e21e8618a723089c1bb538f866e4b948e1538d877a1ce29c5d20d0d494e26436888507354bf63ad92fca70f182c9c2c77f0e714e0e25893398dbe4ce29c0c75b22ed4dfe0488038a6fb1ac43e153238e924c8a9bdc17902b14de61138626a6ef08dc17253758efe19129b9c6030ee224729b8c3dd0e921f1a91cc28107aa48e244cc899104e04d29b7c80b126d489e91381e2a6db201c40d536b81124da604285aca6cf1cf496653658d460b4a9b1c33307614d860bf815ea6bf041c279535d84d609329adc081010a07b2919c19b03320f1491951f58fca1f8c8fa91b2a6b306242d6808303e54d5e0c383a8a38b471418e5355866e0dca9a9c77d0fcd4d460978372858f0b1c352534f82f605629a6c2270d8218b29a5c3e70fb54d2637386a4a68f14f42ad5345851a0f229a1c3370e710d1646688f9123a15741a2878ea6831aa43a287c2a67f0a348e1533d812a465a99dc21b059d4ce62388512a66710a4225520384fa0eda460c89f1181191e32186470d121b849019333048d4cde325858b0f15219e43387c4a66b23444a0533383f6) (q (ReplayFast.packedGroup 6 0x53f6477880492b30b74a1f495592aa256404554fb89ba126c22654f987d21fbc3f583cb189e182c6808d09191e0ff43b494f7929222349b154d7808a535aa7ace4d1bf20d2c74d54f380ee01e40fa54f1929222341d854ef9c6217dc77154ed9b7206a46fa54eb9c76184c74554d9a9b2061c03b81f4a9d3042c29c54e78bd22cb2a72c195032247c2a71c5ef1a6d538639386930d361ccc02a805300b2162428e8a350bd2286aa6fc271045949ce3ee927524e5537670e8e150696376aa6dc321082d5366a6a9436a33f13fc8cf54d7823e024c8f854d5810204340839164a9a702040fa54d187ee1f9aa67c7570fb54de63ad9378a443126491048099012165aa66c8b111b5532e1018340a9930de4a5c94c78d8245daa0cc17f283148861369220a98b109422754c389761462a60c57b0afa1ce2a5fc84103cd52f6135824aa97704740bc815ca97307ec11454b78212465a865c2e3219552d619e8297079152ce32493250c8552c60cb8158a95f1afc223862ca95b1e5c3d08738a6bf043c9af54ab8d7214dc08384f4888b1ae429a844509e51be608093188de31be437886a492731a8c14b89390b7552a608692c4a88f09e40c39446a94f12c42969338a94b09c411854a3806608b2a50c6e30b0d527e3b28591293b1f0ca4dd3170f15526623893a3291e1624324926904da00cc123549782fa057a47fc8ff126d525603f8158a927151c2bf5491843651c2a47c4710efe15fa93dc80724f552362198614a91722544a891eca9132044057548791ee1e2aa42c33b02420ddaa41c875125152068f6867f075d51fe43b88f9123a0d442aa878ea8fb1dfc321547b8f12156a9f2d3e523d922ee26788bb11f951e613982308ccb19943d7547784f20ea2a3ac4b5097e1132a39c72b06e151c619b917906e2060c0a0546f844e1b0416748f791ee24a2a36c1f123d951ae39487aea8d31d241e887c4a6f31b049bc538f8f7e4e3aa33c7470f851e8e33384788f33049c09487a30f321ce20a9c033005a054c9f6546582ba518e09481270e71518604880ff232e02f4a0380df28bf12c437394348033006400884ff0196116c410c8b51041517614882450dc20c1aa2dc101039607aaa2cd44b0fed515e2ac9455822e04e227cc6890d2e13ca278c4f90d1e13c2276c4ed09b61a92423c0fb108e1492a29c339074120ae09a8395111220aaa28c1810281513e42888a6805309e4014544d8c6208ea42ec6310476118445a885ca89720bc429814b047206d416c80dea44700ec07b87f68c37186c26f844c805300a4011818b244551260d48136a88f1ea41d5544586ce050aa21c75b0c59146e45a88388a2b145428d54418dba1f9aa1fc80510e20c62845d08b109150f604285aaa877052ca1cc017047150de0c381f4a86709648cd4b8f831250cc5c4c08303e92e165c485930b222e125c4cb890b1a2e3aa1ac6c7272d50ce0c485aa97bb2f742e485d117a92f765ee85cb17a550c64178920a85f0494934542d810a07d2a15c107258950a62428806a84f1a3c35182cea84b1b143ac87da89cf135427386a4a37305c408b856b029d2036480880ca117214c11d4af3904e206a17ec47d05fa422c8dc848f09162bcc842542382561ce2a10c117026d507e0ff822c8c3f187c116541d84ce091a034c06900ca01ac107885110562054a0dc135002202ba9d6c06900ca004c00b93aca83315dc0ae54178f5a16b2841c11f02810bf6841908705fa11f43d385aca75b02bc9d68136a82b18842275083a1121224840847d0906420c212848d210a23b626e844a8c47207447642fd85fa421c2449081091a421423e84912116120c8418425282e188ca0a541785fa421c24490810906420c212848d210a11f48e7852d08955056331844ca827024c05e541188ea50263bf85828c3b027c0cf42fd80d611f40bf818b030a402c8348fc505fa1874a0490850902121c24790832102422c8da846d0c7e18bc8288383089e18443109047069607e4109823d281b214c4245409a8120bf4a06540f870607e411e540d8f4e168aa05c425236a1994227540988fa422c8dc848b15e742042128af28c3b0bf423e861d2102122c23f908b210611e433385a2a77701fc29c461d85fa1874842807f08fa14e417e861d0c464212713c13527760532579c44b0c471374844461d88fa120424390832662420217ec07f08fa0bf4a058539210a120424390832102109422542fd85fa187429690848c3b0bf4258940d210201c403c847d1c4a389c240848f2106422c2b88575084a187435c87390db24b04352809b040a04ac01c42fda81a42042b1817f201606147e28117031641a4034806b08fa0bf48428481091e420c8458425239e113c31f86110c424144823838303f20d2c0a7821310a220da17ed40d210206147e2818b02fe01fc042847d09a2137c2708f190df646e42b88575084a473c22794090daa1914100862305fa091c175905c8c47080404287230c4e091c0388079010a0a2414a8229067600e217ec20120d2402c7128e270e72091c311875b05120bf48238f7b03ba0d2c15081c315e550362458487281e422aa05d40d2816503e37d9084a81711f424084872816420aa06c47d211646e4245940b88d6112c84040cd811e0332a04c47d1c4a389c29c86b90d4a1bac36a84752371) (ReplayFast.packedGroup 6 0x1c7c3ed8655173e34bc34e87350c12183ca6a82d52a0209bca97c37304595406304860d089e021c84154d58a4e1b1438f87db173e4286304860d1ab134be34e86090c1a35641694c3182f204740a04bef821a2fb60c081f497d3549c1164bd188261f9a5cfd5010caa1b1438f85270e6a1824305860f0dfa0c9c3808329064209245e881f502f606041b9822d173e3a047498e8b1bca3a6c71d855929d60d346074b9f8e6a1c7c1b9860918222e7c7248ee71d963984707861307062fb25cfcbe9173e2fbc72d83831c112fa63c494d50b263994709838317d130466088de9068e3772608c349069638fa5cfc60b18222fbc6188b9f0ab208dc6ef4bd18c1e182c124869b0c1238747178e291c6a38b48508e1702ee01041328789009e30b49ef822d1b3e13cc1a180f7099248946978bd1110e08dc1cb4c2d9c42387439a86090e3e38541b883471859540632a86c50e3e149c3ed86930d3a1824305829d05a60b3ca8095272a8238747178e291c3205dc020848904c254bc3818e2d0ce603f424c924500a238aaa97c6090df6139471a87892a5e32b421e8cfaaa83060408381f4aa4f02141108146aa031b1434e8527059e195438f87350c12183c1b9822d010202140fa8e1d1c42376ca80834917f1544675485fb1d59195632a93d78c16182413c93d70ce550ce27280bc8cab1954362871f0a4e1f6c349873515d21c0c13a82bb27f94ffe304860b2a4e29fa9fec3a327fe0ea29fdc25f04b238da93ed3fb0429494e020803f1c813096247848b1d91308e0fc9252984318243058c25184219346114aed8c12182ca888aa695d313944fac10b282525ae0c190828cab1b14293869d2aba1a6c305860f053a0b5416982711aae0d9c38083210686092432a84f307522ac40b1818b2ab225ac6fc8ecf1dce553c4fa496baabe2b7c07d848f0bf63b2c7308db7009e0964264919a8cab183c36285270d3a0b54138860b2aba0b4c19082491aae0d0c38083670d361824306829d15ce13149fe844f08fa127457495590caa558456f954102da25a44b585fb0b2636d472f896d286525ae30592bf1cc236dc4b5943295d3388471a8d9f1bb638b470b8e2f007606bc07b80b5009e09640b8927c95cf182430684508cab5564ab08adf2a8200f40b6813b1052209432a896981e603ec6da46558c12182c5768ae912d22b9c32a922495db558c576896d0ca24892ab1c64d0cb225ac4014adf95be2b82ab0d54f1541557eaad8df11d9236d472f816d091603cc02782592837201c401881115672094a0d4ab18c12182c7108e351b3e376c7168e29035e13245598ab10c9a2abaaaec18703ea043408382d29ab313a42284d559aaa3562aadc03d008237b2aacd5491b5606a46f4554983565522aabc02500de02f2698c7270e6615fc349869b0a26376c7168e2b1c5e5404698555586ce355aaa9c1832aa309d41d4554f9dbe17ec7734dc3809e012c6e1554d8122038aaa5d09b049555260d68d9aaa8f551c73e82551cc9551e13182591c9d5516aa18e2f0bea38b2aa1c5f90bee3b62aa0cdf30bf637c2a9fc18b092e16b2a9ec835029937666f7856b1bb154ee040807f075554e60438089075534c627e85671a6154de0bd953583a207aa68ec181028d346e68f8d1d0c9a346aa99c14d250a165aa98c11f028954be304860b199e332c3268ccca9f303ac9124c2d8c2630b2a7aca97153610f455154d9902e03224f8c38f1505149e1f586c529f2149c4f894d92a5e53543ea8e30a9e7120440154d58f061824305860f29e653540fa8087010a0604116867329ea2ffaa97c52729f21824305952baa5633c2a6cc5270c165364678552d893653faa6cc9f10d8a0faca6c94f90f06544c71a85270c1254ae3268ceeaa27182430582790ce6021c1d54d578c12183ca6f4adf8c12182c56f864d15b927d62ac8ac493e327c429394f90c12182c6778cf10c9a54724f8c52729f21e0c304860b0d8a27c433984a3093e1f54304869b09de33bc6538cc9087a3b324f8c27704f209446ab94f90a4e0fac14e86fb13e227d45ff95132a530e3c62455139d263a3c7338175091a547a6abd4f90f06182c30484a52a51149ea7c87830c12182ca898d570942149ca94d3690ce5549e53e864d14f5548e3098e28aa431c9c3998588aa37059c0a64c0b83160eaa293c7d507d6182430795131aae1284a7c87830b5a0214116818b02fe058c9e18c0b0d8a3ba474b860d0c12113c293869b0c160a74132951b09ee0afc718852d08ea548424595232a4b547c73c552380a20134705552184ca3b1c7388051090a547e07c9244aa37459434e870128260b426abd4f91aae546ca8e87890f060fac3ea83a31d2d54763ea8ee8aa371beca894d578faa3b8a6aac6090c16355c3268d5498171b141f5951322ca53e43c186090c16183ca6c92c503ea021c042817b030208b433987d52a323b8c2c885931aae302c6aa864d29e9546639387330b05544ea7c878307d6182430586c52a265364a7994d5258a07d404380850ce61f5477495179dc61e2474b5515894a19caa89c7d52a17542c7185511954a1934551550f81aa1462a86c60b0c1e092aa85c5f91db5542671895079db617ec77155058d0a16c2a81c6090c1e09cc11655019c52156471754ff8c121834227516580ee0204085811122c9)))) (q (q (ReplayFast.packedGroup 6 0x567e27e959eabaf139c05e55d5892e022a239c4950a1611caae9c8b500d9574627080bcab9f489442181e4a867042ca1955cd8f3e1e54a3155cb9036032a16bc1890b590b36166869105ad572625285acab8f023c0d4806524ba209405884392891571628d845eab870624aa455c18c4219caadfc1cb28c156f635a9176ab7700b48cb55b98c7e092a92fd25f2a3556de0c583a8a4bf497c0f355b5893e113aad9c49908ed56c611494c7045956be08395ad89d202f2ad5c18b0f5a12942d455a9820e02f28e3c135238e078aad3c107232d569621284930895568e2708538ab431df4a90559f8902116aacec2790115566e13583a0ab3307240af5597811e565607580caab27518c0ad5591907e07a2ac7c12502b9563604880ff0179562e2b6845aab13501c206954cab0f09cc8d25585812624b2ac1c11f253d50a6028942880430084013808aab0307fc1a0401f803e009404550a5a14a05021b4c12102810d661b483590e7155fe24084fd0a492ace92e8ab2aafb01fcabdc0830b5955e60a190a5a14a048298fc05108424c7aabbc359045955d613c8672aae7050c1ad836b0e7155c60dd951aaadf15d48da87770b4555b61b2813e812b025404b86a4aad7188422655698a0206fc0655415893e5052ab3c2e3019152e613394b8aacb13fc06555638102022405f8031089555860ec93188167023c26480b2aabf03fc8cb55498086041c045552f8a0e1434352443f88fe108422d843f114622b2a90c6e30fcd544639e87c4a84b0faca1245118a1e144435242f985de0be435254dd8ad60532a27c10b09aa025c05f5431854202ca444c80511120e529ffc0830102113c9fdc03704594da63ea87f0a53f06140a051878106461a94bc25303f2084a003c8b1244a001c22d527d81360bbc071518982224622476c49b11d948261b5813e82631fbc09851d1859e0b5408480bc9b23184c6ae4c2d8bee3b9a615c1850f5d309604c91f098434f7475b4c1b95c229d25cfcb9f1926314c1fd8b20973f4a5c1fe840315fd2bb664483fd18912b866088e3b1d020d346f2492b81da374244dcddb02e238ba44cc165022e052a409cc251d9e121c76f4655a7f64a7c7264527869a4f821f1c17502da37ca10ac0ff0122037a098c5270d3a1b14098821505aa09bc16942158d8a149c09880810e3e1f6c10a8693282613941f1826f0e050f8e34e8327059d04c6362871f0a4e1f6c44d813103be19541f1806f00e22264a0984e50b5a1fac409489980e2009c362871f0a4e1a7439a86090c1e0b54aae822c90275514a708a4487c71824362871f0a4e195434e87350c1e1e1c1f1807f0212204a1f1c6c50a4e19543c3860d0c121c7c3ed889b089e085409881df0d3a2ac414e87c10116058c1f182bb0126504ca6b91f109ca0454092818d0b46158c4958c1b173e309474d88991bf124aea0984e50576494c39a871f06e2535c4958e8118222b82495d41309ca535c0d5892b1bf2123c6f84ae19d6e37a47518e051d5209942458c21009a03ec3fb81e128610f8e0b186c50a4e19543c3860d0c121c7c44d844f042a04c434e8ab10e6a182c307829d05aa08b41a18373023e05e40c291f1011a02641f18adf133e3adc7518dab1d5a3724702849104ca01040798789009606dc3fb9225102e221c064839705b20e0c1248e54933f06b46de8db11b6e36642488265133d2b7e74081ad1b4d0f8e56f83e31d6e3ab43c487012a222b82558c04700860b5244dc21502621954362871f0a4e1f6c34e87350c12183c3e0807500fa020c043808908fa1e1c5588c1b10270b54116908306e50f8e3e083e31136204c5768dbd01e602ba56fce9b1d262b7c38085fb1d1d306e39a871f053a0aec04994d706e247c408a8b9f1256226474d8e3b069a4ffa44cc16d182222641f14b9f8e6a1c7c1b88eb71d0230449ff4ab18f0e0a745588eb71d0209940b98b9f0576024ca0994d71c7e47c427484e52ab630440928ea31d52381430980fb009a49f25cfd0832ab12ac63c381ab1256420caa4499f80821e2402580ed23a124ae39a86090e3e0a7415d941329ae0dc46ee84e909ca556c6fc8de51be237b412e83470c2605cc07d899f24f91e1e34e87350c12183c38f82d3059e535ca974423805a05021bed2250f12221c1cd42158caa1b1438f85270d3a1cd4304860b0dfa0b4c167950304e60dcc339807529ad04c6304860b15624da490486550d8a1c7c2938b9f0fb64da434e8735156253541b993e305aa04249628e1d1bb605bca6e8e150c1a18246978e291b22182c14e8e35125630b4a90848b0f0e184c26285bd27fe08546158c0f1836513c2d185ad109204c42ab84230ac605fc41785b11bf6053c471837d26e54f8e304860f27c54da630486c50e3e149c5cf8ab129aa1cd432a83730d3a183c1679369045953560c285ac9563183430486c50e3e149c5cf8d2f0caa1a7439a860f0106021c04494d515620b4c16780bd045a00b4aaec14106e52ac625084a50112021c04186090c1e2e24a9093df21062ac2a90c69d28260b52a6acb9f0942125c252847d0112183430486c50e3e149c69786550d361cd430784c509e653541b9822d171238a471594dd1c2a108471a944f853a24ac3098215289e11025c4c087171153565cf85a3092e30c4a904d2f893a113a5cfc6c50a4e) (q (ReplayFast.packedGroup 6 0x51fab70c53f095e16c280acf8503864052b34c28b2cd150d614484270d8e0a24304934d044e50d2213c6090d824d3421396daadbf011c02182ccadb3510cb6c8626a74b1d6c9d256dd806200d40ce4f91837e3e42b6dd34d26f25b6624f844aadaf12c427a53918eb64e42b6ac68f0e0546a635c91a8ada70d4474a8872a7431d9c9d056d1ab4a18a2b67c1bf20d15b363bf929a855302b435982a8ad97021403f832aad93042405f56c79fee3d240d4907cad8b1acc486500d84ea0caa7becf7d03864032b61d01103863e02b60cf7903864022b5fc1af20f95af67c181c320255aee0dd81bf1ecd4cfe99f900703863dda99fc1bb037e3d928b8c3e5267d13ae3ad917089b3136427586a4ad73180c3b8823710f95ade29f96b2ad6b1de42c14f0b835606b478556b3895616c2b58c09501793bfe0d581ad1dfd5abe8e8809305a95ab640588f4884f109c35256ab8d121a5c27756a9884e1142b53cfa520fa06dc81951718d7e45dc8b88626ad4b087c01c51f7806247dab51c40d2cf518ae313862b0926109435f844aad431d942c7878ead3f192c1048626abc7123caf1569d830a050ab4dc05908de00e2b4cc0890b513a6608595f49d2b3a6474a880aad2f028404984f4a23344847f6855922315a56169958d06095a4e29f85b0ad230b4cac69398ad1f015402981dcad1b10bc2a8568b8d2e16eab44d2690b115a1e27884f5009247e2b42c7b50a7e246ab41c3a906e95a06042826b02820dd28b8c21f22e159fe4808636a20344147f08559220159f619091e6a42f1ae436c84b12582144caaf94c509e5251e373921691cb12c435c92c12abe13d2343c4ab0d0e243444a88e5128d557619b955d023e45e49e78372aabb0cdca38822b010a09c4aae52ab8daa1c0c955929aa8e71c6ca39533b85164ceab3dc2932385056e08e815aacf3525c0af817906e559de25a86b9246559d635487450c2d59ce25d9232ace3153425f85baacdf12d48f7566d808e01ec022807923420dbab35d3fd06e1593601c80592c9959a610d8206accf1aecb32c28d059d598e32686348cdb24dc33f866cacc30a2435d86a491e31aec25d88f0acbf00bc019819eacbb00bc14591d0acb702b41ec8f26a8d3024c060486790ce47b29cfd469246a4e7ab2cc331079e0ec2b2bc38f0ece1e329d4c7bf275148ce3df9232861b06f418655c782da571a98fc47f263d55ce0c1957292730a6449c47878d161e1a003c051000d595624a85a48f4712543d1482b82de20aa96ac17525a94b963df92e4a5cf0164973548b8eda522a9a3c747268d0066078801882a701e40a9537b823a4deaa02c67b280924d61338934ac9f0cccb27564d8dba5932b1cc4832c71588e0b79622a4af015492b543181ea50c2ab2c0f12ac955a60789568a9bb05aca6e40b381e202ca293c2530a4d51260b69448a8af05aca2b544d84b25132a05c49f28154f6e1e693daa79b0f6c9e6530d8ec64c32b1fc17f2c7d570613995c0ac5f09ccb17461b8946186a284c4990a1157f61f395fc8c3f09cc30f558981fe5622abbc2712aed55ae24f956aab7309b4adc53e184a64f82222c4b3088945963459164a88b060ca2240cd81d603329efc26f27bd4f4607893d0a5af03f496b492182ca248248fc269123d24563db89149223011448854d981de0c6ca6c8868aabf0244aaf56538302420aa62c4932989553607f954caca31274a7f54418ef651029a6c75b26994cc62499330a5bf125496f51d583f647528e7c493239d46f602391bca9170ff4a4591e0ac9f0a041fe83aeac9b1deca5956138676584ab25c1a91fc550d6a1a84d905a14e6e190939aac9322544a187c68cdb45fc1d744498cda1122b23d5a50c85591633a86792805590e25a91fc834709d40d1564184de08a2b1fc57902b921f648d887d070d0dae0c1814706d60da2aeec44b2bba113ab1ec10b0185570624f95c0ac77075497654cd8ace17d4b1c94cd0b2d58e62b384fd08b558de026816b100d4e061149381045558d604480830db60caa974c7530c4d49f608180e324fa4ba2b19c5010386033ab18c6d90e061a3c28c5295893e4a52b17c621045958b635d8702ac5705040a3802d004208848cb5629821257d2b13c1032631589634c86a30a394eb69d68068ac470d2c09d5621821e07d2b0fc0932826465c8f781a4ac3b109c225484590a22112b0dc7790b11586608792c4ac2f1384ad25615820a038a8c4c277231118e6050809f0d49142631c850908e9574608595d0ac270ce401c541d83f65072b08c42511d9583e0828538ac1b1b64258960b8d721a92b04c1990071132e35784ab0995495e0bd9256a6871efc9a1560786720cec906560585f2040c8be56038952132a387c5930f1e1c3c2ad56018c1a182c39987270afe57fe24a8474861b03b4a5f4305861a1a6418254cf8d7a533aafed1c30eb21a443ed515ba3e2456c2128739067a00e230cc93f25321862afdc10125d957e638d872b06e557de08395f58126465aaf9c283124957c636a8702abdf121c21084fd2b1550860b29420abdb4894af5c8db0b3557a622595a5084e144aaf3c6b50c4d579635a862890bb038406f84fb05b22172af1d4fd0cb9578604285a4a84704b4a1155df811e577aa69c08529a5577e07580b0abbb1afc31355db856a1a92aecc01b0421) (ReplayFast.packedGroup 6 0x312467b83fd0ece47b44a4888d15425a44a7bc3fd29ee47b2b48c3cb079e0f4c5ff8b71284a16f4b4897e0afd3249464497df2fcf312467b83fd06661d9cb748cf10bc632e493591d98daa1dfc23893a30c921bec11991d90a2924966448c492fbe33dcb978767162e179c67185ed0bde335c65c854722de12ecbf28aa119e21b2c49252ff8e824bfa492ccf706661ee43e994f1124a1b641e9827d16e204c435257e58efe11c4a4797e3a85e1622bf0c91517895f7e3f5972f8f065cbc3f857cd8f62246c48e8949127a4f2ab97ccf518921d043c197dd0b46335c2c797df19125f8467185dd2f5a510465c872719e21b8c55097cd2e5e24f496693b3194e48145b8572f91f25cbc1bd96a0afc35f7c64497dd19ae163c3c185a31892065c58b81490b4e40dc0f781c120215f7e62483332fba335c29e8cf50f621d04a208cf126e624f4bdf8aa0afbb1df4bd657db8eb20f9c9c757d98c72069290bc52d242d5d1629e9744afaf024cad4572391f223343a085612e461e2aba1c80b1192249cba154e78db214b4a7394c509dd5e36361978cafab08341ec8fd0a8071004368828328055f4e31c819ca9e3100ca7891ecafa3251c351830aaf9f4b042e34785837e3e7a342c53f02661d0419883cf0f0a16c4342868122da0ed2be6c5c322815f2e8b780b90b8d5f2634c82d2af8f1aec16853cba7961f0abe2c44708614cde9d19337291d5f0e132882aaf831aec169553f8c9a1d32947c5df167d476606280dd178a1004368828323b247b2489d28f0f8d239e2c1953f0b111e16198874111c623a447388cd10ee22542ae8351076a1e143418912af7f0f5c3e353b187aa4ec2491c3d112455ef667a8b1719de4d0449b88df0bca5adc65c80b9194d599e08080e0ab1323c414687bd24361b6c19096910982599c169958912660c24085919306f2198cb16569186425a42bddd3792db6089c37e8031017a0b32bdcc6ab2f415ede35184bf09822ac401c57b58eae189abd9c77d0e715c0e3de877d23fa1a6c2609702955b2ab421e8adc922f48d448b57b18092011488c56a5adb25a921aec35d0e715ebe24d8512af5b1b5c3f357ab8b064c446189118af53171c8b757a78a8e075c2c157a5808e01141bb57a38dca4d4abd0c38d087a1d0445488cd2726477c104878906de04bc2b0415b82f2056aa59c4710efe1b7ca59579f8daa591abcec6b70fb55e6e33193a2af3311c49d186fb0a29591e331964722ed5e5e424820e91771aac21e86b70f721b6c19093970512129ca1382d30412028c45d93929adb17b46b656ad8d565ab49c95795820e50dabc9c7d5222d5e4611b8636af1f0a34b06578d8b7a1f6abc5c6d90a5a1c0a38cc7b30e315e2606e92c0ae771b448f654e78a5a5cecbb454e3a9c617b4a7354e3a9c62cfa49ac3f1126951b6a368936af0f1fe43e357858f7a1b6c8d557838faa3f5abc0c88f2f011c66a028719123a2254bc0c94b29015ba63b496e9129150163419404965b2cb4bc085ef0bce3502bc0cd810bca352ab24c1dd0132038a491d64912452cb65a68b470bc62cb290dc6db2435598636d9660aeff12742d6577d8b0616042a48474aef709a419557058b06160439787330a96152402c970497d70cc45f55779833606648f857778c725c0abbac7bb0dca46aabb9c5bb0e521f9abb8d47f12795dbe1df86a491cb14b4472576d8cc61c0abb5c77d0b0d5c16b8286a4aed31ae429696d6a4331b5c2969218817314b405c57678a5a12c427957658936114a9dec11702ca4ef2bb1c4132a415bbe31c96eeaec34fa4a1b575fad3652cabaec4ed05a555ee96281892af55d6e1f49344aeb311d42c05757831207cabaac40f26095d4e36e8642a72f1b140989396aea31274229574f8efa2f42b6cc049008e18b2b52d6a52db15d363be857e97a31b945e85539aa724c3a74ac32f1d295b9629e96e4ae971e2483f5081887a4202ba4c1fb05a15d1e25a84f4a8f7477c21e947aa2e71ad438191730c4d5d162c79743a35a5d06b91855aae7f1b6c20e573d8e5e1cccb0640b989621b6435c85132582531405c84f2ae77557c28b40b9816e02e406f5739926e237cb5b573781ee506ab9ad1dd26811f2e19987470f955cce24895ecae63584c39c572f8e8e1ec43b7c53d0edd1f2e29e87caae5b1afc279572b8c261102a35c72128d55ca684483bb20f95c9e21e9602ae4b1b9c28c57238c9610cc8bb5721891e1492b8fc7770c855c76391872b0f5d1f2e3b987ca90b3216442156f5a2fe237c29f96f4ae37015c02c8648ae331a8c168571784725c5642c8834908b21141095713ae1e24f43e3571188aa18dab87c767065e51fab86c75b26855c2e065926303c95c2635f9176a77b4ef40a5476f8c061dbab83c12102894a9601a803725495c1614a829100715c0ea11819cae0312ec4a356ff8eb61122b7ec55921455bee36a962cadf3156c4688912926b24d41b756f78a8e1ce28d6c74123595bd62d8868507655a863a096a0add31d04b7456f38dce12ec35256f18126069283bc44f09e13fc683b81a91fe146b63b291acaddf508c0d256ed911e5bae2d8868112395a56a988fecad230a24b4a969123aa0b3a3b7c76f12395ba630187632d0959a619c9668adcf1b743bd8644adcb163c2ae56e38f6e238c474891d112a1a0c1db547f8e82))) (q (ReplayFast.packedGroup 6 0xff419987670e3214eca7b867f0ac953c69c297ab29e25fa666497e78b9a331abd5d3852f565ef61f58b6aaf574e145fc54f187961d9c1fe83330e3214ec14085658faa0f2ca4586cf270a16ec25d8cb287130f2c3b383fd06661c64bc088f910fe21dca019385071e595c1a8834f0f1e0e241c38259022e0594248856503f2165c46e88d510b620bc11d814d0d9653c29c2d3852e1b1f74c0a538587965eac1f593852e1a1d041fe876706660b9c2c987192f0214fc29e88f916de33543c582810c96522c9d186cb19cd5c369c284bb0e820f2c1fe876706661f5438c853b0b75277e5868ca313be2774bf58caaa70b5eac1f5874107960ff43b3833305ce1c6429d853f0a7a4e1465b970d16dd4e161f587590f720f2c3ea97bd16d227844f18cb50502522c2dd86cb0d36130425f938519795ef6367948b0502175c5b457ab8f721d041e583fd0ece0ccc17387192806501429f8bfd173a5eac09896610976175c5fb57ab875a0fb2ba2c4710b115c3614086cf29155be63a0833330115bb619983fd2c8a1f14b769810abe70a2418454e78efe1b8432242bd855a0af4352480d8c06203431a46698cd21dfc36a84690c854e86300843d2df14e16b09938499e31b44af949f38a8e1ef43bf980b2fd215fa45dc2e7189121f63a097448abf171c2dd4427851a0caa173c42710fa0eec45d87eb1176157c671853f0f6a109c3b3887d0e8233dc35b85e7162e10345e297f11296178c65c82e70b825e74a67875919de2ffc30093a085cf1b643b38cf710fa109c2068bc52fe2253448088650da21efc1fb84b10a5a27cc67786090d4a09f496080c505ce0ba418882370e06198c67849f38db221f4213840d178a1844b318cf10c16481490b48bb8abe338c213887d0e821e0c67a87f10822103c3f287e3162e2a84b2f85c30bc2335cb8688bb2fee329a45dc9f713e61ae445d94e719dd5c363c18bff07460e3c1ee910ea9cf18243df970d0c724b8a45dc6b9162e1844bde94e70bca32e22afc55f0fd6109c2af81970d6e109c55089f713e621f43a0841d0db659dc65397ab17fe22ec67796a5299d22ee45d87fb16e15eae35b87592f3a5a9620e86db0b6e48ca2afc42713ee27cc3b3887d0e821e0c67a87f108221f943f1819b033259dc55081ef194e171c35792cd2ce224f4466887711f25fd45ff936319de1144bd0855f2d421e3c29d8cd70b165eaa9b1c6b51d7b1d6cb52455f8c2210f4228855f212606ac89744279d7a1fac2134ebd99ea322443e83f70e822a841eb97bf126e45fc9b14427991221f420c8417302a109c1e58cf70ece21f41fb87412fce50146718bff07d62a8475e8b70884f60543dc8cf70ece21f41fb87412fce1b6c671970f302e2a8475e8b710512109cbf78bfe9d7b0ccc75e581790fa5c3c65383330ece0fdc3a08cef154222ec5b88ebd87a60a0438c948b0a7a3af466b58158f061fc2c09c3d715416046b2288668cf714fc33d56ed926e19fc8bf91e0a9cf12c4a7356e3adc65bb2bf5c7bd2fd6602abfac7412fe960163ad98052e061afc2e3580f912a250cbdf580d8dce4e5ac05c60b270951f6370947cb0130e3c09983cf06a1601e19987670e8214f448e888f122960163de860b270a18e419d819caddb5bb474157cd824e0582b68c77f2d22198cb68546d90020eba91cc3d5100248e233dd7cd0cee19eca3687c2b0071a5c184580190ee0d3abffc75b2e855b963a096e4affb1a0446f9692aff709d48e057f9866e0ddc08f9470a6df18049b79340afef5ce496657f5871e0cbc1ee93b6afe711ac21856d1a5365074b6857f1880e5ceaba1c58f0e825d0abf7c3cf28095fb637093852fd75a44bf4c33908de46029c2c54727095c3e25a85bd2f1a1c842dd5405871e0ff419987610f6e5e04a02970eafcb0f4cb2757e18502522abefc237111e21fc1c357db892a14e2b97c03303395ba60bf95c881a702040699306ada71adc3ab979ead8b151cbf256918efe151c2c4857f0c865a160aa95c8acf703bc9225505a3260c1aa37c28928dd3a0ea8283b6924b0a041ea93b1246a0eba43ec87d124a312474197df19ee1024935c197162d3a0e3c1972f124a312474183e717fe0e8c1c797929d071e0cb97892510fa2a846248e8317fe0e8c1c781332a623f92741caa12bfa45c42de8b71194e51a40cb80ad162e07bc7a08f19037606ac7878c311e0521f667197df19ee3a0c43e926a9d071e0c67197df19ee14fc492972f18921d9c4fb89f30e82101c5e28aa11d0659ec1e583e70faa2ffc1d1838f02665b4ab3dc6b70f724c1439187352f3a486c19f85c09d070cb4197930507ce2ffa43ecce32fbe33dc492972f189227dc4f9887d065e2ffcafe83e72fb659ec8e185c10efe2f1413e8cf10da21da411b894d1292219447082e92dc203149608cb890fb1e0cbef8cf70a7e1ed4492972f18921d9c4fb89f30e825ba4678877f2fb62ffc1d1838f1d0621f4b42823312524a6c3259656a3b312d42de91fc9d7f12a4b624ebd8da21b2c3678bc519e232e406e847109764612492d7e919c6322462497df19ee0ff419987b72e5e1ee43b387410f061adc49285a319ae14f42c785e91d7a3afc65c891d09761b6444792030d492496bef892519ee322462487672d221b2c3678cf123b232e2b48d7e919c65cbcbef86b71912) (q (ReplayFast.packedGroup 6 0x160c4738283122a1b4c67e85ad1122223c0b1818510ca23e492c864b0cb2195cb668233126a0b94174829d2cf50a1e2ec8b1e850b51bc840877d0fd61b5c9a985470ece0eb41428415179a075c11b89150d9a162444884552cfd0a16a3790810fd60b9c2c99483180e1d9c1d6974f050a32bc2e388f72e061d6c67e4285a8de42043be87eb2e9e4adc0f78b1f05ce164ca418c070dae4d4c1fb87bd075a1ae41428cfd0c121d6cbbb42858c06164ca418a0b140e1ef43a0876706661edc3269259125e24a494c888d12360ec41db85430a820f4c13e8679050e0a145bc91a90c2e1fcc1908e1904b65e5ab6cc6bd2db15be603d8047008a01e41d4836eadc742043f58aa8a1034204c0a56db887a580ab69c6630c51593e21e964eacb324fcb27c8b92c054206a3783892c9e59641738593290642041d68b21083207bc60483fb03c24224b6e85bd0faa5b6c83a83d316f54206b27838928de0b9c2c99659075a2c8420c81ef19fe0fec0f09089210e5b742de8d2f210232c2b2cd64f0ece0e24a3782e70b26520cb2c91d919621adc60496e30cc65b4c68256e3a6f25ed45bd820905020f4c8b396e190be241e8bf8906ada71ef43b3864b0dd21bec37e9259125e22e44808635179e5c04a1a8cc3245e2deab2cd1d919621e0c5088a1519fe30243ac88f71a0a1b54bf548f78c9a4bfc47b9258ac9f0e2455549df8dbe277a9c2c64d2709580e2909602a9675fbc9bc546f8e8251bca598a9f0fd633ac1eb97bf126e45fc1d888fb162a5d3c5e154f1a46a23eaa59c76728de1b5c3be833329a253c21d8c33307f60ec2a41c7410ece0e3cb7c94830f1d51be1c48ced272714fc3a083890ece0ccc3db8aab29e20fec1fc8b21179e4e4c68582e71d7a238cb7096b719865e246584ebd8e823af448e860119fd4fc635b86db0f7204c4a12832105120facbae53938a7e1edcbdf893d126e5ff448e5385a62e496247fd34111fe598a98ed31d24b13af635e87570b261d0446688f91d79480e3b3838f07a24fc43c748fb866623ea464c80b1252232475ed74124b13a0e67f93a11961389e08b8e2694030a0c1d747098b021254bbe46c98efe5d1233ec32106110e2633e870914020b9c1c487672fe20ff43b486c894030e24bf446c98bb617342e98b1519ce2f0c66a80dd2f3119f61c4870907fa1d9c8f686cf0ceb32dc2e68cb887135c341c487092e1e1ee41fe876723da1b24bf887831d06480c25d82e70b26174c35b86750c161a9433e89df0b462a745b68bc119460f4c056829501823d1a33ec289051652cc5e04675ae1a1adc3848e830ece0ff48f6920309760b9c2e985db0b260e24b8786752fe21da45528a01179232ac58d8cdb2dc653dc06e8c0316ea46140ca81910cfa11ac75e8cf8a4070ff43b3870923da1b3c3b48cbd0c165c341c4970f193e5fc45de89e113c63a0c3dc878305ce164c2ed85d3161e32d43bf96d319764e4c5fb87592fd93a0e38483fd0ece47b436786c90ed21e0c6598ccd1992176c2e98b11270a33124efd3852d89260e43f978091c34a343e1473f864258b2384c7091292223439f874113bd1cfe741970d0e7e1d643848949111a252c47c83890ece0b9cbce85cd0b261e3c47085bd13066074bf28b672f422dca4c1c767129222343848e8305ce252c47c85930f1e0e3492c864b2e1a1cfc3ac83890d7a5b64b9197b5025e087c1b9833b130523864708a9e93071af430487b907fa0ccc4c18281076d260e1fe83331306175c5b4920327153a0e3848949111a277e54d97e516d52386bf28b6f0b9a2dc239fc7091292223439f8a652cb22d6239fd3db2c9d1c26b868949111a23841c483fd0f060ccc36289df0e761c2439f87410e861f6c6658bf91d06331c2de981727d25eea4efd81b30320ccc3b3894b11f2253448083890f6e0b9c2e692590c96277ca3786010c9a2474673853d19aa4e8c2eb8cb693bf606c3b39819129623e417392590c964de42c9878f0f065c343ac838906661edcbc6981f0c025ee4326891d195614f436a85db13bd607e2eb8cbb097653dc6788bc6b03b2a8cbdc8a96b037606445d98190ece252c47c85930f1e0e3c2e68bfd2e1a175c6788bf7173a12eca7b5819afd25c3466485d7196612eca7b8cf1177d605e11397bb2db60dbc03f980d806a0502b2cc3fd2cb151be67293790c96198c37e8ce728de18d45e158098516091abfbc42508995fd61908702afdf192c92c4ebf8d9e3afabf3c7bd0c161b848d557a18d565e82bb6c6d52ed9523636a866322ee137438153cb8e0613bc325948c924f24a449387f903e24f2abd0c8f92f414e2e36c938aaa6705aca9957bdab1a1462b2cc949111a5962a02c84b12094e4e21e86ab0e7e1d9c1c794050f1e24bc494929911964e4c1a68560af43164cbd0878eacaf1d0cb2b57aba11206b47a856e387fa1d9c199838f0e860f3c3c788f92f0119f639f876705025f941e980ad29162244447867d1172218c47c84cf22ce184c3c554f78f726032a78c7b70e8214fcb71467f8dce19fa9c2c4712d21422e14486db06420c1a1c4c389270a0f2c66887670e7a5bb22b2c1f92116084a1c4c565270a5ef41c4467f81ba0c221c4d38507121d0c5fc456587121cfc9c283cb0502522c36786cb1992174c6658ccd19665e6c6624389a9e20e249c297e70796) (ReplayFast.packedGroup 6 0x10145e747918e8210f465e88fd25322344497855b0ac214f40978ce106e63a0c1c687911a0921ce6698aab0eb25e3465894cf284a33fca34955d16f610f401b80ad08a23d4a1d2c1b32472342c1d2887310f71d64bce4873874a2aac66987830746223460481332d290e9667683a519c2172467b43a599da06cc6698aab2472342c90d8c930f7e1d9c3c18873025e04cc60483370eb20ddc1b98209071a4fa413883a926ae062c4988cff074a32f46588cf7119e164c0d5887b0b9638bc1469328874b4a6449783a4926304bc6698aab026630243ac833706ee33b4113887b0b82233e67b85930b96330c296913290f72aac0d781ab19ee164cafa8f1c90e733b43b3887311a224c443d83a599a61d041d28cf690f7234449888cf1202334c67681b32436324c3b3888d10f632c467b85cb24b2173c661864b16421b64258852d27465a8c6828bcf0a2608dc366971090f713142e0487399a614fc3a0855d0faf164c67b41b399a61d0455592391a16486c64987bf0ece1e0c1e583e707462234604832f02664edc439887b11a206cc67687b50a7e202cb728e950c0617fc6f18ce10fae34143bf970683670f2c669921b192648e468583e718121d04555888d065e4edc43d883b02660fa45bd93af196202b40d953afa472342c2de8cd32436324c1f38c0915562234099878307465a529cbc2371a094e4e2fa910aa70b1bbc04a53518906533274ac7670f060e8c4468e9518114d26c00893ca65b0a4c9a45329ac1a330a993d675251a4d0204bc0c12abe58f404b8518a4731f04c0a521b87120a14669490d895624322b2c2530ac9480e356953ea3eb1efc90d51df8e8e5efa8d5c48b2e5546a63de91aaa2b706a4b5f50818f7a5bca825c7bd23513af607896328033120400c415380e2054a748c6b52ed93a0e3de980a997b1d2c9d74ca98d725d9a505c7b9272d281e3a591de8e9b1ab43a6499f83fe55da49ac04f28b124963df91f4922b05cc4cf43458e860d12474c05922b5217612c885c91cf1aacb6d48e386665f7c47d48c984a208ea446c38f18111a0625085388c571decba94541aabe46d4bb344cf91c623a448e88950d060ed21c8c52d0a250b9e3589238850b133c1c8853d050a0b9c5fd44cf8a820e4438987410f6e0e3c1e897128763507431542e78a821f041c8853d099e0a143a08767075a2a74bdf83d7127a24dc47c917f11f60ec45e08b130dca104ca2087e719b61c6c39582e70b2649642a1878f0c9633641c693790d6a0fc49a897228cb708041274541850a0e4429e888d099d0e4614287410ece1e0c19987b70a821f049b7865b05ce168c2c9920307221d043db891d127a5efc53a465b8e821d9c3db83330a824dbc3e082850f060b9c2d185930d020e4630186770c0a3b843e185c7127a131446688f90ab649643c7848b0722110445388ef0cb51a063a087b726de247449e97bf0f861a9c54e97ff1545150626782850f061a042a083a305ce168c2c98e91071e23222a0c681099e0a143c182e70b46164c2a087eb099d1a063db876706661d0448d8929099e1b4c3c7838f0d0223263f58c068d031edc3b3833305ce232426787eb0d0233f2464c7b70ece0ccc3a0891b1252133c369878b0c9a232417387eb0f6e17546818b1f2882104cc038bcc9193133c142888d8fd6337a43ec2f12ef51b4e2c988ba8d031ad436945418dae1eec30086031dc233f468186b50eb61dec33196472ea6191431396ff2376523432082eb2839133e1428389099e14f467044cf8a820a143a083890ece0ccc3db8ce1155632c42c794831d06302435a875b2e86180c33b86811a0a198c9bc917716f610cc056855b2652133a2a0c88d10fa1ae43a083890ece0ccc3db8aab290630244648d0b26de5efc2a08cfe91930e249c98ced10fa2aaca418c090ece0ccc3db87590b7a5e34a1283cb16f60b9c1408ebd111e0ed2446c2850712338243ec2850712163c670446988d224f2369c75b0cb3164c3a0891b1191150649e875b08d3233447c887c850b51bc840877d0a8e1ef43a087670f060ccc1d682850f821b5c9a982e707ee164c49292030a82182cb8d8659082a5a44234846f03ae160c47385ad00f206148c086d3111a46a42e391fd0d1e5b445518bc719521abc94e488d851607f41f8836f16b11b4e19986a926824cbc49b83d722fe245453846598f0651bc84083330ece0a1417387410b26480c2a089df0c161b5c9a983f7124a1f043be85470f7a0eb4ba786590da61aec19097e70c72067401981250b06162499385ad00fe4bb429c904b2b7258b2369cb59300a2dca32cc9250e8218443549341265e24f41e583d711f2299453a878f2fce60722a0c6d726a60fdc3e0877d0a8e1ef43a08783075a150420a81d703b206542c18589092e16b402c807929ca196444685c723521b4c13e8a75301e0eda446d1fd22de4b72369c7bd075a46a4960827d239e11d41db8037112a0a6c4a1934d2f7e2a8a32cc7410d52150c99783d71549185e35493410a8624fc655964f1979150636b935307ee24943de87410a822a945328a750a860c84a1a8aa28a874e149a0454187ae4cb4bdf4285adc651bc840877d0a8e1d9c3c183ad0dae1fac9a982e7141228345038a0b07ee164ca418c07050a340c4ef8cc1050e5d3cb4897eb03ae2f3423487230eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6a6a3cd4718e21c6c5e88bbea8b30f5ca364d47a86a320c69482e50d521cec1998b1107f6351c997543ba46a4acaa1ad43518e21d64390871f0e363324bd686d7032e2c441e2904b0b8e21842ec8cb2a86b31c436b8cc70e3650d4a50976b1966177466254359992173c58851bf8eca46fa9dfc49908e94e6e35d939a8a871d8c2a1532b83fa0a6a503d32b140d4df61eb8aaa876f0edc8b851ad839657ea6a2c0c118a5327e2ec8d4499370a1461f456f994215bc1738c3f050a31fa2b7c759195e326c2b78cb091a71c8438d87108adf328417382e52882104464f8ca3161a30fc0a4853d0eca163c9a0893f127a4a6446988f9235a15bc32584550c55327e1738ca1288210443aa8721268e2c3464f85d911754dce36f84710d92075428e4ff19fe23d0a8d6ca07235a328a9b7d04b04024602949c40125254d1e9d1948f2dd21b2299cc58f266f10f49909335268d2ed65d9924717694cae9469320a5571d646755293880e30d2948c1f12421325e64b838918bd478636c8512a38f4a4429551c582ea03ec94951af8eb231428b6cc47188a5b146204d6188d6144a6a3c3d7153534a63ac8cd099371f74638c75518e10b9e3aa82e718e31d643f84c658d52519a5cac58d277d253e1ea96ec922f0424a0948978ab23fba173cb950dae0b944a786a90eaa1cec38d82e7163a313c3f38bd106660fdc5e58283112d0b9e3aa8cf30bb20b9c3aa8ce9172a253c3ad87550eb21c8438f871d0e36333c65f952110c212ec1fb8c5d122e2ddcb308c64972b0b9c36b87550eb21c8438d8c7119d228145018c9b172a32fa64dc71b18e21d5436b8587163a17646794c718eaa323a5cad52119fa2182173c2e70eaa172c67942e78eaa333c29f8b950eaa253c3d882e50e761c8438d9341127a0b9ca508c4f191e0ccc9b793730ee634048ee8cdc89974d0449e88cd127e22e429f843d099617d42ad4b958eaa32fa173c755163a1d544a782e50eb6326c6949735199e1cec38f871d2d26173c2538c712cc20b9c5ca4d299a52173c6a34d29836a02e46948cf90b9e329a694c5cf1ac1326e3aa8ccf0eaa1c6cbd68d290b9e326a694c40f036a1d544a7875b0b9e351c05c8cf91a5132ee36b94d098cb171c05cc0b9242d317649381d9258130e63ad875926552d0629e8b409117222c85f4b418b1a156a597c7210e365a242bf4b238f660ccc8b691e095271db4627494f8eaa1d64683494d8eb21c84493c5c710c1225ea3683d7154d19e60b691c685cb1d543ad82e519f515863b696ec87c31b6c82542e585ca1d6c66542e587c20b94a4143e1a38a317445d42e59526471445d86d10ec22c8c8f689490ff2519c3538679273a1cec9be894f0ffa252c466894d10ca164c493878f24b209943258cbb06861c6c1f0828525564a6c28f82330bfa0b940b980f9235d0f8639d963304ca192c1a1871b25564a6c28f82330bfa0b94174817301f20c74025886b248a225c24583e103561582591d1c50816100420391c5152622ec2e68cbb0eb6175c2e98b2f12521fe4990945916452cbe45d91c50ba6175c3b085cd19761d6c5978c6518712cbe5978b41248f1cec3909336a38b471445d51dfa7461bec99c51dda746523cb4286c896472d0459794a716454716a4691c50e364e541d6953ea38b1d6ca3747118dbe52621dbc3c524665abc10d91fa866b164c49e8937119a23e48bf83b70e2e1c4419a855d24b25f0c3c74cf9ad6e47749904917922e4ec265dccbb11752516368828308020f5c4a291de997750d43ad8cff28761d6c5498cf90d9a1d8c65d8c8b080247b44a487f92b3932ee3ad943b19f232ec2038c4a99772a4c2e6873b0eb61d6438f920b19ca491c47885d7197546be8e291aeac6700f40208560aaef11ac2c45435917650d4abb559da3be2a8aa1ac75b286955dea1d82d92a7f1d6c3ac871b19161b5c2c38b190b9e17642ea8ce519764cac66c54fd8dae161aa66c6b923e950eea1d88baa91b1d6ca1a8c8aa9071d6c5e3543b8eb62f1ca1d875b18ba51be0608c7898bb175c2ed85d30b9a1d6c3ac8b1918ba0a14a2ccc8b18cb065c6724c5d98d63174632916f01ba5f3aa1dc75b0e362f1c6258285272a322aa1ac28518954cae8b785c72f96485a67ed6770b8d2a4e3ad875919f92a1e5498285150d12a629084a92655197ea7e865ea76f1b8c28953af81324baa994c5132473125c23b51d1813206728c2c7790f5d3a5604c81a69bc7128cace4c23840a0d02498c291210124be0c4808b092e128428a48fd81ba1b9c087810d2fa123462a581a4919f00bc01981a49197037425d918108d64612446c7030d6e1fc2175c26904020bac12348798eea1f9a43ac253184521ce419885728751fee04780c88faf0afcb1447918e72508c2da81a48d7b0ae4a5c43a582be05643bc946286a7127402480530206068a0d9c4b10a5a13ba060d21b0ece324c91c8d0b19a606cc1d280c1111a302419783532e1e32c21a9caab0e821adc09984c50d7a1d5c0cd8cff0ff62dec14691d104120d4c43c8cbc8d7b1f5c3a0878f1252232c43a856106a610cc21e82090c5a33fa060ccd3074a48e4685921b192606cc4398cf70b262aac3ac978d19620cdc0cd8a1514221d9c0cb81992ff216dc59081ef23e208240f0879119fe1af41138b7b01825a948fa80ad1e32) (ReplayFast.packedGroup 6 0x3d0a47bc76311ed1b06360821d2cb944f602a80590b11405e97a80ca9e5747c43de805f0e721534a4880389b0717d484249e793ca279c0454d4d8352023cb8540c3817a030c35d80949a8f0e0c11e4b5380b257525a4cb531692176c6c24b538b9a173c5a94d298d8a1f6a693d12b1ea206bc7ff4d138e964e82688c1d7285d33062a384bb26e65b1265ed12f1fee156489b4c71a39e1602632c6d10e091f2e1fe87ca98bb06a47a04c39926e237cb594bdf8cc65ed25eac49508ed2eee02f87bd0d361304b9847198a7a1dac38c48e38ee2238a400c9370f910ed640083b4976f182c3048672976b4a4449b470ba6424a3465e4705a3b61c1438593ea8e0b47b438291da975b1db4a404b3384e608aa598c2a1202d2cbe7cf9075036e40aa592c37104d64ff2584c05f06ee0dcc1389356960b08dc7954b01897e10c257bc74f02660d52500c6af2645277e1f28337272225ac97e494d812600e21dbc3e5076d239e3de96f68cdb5914c08866d0f89234e01b8089089d1d6e02f8047008a0dd2297c52f2a1d1d6693a926e8eab017c03d8047008a01e4b41470f960e185e1428afe86d7017c1b8836b06ed0ede02f83372f4a0eda2c7c2672d0115be2fc913c85cf1dec36e82e70c550ec687b87d522090cd6331864705cf0ec432242e5a46a2802143c3d72de9017e02f82e71a520a1c2e488ba80bf017c30b87590e421c3c493870f05ce34a4143858f0eca0b943ac873b066a15bc99b8d110a8622ea2b7cd4d1a261934a4392fe866b0b9c69482870b1e0cd417287590ade4cdc59985d511751c3e38782e71a520a1c19a8c710eb61c7c3aa88bb0baa2c02387c2e71a520a1c19a8c7105ca1d6c3ac871f0e1e239c3aa88d291cf1c3c1738d29050e0cd41728759129a234e45d85d516611c3e1738d29050a0a1c2c7833518e20b943ad87590e421c7c38d86dd2e36234c2b7933719822184a908a090e1e5162469c6dd0eaa32043f386b923391d5605c9775242d185e3aa862f05ca0b9c69482870b1e4aac99b8bad00be32dc3548c710eca1d6c3ac873b0c2e12c439d878b0c9618ac35c852d298a170c27747558eb2339c67582e50d521cec17382870eca34a42c7864d2939185e49487f90f85017e1738d29050e174445d401d904e007402f8134866b0cd41738d29050e31c438d8617294222ec2e48bd48c2f0cd41438d2905ce22ec2e485d1196d0cd60cb8c710e360b9c69482870eb21c8436b87e7117631742e8833488df32341428c4c866b310417dc28519010a1e6948c7105ce0b943aa873b0e421c7c38d89df11761b4c1438c650a8624fc49e88b911f20cd43b382850f16192c17d94fd191a1b74b8d91dd1612191423789c91902239c2e5856f26de321a17dcb0513be31c430b84b523fa0bec16c87590e461c6cbd6841507760664b368b2f00b21c3e3f28cfc8c2f277c58282e505ce34a414388bb066a0a14632893f11721aa417d82d90c2e234c2b7870f2db63202387c73b05ca0b9c69488bb050e185c2b7870f18e20eeca20461785ca0b9c694828711760cd414287670a86323457b8616960b2c1417382e51a5222ec1438c65127e22e42a186a913be0bec16c8b25175a5b6c65b88d319cd2eb62b78d26964b2c141738d2911762c9465b85d916292c9617d82d90eb602e2582c2e705ca34a445d82870e76150c17d82d90eb6132c2e585cf164a02e45874335975a0cd417282e71a5222ec143854316092eb619a82e71a5222ec2e78afe866b0b941738d2911760a1c63286a905f631c41a1873b0e3653f436b87e707ee0cd461a4b0993be31c43aa87210e3618ac2c496852e990e462588390850f0a1c8d74af78e3631c44ef94fd05f60b6461c428798e21c6c14394fd15ed0a1e17282e71a520bec45d8b09050d2d4636b841526a52c263b3864d263a598a143cb5116120b9c69488bb0eb20a1a5a8c2e71a5222ec4ef82fb05b21d644698b511872173c6c14b098eb2330257bcd2905ce1d64a2c49df85ce0bec16c8d290eb61d6439089df15ee22ec58985d91a8e32d257bccd513be34a417388bb0b9e2c4a4efc71b18e253f469482e70e23277c64242fb9a520b9c17d871113bf0a14622471185f631c438d8c85272a2f0217dc2e528de34a417388bb18ca24f447c893f1172150c3548c710eaa1c7c38d871115ee1b94ba793952f462c243b38285191a49644ef864b19024a6cb6d82fb209631fa584c2e51a520b9c45d85430b5e2c166268aff0bb245b257bcba118e20b9469482e711761cec38d828517625eb44c5898907761b5cb3b870f17751c46a378d2905ce1c445828af717520a145db4af785ca34a417388bb18ca24f447c85430eaa1c842e585cf16122e945d691dd15ed2c2669482e70ece0a145da8c8c960b0b9469482e71176319449e88f90a8631c439d974f17be132c2e585cf164a2c143b38285191a491c5844b059602529c5824bdf9a520b9c5eacc47050a321a388cc710e364e541728d2905ce22ec2a18c710dae5dac57c87210e3617642e78bd50e222f7aa37c759179a31c469482e70eb21c6c9ca945999220a14628529d809e21d219ac283253a0cd2a1ac43b0cae18526a3c0b9124d1c3e632893d11f2233421e97b90e1d2cc6599854316612c962b78b249a53310ca1a8c831a520b94354873b0666351c14183f928b2)) (q (ReplayFast.packedGroup 6 0x51b295fce57179d46461c18dfe9d3f1fbcb744e058c16183c4e2c26d0495269e72b89c5257e269c74f4c119812523467f49a78c321cd438f89a71c0a30441b98dc983ae4dea617c83d03c530466088c08934f304430c8e810e6a1824305860f0e3e01341c181691caa092c12783012322464c128826d1b9239ac1b88eb701de269c61794058c9e4a02608c6190c16183c1a18c111caa092c8c98085028e2b82608c6191d020d0c304860f070638140929401010a05e41168c10a803075c0ac52bfa57e4e5c0988c0916f60f6455553979812342c1ee8aaaa57f395c30c87350c12183c38f837106e62f3c95f8b332d124e6a95fc6190e6a1c7c1b987272dd2186438f95830f5d4aae6fe8e130c62382a72bc60b0c1e0b6412792ab082e5b9472b52ab8c16183c16c824f142a28449cb96ed083a395a56fce811c3a06ac56f94d71bc9493e04380890741392630494c49bd3061c1d08081286d19f66f48e2a8c3319f4b28867d0c12531430c4a43948612442478ed89487500477346198c3227163058d048c3319f469093d7257e271430c952d1c91186624180511a424f5c30c86550cfa182430694ff08a213145218b891bd1290e0ba85fb01f6290c92752518c121834a7d4e499dbe18c472f4e43830e47326f4ce170c6238d26b4c4c508a1271669093d70c32195433e86090c1a3b5c72e8e430922013c01f94ff08a2020c24d84c51da23b542748db301ee50dc9288e2a931b021ca7f461984e2183c304822b0262082433e8433138a342c35487450c324d0233ec98d0cfa0d8c6ab467d8c1219f467f4c61891612447654a3183161eac1d4467d8cfa348471b860b18c228c43188d049a43182c30794bc98c3318433e860b0c1a51bc2e38d21092a14b423a4d21a7ae2634349869b0d161c0c3eb84f298c3263433e87d528dd2f6e23a8ec694633b1c3098e42931b263409f898d2aaa5ba43f787830cfa4f5c305860f06860e7412586552dc63a8c71f8e550916184c94b94050cc126364c6867d0e6a182438f8a3106ee334c6f48cff156a39046f6834d18112ad63098a499c9215646ee4a31931a19f49eb869b0c121a2c305860f2326355c1388343045628c438093df0642204c2798a491ad231845ed8d21046e5b6c72f4a498d361a2c279860b14922ad4b728dde956b37a414e955b035e2ad472d8ecb1d92013c12c81712e6d2ad63048ab4949336c46db85591b3528c6b74860f0c1209c41158d57073e011c9eb86930d3a1a2c38182d30216285404580932d0927163048cfe8cfb19f44c6c7ab10eb062c1d480890b5919f69eb8ecf1dce21d433e8087131a4aac524498d90ea19f404383a127ae3b9c767898d138a0d9c52449c5a7ae182c307824b1cca1a7434582cf06425b924c6d3d71d6e21d433e808700ea1cd4304860f045639348d08b7b054a535c6de4875a7ae1a74345827104ea393473e88751d6e0b3c14f8b7a90eb4f5c7738ecf27ae5b44ab68df88cfb4f5c7678ee709120104305860f0496399402789c5053a19f44c6951d07424aac1a183631bf239340b8855910ea28c4074808aaa3b4f5c0c18a48931b182c307824b27ae399433e8eb7131a061c0c18e351bf206ac2ac8ac6931b54741d0467d8d261a7430580530cfa2632a8ec68b0d3a2ac4349808b065258b4b1982ce938b27149eb951d03064aac1d08eb726fa1824307871f2ab954769eb8ee71d9e2926b688df8938b4f5c39a86090c1e1c7c09887ef045654749fe498d938a292411b898cadeb184c72456f3aa4638d2b76c18f032647c2b74cd451a115b969cb8bcea7af1ea49eb537d99264df468556e38d3a1a2c685968915560b541ef8b7a9bd33ab475185591bd137866f08e76adb7396c2648da2a72f4e5c62956d18ab2334ab62c17d00424c42b5fc1d323295ade64983f918a55ace087943695d7007c8cb4ab595d62b1c21e8ab4ad4b1294b4ac277176d5206304860f29015a4670c829f1c415a2650a94d6ad0b020c29a80bcad071a4c34596818f521c0a754cdab1d461324754567f9b3e38641508e14acf708ac1b182d2acef09b412448a9915224f48b552a18e6a182438f837119fe4a846855675894a2edab36c07b00ee0caab2ec08301022edab27c7270e3e1bec3d7564784c203e418e5633808e1a7434582d30442042c04555fb99ee2aac59081e10bf94a8634e868b059e30249508b7aabd338e43098e70abab1384226559d8c1618342bb84769c6f38dc3098e5aab0f3ab43c48e80aa7f05ec0f552a187b64a82a91d5231c2953461a58e4891c3238430a54999da23b1c2648db2a923367470684c91c1137866f085591ce152361068b7aa77f182c30693bea90f172467654838c12183c15c948184de08aaa37ce4b0c263b329f5c69b0c121a2c306849b274313d4228539189f60392612c125184935966b28cf2a71f128c5db4d6b95de30cc0998d6aa6e7017cbd2938ea6df03cc0b681a903c5359645d8d64a66f0434806524989424922824d04920c60a8478f5323917633ca4f2c9e5141233e44ee4a239176288a4aac3db07be255298ec49f2bd14bd6369878ea5570d941d052918cde19c4045528d96ca02b4548526f8efa151c89e524780e201d43f685aca4571b6402c8053096248aa8edc4970942144a8d7d67123014676333971ea2db011cac34f43887a) (q (ReplayFast.packedGroup 6 0xe340028c7d046e39041ba834b14f92226002810d11120e0c704817b176607aa444c9870dfa3b3c3c48888976707440e78eb9182237324c3c6fd071a1c9c38f8c4f29521eba002c00502e605dc7148889a9523b2a002c6fd1d9e2ecc60086090c16261c704888901d208fc7148181189631343268701000922265d98c7704ae013c304860f18f24f7c9f18db1068600ec4444c79809e390492981f92611261e02a8c01008a04748f88bb318ee08cc349869d26f6075c4c38c79061e2e8263cc091039e36c40798e28930f4dec0da8055008a04748f8808d04ae523475c8233009e1a4c34e8dcd061e31e44c3936c976730041c1837f1c12372475c40059d920e3439a86090c1e1c7c5d98343000a03dc0788db11b9a4f7c05d837098ef1bf4380881298030e3463e8c77070638247408c00980703b40798dcd1b62076c17a809101d2037a600ce131c520e3463e8c7706fe3ae46f68e4106961cd438f837502de556c12b804f0c12182c5ce8c0118060bd46e680ed244a221c1cd8ec58dfa19347674e8198c2395e37e8ece98c311f463084851cab56747634e13871a31f463b837f1d720e0c704810d2a6d31f639a871f29060dcc9f14c779bda05bc12b8e4103f20d2c11c885311060e525d9c25727c639040fc823910a6220c63b8e29176631f46f6816f072931f645b93e31c8231dc7148bb304ae07e411c8853110638240b4839497670d2c5d981811bd931de76480fb02e639040fc925304ae013c11c88530fee1bf44094bb386864f8c720834b1bda07e408681eb116e050c0da8e09022a0e0c0b48c7d2e2a052a32bc47d2d2a204a002cec904ae013c1cb8883110e214c11c800503f2489472088130902011c13791a51d8d0e6604894b6847f2ecc1c18257009e0e541cc823f1c82494c0fc834704723a8c429885b10d2195c07680f301f237346d88e710177024405d46578f061824305880508fa384c76786530cae31da709d695063639c25d9c383110620bc4298c7d002e06ec0a5423f8706095c02786090c1e0e541cc834327c608bca818e71053a3b3c07c831710da215c63e823f000a194c403484daaaa355c6f68343035205b409a481fa9065204751829d035a02ba22bcdcd01d6012c0da860b0c1e005c5d981d7039a3824714811702ce37b4419881b10ae115c72d824f05b2207a419c08f0c161834ab495951d9213ec28195ff1d8d115e01d884d08ae384c745445790661c9c39a872d0c161c7c12b8383047a201c0a8847d0ac6115c71bd2e71d8d384eab68ea3122204fc7208343054a4f8263ec257070608e240fc1b51b9a03ac3fd881f10e2182c307824b23263a141288e411ce20a8418b4bb38d261a745d9830f1d0a0c2a5d9cdcd1d72304404780eb036a31e440d8857002e182c307824f1cb62ecc7048117070a37b411c825704a63a2c4888e409767373475c8c11011e03ac0da8c79102e20f440d885700aa3ae40da87270d2607243f38e29075e2ecc022936f1bd92ece305860f049e396c00b81b529ca5bb45d98c7b87fa2ec25d9c2391752019c2e681e6974b3044305860d08ea3b1c2818ba507fa2eca608c60b0c1e0b641718c1098f3182c30780c92ace0b64608c24f1cb51d3607680f91b8918664fc874d13010ebe30c8e131d0a0ebc1fb8c7918fa30445e78c7b1d3e3814b7492a107961a4c34587030a3e1c9c38f87af0b1618246858cff256625043fe95fa9c270ebc1fb8c7d18222f3c74f8c530d261a7439a83072dd22c841fd8c931c260f22608cc7d18f20ebc1fb8bcf182231ee349869d0c16464c9f1830698233a7c63c939718a60ebc34e86090d16182c3078e3706fe31ec71f8e552a96304263dcc7918f63a7c1f74e379d3e31e49cb8c7b0c320fbc7404c7d98a60ebc1fc84051642324c63dca1514225bb263ccc53075e186439a875b18f20fe42028b2119262854b764c79979e0ebc1fb86930d3a182c63c9193060e0c84a404c798c321cd438f8375075e0fdc349869d18f2015c742948d061531e630c87350e3e0dd41d783f70d261a741878a0f80a652324d3c60b18f6182463c864d0fde31f21d7cc532dd2395c5e78a0f1d3e269c1d78e139422393c3058d050c1233fc74294830c321c9c39a871f0dfa0c8419183250f5e384c76281852ca24dec5a98e3729d60e0c9554e138c321cd4304871f1d3639347328c1107060dd49bd8e12875f182467f8e9f1a16283c4d383cb19260ccc959893722fe0ebc140832116f53b161ba83f49d0b182c3078e6d84d2092a727d6ed00ae1a4c34e840d24965bb2507ca0f2a3a269c1e5860919fe324c354874506664cba507c9a7257e283c1dd8ec4942746447274a0f941e192ca8e92bf134e0f2c72b86190e4e1a4c304868b0e3e33fcb7492b30f5e33dc4a0858b0e061ff428f85fd2bf610347364a0f8c96186495f8e570e4e1a4c304868b0e3e53ec67f96e91d0a1ebc5078a129d0b192c30c87270c121c7c67f96e92bd259443d74a13aca21c0cb0c9522941f03e4131864b0c321c9c304860b0e3e341467f96e9141e284ca7d864f0f5e4a04b28817329d539b630c86090c163a14736826502e603e46828cff141e284ca02551d9d3e342aa7dc69d0d26182c8c98309060e076420c548d808a183c3068099023e00e2a37c3bb07dd3b16349869d060e3814762546d8502) (ReplayFast.packedGroup 6 0x6f64208885107e212c412816f007a09741a59623026a0e6c1ca800b002e046c08c87670e82201c107821310161ab447a94348037006c76640bb85a20fb200dc7ad1ce22ecc71480f9174a05b405d801b104a497434e868b15d236c40de80af156600441a1884d1c820b441a68ea30faa0fd25d9d6b301752e9605d81a91b622bee5748ecc903f01e40ea81588f5b1c0405d4399830e4c2a063ce710dfe3b3a05dc0bb1ce2348472d803d009e006c42580cd04aa0e64714816d1d92031c3d68eb9103e0b746e682d903b25584980808300fe13ec96a8ecb134f1eac2d6481f818e4a0240cc7d507e11eb612a804f05b64a021ccd437017639c46908e5b05ea3ae416d86930d3a0c1c393869b0d16020c03b806f02024d7c6e68ecd07320724a7296ed1c1217145e987e70a320e145d289a71d9d0e666e68ec90d261a6c28c81c70a022bea17ac1cd03dd06f6304860f053a0a849e78e4081af58dc40d40bb8176390c71440bb8176373406b8db1011e006c4258d211cb6033402780c71d92497401e816d103e06a472095df04a6201c420881b073206f417a8eb88733032c29081e485eb06d470993131c11035e3eb860f0c124f7c7208d211cb6006c4258ea30a4e0a74b1440bb8036212c6908e5b019a209402982f51c82035c714816d0732010c04891f1022a02ec751834d035604d21ccc03d1a42396c00d884b019a0bd47208253018e013c06b8e2902da201c420869b0d1636c427981a9073204c42e38ecc87333904129810304ea0cac9e982d91d7231e41c28e0902fa55443f683af0812048a17ac05304ea006c304860f008e355c11593df06c60d0c14e8db11d4606bc5598165184a382206bc1cb2791033676486090c1e03f407880f71ce237346d880bb27be0e647518e41053a149a063c47d05e9006e6908831025e00f472d804f019a38240b28e570f5a200c00d8ec901ee2ecc6d8401b8036396c0668e0902ca395c01e804f10621eb440180e9022e206416c80e9106222b4250849509463b2c7638ecf29ba15ac31881b5018e11849c88dcc8037396c0668e0902ca395c01e804f10621eb440180e9025e035c6d88bb300363b225d9c7350c12183c07e80f101f639c46e68e2904ea4f7c05d81872341006e41880cd0f5a382472d8855115a2064250849509463b2c7638ecf0ad65134318801b08bd206672d80cd1c12059472b803d009e20c43d68803022e1c9c39a872d0c161c7c40c8ecb2a324b9c76391b929ba0e140da8eb91c2639c407c8bb29033396c0668e0902ca395c01e804f10621eb44018e850316045c0b28921029e06d41c28eb91c264a8473847ad9c12182c306847d05ea0c6c3d68ecf090a3b1c23a84770a16158c6e681c312411eb613c87ad271d0c6e23e87270e6a1cb4305871f10323b2a06bce5b019a38240b28e57009e00f418d80d69033120ca8c8e368637206404180e910060bd4082810f1b9a38a40db87fa85eb1824305924b1d91035e0668e0902ca045c41880d7036a06ec5d940d79d0a0532066c81902fa0c6c75c8e8101ae39c40668bdb1b62300c6e681db05ea037c016815897b7206418d8eb91d02035c7388bdb08fa01f4066817d2aa2015472d804f10aa00f4304860f27be39040fc825304764a4476786311d8e125c24a8ecb1d9205c48c888029807206418d8eb91d02035c7388bdb08fa05f4aa88e5b009e00f407587fb036a057c2cf8ecb02e246925edc0cd04ea05f402a96c5011606d40e881db008638a46e68db118061fea066c60b0c1a020c0818111021237347648db1019a13ec27f8bda81af0c6c75c817d1cb6013c01e86930d3a182c306831104aa494c18481db25564afc04180d70202041423a8e291d923b1c0b694f2a57f05f418d8eb90d3a1a4c18892530612076c9558e5b04aa013c01e86090c164cbc714816d100611f46309309257d4cbe0be831b1d721a74349831124a60c240ed81f2a55703a4950c0f903e638a2929c31b1d72494c07480f501f203bc6d88e291b9a02440e880dea4a7396c12a831b1d7205f4027803d24a64aac98492a110054c2663087a91d9d4aae18d8eb91cb6013c01e86090c164aac401847d18c24afeaba8ecea55705f4950c16d2a6a38a2929c17d01020ea472d803d0f523b3c6308af302e21eac7654e8186363ae40be8e5b009e00f4304860b05b23a04738825505ba37340ed8159005a037c04180e9020204147148ec902da200c925c48d10263b2c3d695749d030c6c75c8e8104ea1fb49fc4e8185b2075c20e431b82fa396c18d8c1105b6373473881031d020ebc13a82d907ee40341d0917125253a063f695508637396c4358e811ce209549258ec901fa0c6a925ce5b1d0239c412a817d009e00f437d8ecf18c2492c40180e901f203bc7148dcd039e07ca925c16d2d6638a28d2ce5710053a0613a817d1cb6013c01e86fd1d023b3c51882591d9605c440191910e023b228c8c0fb01ee03c47148db11b9a073c8cc4bd39d721c9c3498e5b0d361ccc34e86090c161ea437d95750dfa3b2424c84a51ce20c1c76385130afe3b2c16d856709fa2f4a72bc25504b2395c7384e858ac6182c30685690ada3b2c91c8ec69c27070c6e68c778206300617a9560976746547144af3809e096440144579b9a06d422b87fb15e604d24c3cded1d0a396c39a860b0e3e)))) (q (q (ReplayFast.packedGroup 6 0x283c6e681bd010a420a105c5630ace04bc76341bd8c1618340de96011a6e11ec2818ec6837b03140028ded008a1a4c34d84fb0a3a1254097951924ae38a40df88330c4617c209dc817107a079a097c60b0c1a2f52063c0cd1d96005c0028ded0e4e1ccc304860f1862170c0638e090636160c0988db1009a3a140b5806914662b2c6b98b8d11b602a49128251041608ac72040cd800a560c6f640c789ca170200bc0171d9200146f685f52b063b2a00bc0051bda005cb298e28802f005c76440698b2e1b4c2cd401781f600146f6811f2b063b2c0ba806903ce210444280c70686005c4b58e8a818f00140a28dec80d300146f68045037606fc7048dcd00370154612401782ea182c307801704a2095c1258e5a802f00146f6811f072a0e6c3c48ecf1c0a396c1c1837f1c123ae40bc9400800b1c9c349801b1d1605bc00b80691ce2031c6d880430276033471480f901263b345748ec90bf2001475c87e703820ebc0f394e1108247c44428125072a0e047044005802e00140668e2903563a8c0348e7101f2006c74580c71b6205bc0978909022a049470481bb1d0a497a097c0691ce2033471480f900363a2c0b781b503ae079c704883d022e3a144179570819b01a473882f51d72031c6d881070d261a74305860f03ea02140bd824b1c12396c183927e818f005c00281a91c520bd400d8017000a01a40d48e29018e396c7388e8b0d261a7475c830705b60dfc5d040c78d261a74305860f2a1a4d6c0e681cb0616093a034c017000a006c745860b0c1e01a46d881a9018e38a2034c01b1d16182c3078069018f22247368e5a80d3005c0028e2903561f5c751401780363a2c097826104ba39c463e8e40800b0014764801b1d1605bc00b8e09022e031c6d8813b026a20a4034884f019904ee00d8e8b0c12183c1a1834b0692390475182c5045d031e00b8e09022e0014764801b1d1605bc09786930d1603dc034813506860d2c7208c7d2a061c0a034c117009a3b2400d8e8b02de00f4305860d104620a4417922508fa204c2408ec708ee158c0a783831c0a396a00bc0051d92006c745816f025e00f439a860b0e3e015403480c7110e20a409d81bd1b9a012c401884b047e39041ba834b026a045400b820f0426115c6d882a11ce229f44c38ec5072d115e307860d0086253211fc0051d9204ec01e806900363a2c0b781bd1b9a012c401925d018e20a402a812f0d261824345860f0c1a011c63e823f068604d408a80110072024c6d880af053a2ccc381423f803604bc63e8e7100963a2c0b7803d0c12183c1bc822f1cb60a744ac41bd80aa06f47208047184906f60638829037a39c40028ec9027601a402a801b1d1605bc01e834b026a002c00b8c251006010c4258db10542083a0dec05500363a2c0b7812f18fa39041a58135022a207c612413b80363a2c07480fd01e203dc07d8e711b9a36c471488890122073c72d82f301bd031e0028ec9109e031c066c0fd01e203347388dcd1cb6046e134811985e64802063c03d000a3b24034801b1d1605bc912804f1cb6006c7458609018e0de4720834b12ad031e09787350c161c7c8c9837480d311f424684811caa3b2a002c01b1d16182430780051c52043c034834306963904a16822c80d3006c09787350e3e01a41ba8afb1d16031c4c38a72818f39046d8869d0d1639c416882a114c101a60028e2915f636c4063801b1d1601a40b7803d0c12182c30781192a0608bc1bc8ecf053a396c559804f100629f43278a7a823300147148afb1b62031c00d8e8b02de04646e6811b039a3ae46088456823704646e6801b0e6a04bc38f837318fa00147148e8b023638240e193bd070206f475c411b821e54fa08cc01b0e6a04bc38f837318fa011c0028e291d1605bc0298099039630948f88e09022a3a1409a8e27104607144178eb9037a053a063c01b1d1603d40758e711b9a22240e58e5b05e61be2002c01b1d1605bc097800501f203cc0768e711b62373463e80430fae014c6128ae11c123a140dd8e26800b006c745806902de1824307811903c6070475c800506860d2c1a48e411d46011c11692bb045e0de41628081053a396c6d880c7015e023404791f11b9a0494ab08e0905b208fa063c811102a21c408d406984ca0984063400580363a2c0b7811903c6070475c81b503d2182c307813b102221b42ca8069123e396c00282d92c4e06fc6e64069803604bc39a871f06ea3904745816f1ce217fc0348e991b6101a601e82a1015e2acc4bd801300d2200a2ffc69d0d162bec1684595803604bc304860f18fa39c42ca822f06f20a748b28e5b062e0b6416e93191b99165600d812f18fa3a2c0b7803d0e6a1824307871f06e606f41ca882b110e04540058011022e48944848e0918c236c476780af053a2cca0dec3bb008e1a4c34e860b2326396c1c18e0900aa309418484148277006c745816f110a209c1cd81350276164c08b8ecb285e382208cc01b1d1636542ff8841108621bc0de8e4102360d0c08c411b80363a2c0978c7d1ce209840b7803d0c12182c307860d2a0608bc1bc822d1d9e0a7472d808928520c5c76382dd08ea142c6e6411980363a2c09785ff1b2a06f47208c7d1ce209844208885107e20940b7803d026a04ec1cd83950016045c08d81190ece1d044038e091236165463089290f15) (q (ReplayFast.packedGroup 6 0x19a062cdb5035237c2033c35303d2019c77382591a423982033c1e906a623840f4859504b221bc1a980050a2e494406288f51cbe17ec03348f59a420d4a32ac69d0c121a2c3078e392cf6355a033c06700c60944304860f1a42377c6d186551aae08ac1a1829d035224222cac86f03d2019c031825106a6001428b9251018a1824307954f1bf216546ab822b06860d8c14e8eb7035623d46de89099566564247ac35303d223862ca86090c1e4f7c463cd212a8d21be0f483532aaa1656690865483d30d4c4b5859510de3b4c47080c5000a145c9288ed901f63b9c304860d07c637cc01e94291082114427481e91b6d22260da93108b2b238400286090c1a35a4002851724a203144448517000a4944521835310de242443880c502ea0e3448d89290b2a01b446388f512d637ba47ad2511256060c29588f4925713f46f84929a142001248dc517000a4944521835310de21c406281750c12183401e806d100e231c42081e91ab200149288db52afe36ca0f4c0c5035207a2484c871018a05d41c6800524a20124304860d29fe114403a808709d225a42ca880300da497446385251da236d447a81a90162577c8c68dd10ad630947064595807a00fc01d85951b3521c66908870911303a44118969012256b2437ce4900090d4e00285170c1218344378353111235646de4889800a145c43783530e4e1c7c3d780c524a21824306845109d236dc6da8da70f1217ec679486f8d3a1824345860b0c1e0944437826304ca097c12c8e671c76394411594832a9521be128860b0c1e3a6c12b824b1cc90d4e47080c510de001428b925114860d4c48480c501e600ec0028609298a222476b4909818a00140d495011bf10d4e062800506a624240d495011bc92426002851724a20d4c47080c501e600ec4378a431c923a34444c05124f50d4e47087270e3e1ebc002888906a654046f948f5a10637c2444c8e1018a03cc01d87270e3e1ebc43780050a2e494452181a91c9222243c4896d24f522264448ed291c30314002851724a2550a444c265018a06a4079803b000a0144a1488110076200c41286090c1e1834a7f845101121314058919b00220a7409a822b29a1145e002952d0a2d203eb278bb6816b203c05a478b84f248a22cacda12aaa369a28bc0050c12183434585170d364e8228bc5170c120014a6280c50f161ccca8387270bfe16143118aca8a2f00142ca85170f160314349868b1bea06ac75887d70e05221607c80f31b4921c6028804f1cb921be0ba884f82e63a4a426c25124021952411c0fb1255207e45d8c0c82331824307822d03964d6a062c005103e031400286090c1a3704ada952d02310d4e3c48cf28233283c71a8e2d091e376c4268d9f01ee20cc08c816f02e238741a98e2e8233046470a811b1c2e07e471a825f007e012408d8e170206014c307860d0132309401c8dfb022a24d41c28c011c49149e7128e150236385c0fc8115012203fc6ed869d0e6a1c7c6fd83850fae512c71083770792208c424834d0a4e04d41e98be4909b56342748e3082330464a968833141e31f2419c6930d161c0a08cce352a5a38b4304860f04e2355caaa822b06860d8c6ed96511c5e05c4419811909d2563208cc03d1c420a74247869d0d16367c16980f7035e2acc57981191c2d20ce349869b0c121a2c3078ae709ea4f7cb16482984f24702062c0050c16031427d91cf29fe126c1ca481f971253fa40ac08f29b117c627d85d7165916be2818db2818b17c40028829018a16ba328c6930d3614622d7c609298a38aa062c0052a5a001406285178b5e0012062c6930d1603140c091cd0e0503160628107131a07d2062c0c5103e37bc76b86090c1a145c5c4844c8a2f36cc01e8815091e1a6c34980c50a2e03c402586090c161314aef9651157a2aec4088ed30ca205c44034815818a1a4c34d860b102a3b42414c5f1018a001402487270d261a6c304868b0c161c7c22a8829106616bca9685171dbe594455e8abb12c6193455f87af0e062e2448c4833aa5a38b2415cee30ad63842414c5f10d36115434980c50a3e145c54c482780e207d240fc6930d36182c40ac519239d1e2e304860d093657522f8c0c5000a1a4c34d860b0b2a17c43c580932ba214648e783950e4e1e2c2ff87330c160014349869b018a024cae88519239e16248508049102a182c00291cf2ca2188a40ac6930d36031428c8727143237d476d8e11038624845948835039a5bb440e87e71d82325475e8401075d1e2e002878b27d653fa3d6cd3524e51e2e06280050d261a6c30592510a32473c1ca80052ca2182c8e787330e4e15fc30a86231969193e3a286a911c1188e31185670ad2382a311ced30ada383a30ac17b2b3117c62ca804b018a001439386930d361ccc304860b1bb600f42f885191c5a473c07885011c56425471896511c5e55142bf81710ace34e469d90a11b3e06bc71087d51a7a1aa43a29341127e4a6430a8651249917fe02a812508ad17c69288e308b5f182430695b48b2b540400244238496398a0f6c1c903d90e5628085031da10c6e393873300aa01642c2423f80a64dfa107c2d107e9082e25094d4837b13942e340c78846465a00bc4e52c79001676680051bda005c06395831d9617dc71480cd83025882063c017019a3b2c10580051bda031c2d78ae91b62) (ReplayFast.packedGroup 6 0x1d843428601074e184439e87c10f1a4c343c796a10c96154c48e832d0aaa1d6c3ae89a113323a0c9d1899b0bc626522aac07900f60ea22a9c079008a012403d85550aa60ea47f343a7a2d60f6c1c7832f2ee10d46342886f00ba280c39e87610f6601e4024807b110a24f447c8929074e246c51389b9133a0e3c1ed83510f1d246e0238049123657921a8c877071e0cbca3f83510ab23a2248dc885127a23e402e8a030e7a21bc3b0864b0f1a246c4c889299406011c024897b12521ad4a214929944e26e414289d6910b017434286b114061cf43e283cb2df20174501873d0d0a1ac43e2807900ee01ec03e89548d0b4a8c4c0405d940621bc3b08a09125222143d9807900ee01ec03e896d1322279c4ee8981138201744f6895d0d0a27224b6ca09125221bcb7c83e707d625b44bf4929941222144e18a03134608344df807b00f20d0c1d5820d00ee01f449489e6937f01e403b8045008e01ec03e89e712ba04ccbc149a38c0221bc4ed8a29142e268c3a596f907ce0f2c4ec82811382290429f89bf0eda2c8a4e0c6c3008601244e049db93b65be44c849db93b626441f389c893b721bc1c489aa93871d5c4fc49c1896a16f427b492980f20114023807d0b5a1b4c7ea90c1069242e2442c8850eae27e44948a02934b1f547a9498d932225ec4e44929a5462604484898d12f624a24c6c43d00f601e41d48991008e012410690b712370e3c4d54885945e292c262807900f6246c4bd83a7110a01e403e85ad0b8e5ec24c3c30b23ae0c121a7c38f065e0d3a4c2c04d25e525ee19b875492db0e244be49698d6a18b24acc20d2cb50d36821834d20cd21be43789578fda28424a6d0932dfa3f2a4a3d2cb214d24d60b98fea92571df4319486f940621bc484892993920a144d5491b93820a144ed490980f201dc03d807d13cd21be43789090f824a8c9ca92150e561d541fa490990de1fac504405d87d2017247ac6a90d622612470c73d293d22164e089a5071e292a437c9c301822932424c6b128d920ae300890f10be4b4a411c4750b111d5e3ab96d880bb0a243628ab080b7015c02986a30d2e0c3a00ec6132bb246aa007c4932fed003602d800f001a002c004805d069a06bc00e94888a4f00ec02594f88a2f475c9cc8246887f2f3c1a9c403176107e69e1805f06d1046e3dc87bf07dd0466158933c80c3046c03080e92be9018603080e9258a149c1a981f900c2046c39387350c12183c38f9519025e10fc7718ed5105604649ef86ff06e21ebc7748d1d0a2e355208cc0610a4e10fc1a981f9047e1a2c34e82cf0e6a1c7c0668373023110fe0fc9519025e149c002806102360afc2d78e791dc63b54077882b1baa5634262843f0ab203346fa443f800a354c6a885cb087d16be399869b0b75149e098811b037a07e21a9c06101d250da11fce7901de37520fcc11b03f203a400284330d361a2c277941283f3046c074941300c203a40fa811b00c203a4afa8071008604c405b85c323e206440f740618036046c0308e2d15d238c2030c11b0036018403180e90c12183c07880fd1b8238640fc8a0f27be300429341f98086183c306823e823707e407a83530236546409785af1ce637fc07a8e770ad603ac6e28a0f01ea03ac6e2801b1c3203a400284331bc22b0c055843f039613ec97645af8e02046a28bc0050c1229242ac86d31bf237643098d7a82370d4c0fc80f501d603dc00d80e91c5a38346e88e750236397c2d78e8f07063b6470687270e66145a2d7c11b1cbe3b6470687270e665afc75d83850a2f160c2b48c4486a707e41a980f7003638b407a94a91ce90d4e07492c503f203d4075801b1b823864437801b0dfe046c33e8e351c56014c6fd84a101d2001421987270e66182430585890ada35e451c9523034609bc63e8185249107e61a981f91b66367400d8d9f0e4e1ccc28b85830b5e366407794a91b4916be00d81cb1b3d145e39386930d361cd4396860b0c1a1c7c097847b25ce36d428c89470112125c0e992011b6e36bc6d185690bea0e14631435383f236cc00d8d9f01d21c9c39983532eae160a1a9c7270e6a1cb4305871f24264b9a0fccd9d000a10840fc8d9b022e15b41a985af1b32070c28185168b5f15b400284210036367c030806501d21be497684fb0a2e116c0e288b51b5e20e4180814f1b460e0c8ca8da686a715b4002842108aa006c6cf81b50a2e16bc0e58d9883f307e46da80f1141e36620fcca0f1b3203bc3808da48037019407980ed06a607e44b48d990dfe046c6de8da310de36cc318801b1b3a00144378db30842283c6cd81bb0ada1956ae28920803703cc0fc835312d21bfc6de80ed1b32046c6d1886f1b6618c400d80050c12182c0238a470c2636820fcc0fb0caa001430783530c124f7c72281f90c261bf476f41f981f6183c1a9860927be195472288230236397c0fc8053008602448f88115110a3aec470884911ea17fc70648f580c2018c0748385289523860fc806304220a74a5b488586a6195441180e9180108f60fc806500c6216c42888ef047a4a5c1c7865c8a2f0184032851690df142c3a6c60b0c1a57fa32ac70106a5145e28b814c8b2b5c5c0a54517906a22c422d435381f203ec3a688851cea0244a198e7883d30944131826504be1954733406789024892002c0052ca20014304860d2b6a))) (q (ReplayFast.packedGroup 6 0x10a4ada498d857658a2033c0fb00cd26260e18165022e15b400a953c930330cc6b58b9915de5f546c7497f92fe2c842ec8cc292ff176c4bec5d7161d116e22d83df07ba2d62489c3d7122525ee5da92cc92f31d3c9e0497780465de24b6c05300b214544b649718ea21f6a4b6c96d148a28742ec897892db27dc4b685db12ed25b62eb89f692bb05d40b9878e92b7016402a89578a8e586a4aac023052e58224a7d21b163924a609294952631246e1f883f5077a0dd602f837483e754ec0f9490992121b4c679858d1685242659c8b370b222cea04dd2e101ca038429c809b0db6582a47ac4fb0be22cb42e58b4a9163008c6f1481d854250c4009821088b74f3453a4015903a22c4065801508b522a63098559181d221601d80f7100921be138836729465112433c1bf03c920ae28580e0901b0374373840d2635202e3cb87a128451f7e01e803b1df107e60c281f88f87008cbbc88e68eb70b8416e90e88eaf3e5c7c682db1f5500c6018803503491d560b5816922411c16011872b0e6e44f4bf980388dc32d3458183fd16151a1e0eb93128c33017c19d83768aaf05ac0a6455587ce45e21edc6c507570b3416981fd04590e9e7bb904d05ba41621a8d06d1eee13fc835407b8d6a19ac974407980460154945405d81e213fc067404987022262023d13f1ea2132489d40458e8e4becb49402380f2008c02e8989139201143708554808b26ac1d38049008a011c1b783cb287623ea024c023008e012403d944313f101f647d923522c101ee35a89f880f3008c19b86e10ea901de7c282dd20ad010e35184f2804726441a88a1100f601e437083ab00ba01dc011807d074e1ec43a4898914061a1c325804313f20f6c4f3824913fe26ac3b1804500920cbc1c7880d046e434c2ab8fd88087280c343864b00f601f430886730e0a272437e86f30086260445486188087010c02392b08e0b1dec3ad46878eae27e43e1805d004601ec343870513fd1a1e02e8989004601ec31782490d0d1f0e02e8989004601ec3bd824913fe1a1e4d5838f0d0d1d6e354805d131232ec9cf4757808e0124af243a7874e2822382c24725351b861a889568d0f08dc85443a78fd60e9a263c1330b2640021d3c35114210dee3da868686a30dec50484c70dc201e40228043008e01ec1a883cb053e0a8c38287ef1df626441d583491e490d463ab89f90dc20d444c8820d137e011c0218f27008a3f4403c807712ba07d40d4904486a31b843ab89f90d5a1adc1d3827f0da201e403b8043009201ec03e870507ce1f544ae89c908021f7c4f384a706a24aa2263c6e1098e0f2c3ad87570e0a1fbc3e1829d00ba01e4022804700f659b44fc83ab041a42b41a48fce8f87131c1e5875b0e0a2642385c3312805131e1bd8a090e160e9c370827f0da21ecc35b8757053a01740218047009259b44c889f90d5a083441590af1e4642c425387d5098e4aa2385c3a70dc21b443ad870507ce2724bf089aa8dc30dec3858a090d6e1f0c37089808f870e9c385837b0f862824382899114060cc43b09403079e25723e1c37b0fde2822385c37b0e1628223adc37b14111c2e38589810fde0fa41e5875a8f1b16dc0d2475b939226441d3833128061d84501470b87960e9c36883eb07ce25fc141948b12f91c163f796f88cf7100433d46e195620a344e446858daa467233dc28318c9154e1ea870486f70dec48443db8d6a0f6a1bdc9ab00ba0dec4c443db808e0124b6943a780ba26221bdc3a7242225243fc932106f6277402486250e8e010c25a86b909e61c043e1939d11ea0f2cb6f437b87b60dec4c643dba4221db42a983db1405154e90889490ff2012431294670d5227e21edc94b11f21d1c1c792f4874f0e9c3b6874700ba26244f68991080e0cbc33d43a7874e017c3b6874700ba011402389891392101cb9d917912920f2cbc343a786660ff43b687470cf627b21bdc38914050d560ae81dc80bb4a8c02e805f121221bc0218049130226ac1bd835514121ac41d389c90f7e0cdc1ed8971032e27b44f285e3195227821edc4090bce17b490589ed13d2602c4ff43a78eda253a1bdc74b0e8e27e43ab8a0886a3010c024843d015a269202ec05d0092264495183510c4a27e21a8c35114120d563f7805c86a326041068601121221bc1ed92b3127e24f449b929910ee458c4d5874f0f661db4197880b0aae0d5202ec86f00ba280c39e868506a20dec4d9838913a625ec4cb916b07b608341c7832f26910dee1a8805d0d0a21bc501837b074e26a414093b1127e1b842a989ae8dc34a6430087b32672281c97f8ebf136a192c4dd93a31361154e021804919521e344d843a786f60d44342886f00ba280c0218049052625ec4c7916b041a24fc3859299135e480c4dd860b0dc2412c65489b70bc626c21bdc68500ba01e403b807b00fa0dec4aa837b12f6017434283df140621bc1c4895a86f721bc3d9805d14061d841a8860107121cf4959893f127a4a642a9837b123a14ec29e83a712f627543ad89d10f1b175c511475b8086012465489cf268e4bfc64643a780ba280c437876106a218043d98685074e26421bdca03071a0d4402e886f256624f4466893f25321ecc3b086850c020e9c358873d0086012438b832d06f61d6c43386cf132a32a4a3d89928aa7280c1a8805d10de4acc49e88f90f66) (q (ReplayFast.packedGroup 6 0x2ed45e741b38d7206ca6ffc75322ed378636295a905a1304e3dc87bd1bc2304c2e18e329bdf174c2e48ada98271ef43dc85c31bdd2f8e6098be29be705fc2d54def8bf23b724dec631070626f26f0cdef1bc21ef43dd869f0d2a17d42f88dff031237ca6ffc7bd0f72170c7724df3a3b616926f7cded239a1ee43dd87f11bde37b43978725227a378434f86950d1a37cc381857f0cce2ad48e7935f0f7a1ee42df85f51dc937ce3dd86950d1a1ee43f887a70e0537c6a5487029bdf1a7c34a8519020207d46f6c72f0e4a05ec0c48582993f173c64f4de38b96175c6764de19dba1ee492a4ddf8d161a6c27940b181ee1fdc40388171022565c29080b086c3017c1b087389bb30aecb644dd5809e012c7b94dc59b8a43bc6e6c25b2175371612e8261216536d66da8dc504c6095486c4dc59b6a432412c90f09b6b095c1328261219d146e0fd91ca88c315aca6e851b08c136ce1798db184d2091a2c2c77f0b0936be9ec8a7480270b7400949898a0626226d3cafd17fe078453a4da3a30e4b126cec6e31ac1366e54e85c9153d2b262e68ac89b332a0c3f587ef1b32486c5534d99866e2a42580c1a5160200e26cac35b027d363e4f091ee9b0352843718727240922c60c3810f1161154e1408552975b45fc0f8833307fa2eb21aec05f06b935ee08f93b89af31204ac542b5856a35c60fe82289adf1b4c2cd4d6d82e205d40bb8fc09ad7026404f830a9ad300f4a0d4d3f89d2504a63ac10b0936568a632c56b2c72146cab8499f8c42267c214873898bb045cab84c1f8312169260cc05f26952e4e019802d05352e36300820d2d592d8e3a5874f14f5080e101824a82932d8c0a48b8c972305bc0b98fb295972b2c2ef8ad497172e442e685d317152e465c985c917212d1e081808a8bc32cf45a38b4d1aee17846c04c1780ae09b4045400f801e5ebc22941ff83fe08ba609cc170b9a174c6094c179832177c60a4be39852307c2e48c16968f2f8c6b68b4697c7179c9474bb997723c6483a81af1f892ee662e81ab18c91b862038a7087f71b8420183fa96970a945a2c61316e50dee1e9837a87f70fec63a4b3d967a176c2ea85cf1ae12cf659e8b4b0b922d1259ec5d30b9a2cf21fdc3fb19392eae5d58c9d18ea0fe45f14bab97562ee42038c36975710041fe8baa96571db41c34b298bb2175469f47ad8d662cd45a685d116891acea7185db0bae174c59445f1a4ea1aca010c5f10b9a176c595401f803e00840d2475981125782359c7ad0eb236021bdc2810d660dea6acc61309164fda6aac2ff25c21a926a8cb3306e134f636c94c29a771d241e885608e170f3c3854d398b6e067a62ecc5d1fdd34d619c822a9a4308143524cfd8a8e272265dc28308020eca558c4bf1561325e1b5805f010a09c41b48372992b01fc1d04c7b8d9a5e4263cc74125e931967e281ad1e0531861c787670f1d30960d78f168cc746f43319192982309cc13c8374981f189467f4c038ba617346b746638cc656f2600c36304512f96144980897b713842254bd582160ad45e9c0952bad2eee01d80f52449166e0b5859b250a155a5dad29318f62e82439c6090ea61ce22cac03d02da03e43fb401384aa21cc40d80c90022004c2ca4bb38a02033a5d2c4bb22de2ba4bde4b99892a142cb074b538fda33ca5a1c7b90daa1adc3524b3b8a66543a59cc63d232524363da890c966f12cc2184b23807600fc020803d1fae3bec2748fd2960719ac9bc4afb81260672579c27107412b9e090969c8007004400180f126da032a55fc24d049e022401b84748047008c7274abb80465bb255ac02325212ace0118f2a9563008c5dd4a9980462d4a526c023235d232e01188ca925f008c4974a4b804633f2524c0232715291e011975e93e7008c4f94a4580464602521c0232e092906011969a89d7008c2754a39804659ca519c0232c9928be01196069453008cb094a27804658220d1c023034523a601188e89273008c49c4a238046462250ec02329c9285e011917a9423008c9f64a0980464ea2501c02325c52496011892493ff008c91949f980464b924f6c02323e527a6011925a9233008c48c433f80460cfa4f3c0232419279601191fa93c3008c8fc49dd804646c24edc023234d00e601180388117008c04549d98f7e1ef40d049d7a3260c224eac16927120c724e9c2d3051e0a340ce49d18dae5cfa4e7c0a1098527263dd97b29387008c250923a829705a40a5422381121384ab1822308a5270624691c4866b1b5419a44cb8e96132a033c05100cd07ce0c381f2903b096c40e401d84be00724dfcab5000926ee19b9372937300fc94e46ab8d565c9a4dbc8bb192d163e02f858e92ab027c4aa49b58e5e07e24d9c7bf26590d4e2058352901f128c40741ed82f607b22f8c7dd0be114be258852e91c70fe4471413582ca04d2415c1051055155602f8554801b0a9400649b18a925fca3fdc0eb0ff526be02f93549357017c9a1437180be0dc21bbc05f06ed0dce02f83728ebb017c3ae46f983961be230fc05f0c3d26a635c93ca934b017caae485d890a21724d1c05f2cf12686083961e933b017c8c5499b80be5fe2491c7491245266634797b6932f1ad4bcf499580824c7a4c9c05f2909264602f9470931f008c252827724b5219eab485f924c6219a35ec36d0d7904d608b81348853) (ReplayFast.packedGroup 6 0x3dbe25997c487231b641c84c0184e23002494c1d5125126d639489b4936312e44d84925878624926a6c0f31a99291e3bf8a4691d31efc47449f380be27ca64fd6bd038206ec81c4b3196623c3a517c1bb037e3dba21fc5151f7e146402c8a2e87ff2cb40108c9e86a710fc1a983ff19253c2674b8e311bea3c247254e51812a39421d2c5a107493e467c8905ca09b0774b47812500713af667b8cb90bc6338a0ffcebd03fd3d7e0288f5ea0871e9cae449b799e626dc6b2431781de033c93c8316a07b18fc55f4e8b8f720fa47454fbf8a2a19449534e8b9f7e0692744ce8b1d1140963df938ca03b1efc80e4a5794ae105a80ec3bd15761ce2572cf190542411a56dcde315c92b5656a8adb1582173455b4adb8b96175c56d4ae58cea330a56acae51572178c56a501b87020dfc80e5015812657d41f481a49ca339448cb4d879806361a807c6a3040e279a6f7c2c5234602041154ad3a80e0854ac6955f096253da565c60d0c161a6c3499328826f05b409b4ac995922b946f78ad295932b2c6f78ac8a00b05cc0b39028a00736641b94ff9a83a093c19c83709fd756041a08205059d3f9e1e1841e9fc358a476e4dbb835236ea7efce511d313f5e69a82309fab00bc100892c9fa7041498c4fd1823e06927d8cfb1229d3f3e1f883ef058a0dd27abcf57214d3dc67b890149f9b3f340c583729f9b0dcc98a83769af313f46bc4fb18a063ec27e5c275181535c61e983d716f12dae6b886a496d3540c60d44a996e62d9c5b48b6b16da12a45b84fc7867a00e27dfc131284507fe0ff95dc9f2708041234e518d8e0adc3524e3b9ca238ea7c6cbe5283a0b4252ad10314aa03bc7d84f5381de004a52fc25721c5295ea658341040a0c2252acf932205293e03a80710b551d6e13092268eaf1d6c3ab8f5321fd23864708a4f0d62297a470ca5d14ae29544708a5e9e2b050cabc802d232e3dca573c9ab15cd3b1eb2f92b9033e279c7634efd9e2a3e3477e81ad1fbd3c5682d8f15035e3efa7dec4bb096216fa7ddcbf317f22f9c1428c049f731afc3139709056a13627b8c1bf03763dc27cbd67123ed3e4e81e911f21d63ec4715c1691c553e360d481ab1e613c4e3f48f1307e1010e34880429f0b464c10183749eaf400c0d48f569e173e148314e739e1639ca7afc04d20753b5e76b8f5e9f0b3cdc0d48fe089df1a2c34d84ee9ee71a2c34d84f69a6b0dcc69a836e9ec70eec1f84f5385c643327a5d45919a13cce3dd94232dde10440cf4ccd94520dca237c46f19993cae03a80710b493c9e1b9836f0e6a0b22792cd07199e32b45038cfa9c570e0c0094e17952229c453a89231551319e3058e1d1c5637ec70b867d0ada0e0c63346178c2e2c72791c49d2c393a3e19c83748583062cb4c8a30855f0b041574e899d123a3c856825f21e13c6e7e381af1e353c865288b0707ae2c7a785cf0b1e9606a47fc4f05835606b47824f17811250f2789cf130d260eec43c4f138f764e32784c34b1b4d3c1e13b8b4693e32a9c4f88a7482473c4c0d48fba816b02d4091475b8eb61d5a781c3cf07ba324277dc36d05a13be613482029def1a2c34e82d49de7508c1dd97d885870ac416186a49ddf1a2c34e82d29dcf1a3c9b24edf8d125f2276ecedf1dba3f2a76fd6c7035a06ac7844edda2b63c7a76cc41103b939ce83f8fcd035e3c8272dce5b1ce50b1e15982c68dcb510437295049daf06a477b4ed1ab1e0772766cecd16ed3b3e0fe822e9d9b2d7490d8b6483ff07fcac088729d934084883838521a10b2616495da86931a3cb8c434786923ef47e083471f852fd60bf958e80fb2fcc5f38c07180a2e7403e8bf4834f00bc0d34e8dab62507c7464e659cca3b22739ce731f6605a47e04ecb88ee4eda744ce8f1d11399607c8e649d93399407e80f51e3539f601e803f00763bea735d05d038a401271cc515092e3aea6d2d6f32cfe2dca5a5c005059a36947358e7d169638e2763c0990a313b167629113206a0e0c8724ec59d8a40941bf901a9d8b0e041c290d49d830e041c290d6834f00cc0d34e5d9cba3dfa75fc4751d7b18349524e85809a3a1275dc6e31d73146428a84b908ed394607c8e509d47510474dc6e5260d38ee71d8e509cb705b472d4e3b81fa38ea749c09910553a3e131825b04c23a2c85e4e899d163a220ffc1ff045e3a3630787389d170944a648db49d13097413290b49d0b013c0258f62869b015c134808a86930d341a4834b208902be13280ae926b35b449a4e818bf63c1a73bd3810c3139d604795689ce705bc0b68165200d2d1e0298b469ce303a4730805301150e5e1c183969ccb399407980fb1e65399678a80f720bd39867308e651cdb03dc0788eec9ccb3c6c0758f7e9cc303cc07d80ed1de5397e10c83749cbb070c8074e5b82e6059c7da4e57882607725ebc63117ad395602980ff011539469e892d71f25393e137827506e9392619c833b145229042184b9182d22e42722c7bb0dba18e45194e4196de17245b64c2f82da30ba71dc0ef1efd38de270956a9c5b0164249808a9c531dfc8c94e2782da078a707c0571c1d38961508b72968b0a845a24e1382fa563a707ca29007207ec1bb4c2f82e2059480840cb8196205c6174e0d82ce05d47dc437d81de03d477740af89220df2004d25d001202ba705c1d70b4d382621280389c0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e026beca5d1afa23c40cb897e9afb35f48594d5984be35626becd7d14ba29341458be326fa42f62eb85d3196935f652e8d7d217312ec4bf4d7dace216ec0968d7d1b0f027c14580389afb2f8c4bf4c03823e5f4a5f1c7bd243d2e2e10d836a967b33d45b883df1541297693690b31afa297460185f1167a1efc56483dd07be2f8c5c5828d0d76063cb57821b149135f652e87bf0be25e3c4724a5da4da2974601cc031afa17246c34a5da4da29746428c870bbe324a52eca5d216744dc2fb907c94bb0f5c55583d7153e0f5c2ef8a9c94b73224c098cf494b3296452e864d14b51a06082868096ab1bb45aa50958d76483a54aca9515dd424e02f854721293f76ae0837489f3424c27c96ee9f7f14dc0894e5f8672397a091c12320253b5e76b8f829e475634049904c929f2bfc4a78b0687132a44553838915053c26b748c87188e0e246744de39e5e3f740d4905496b70d2c1508b5a952b2a545634dcd8dda5aaa54aca95050a2a3a696d6e91a0b33fc68285cd188d341690d89fa99ff1734674409b820a026a629c2611b99303ea278b558dea1a925a7d31718c12cd625284a10e052c9e14083b495ef1204243914492fb1b6428e497b92f6418c07a8f1e92f703e40798f3684830c1436d824504824c1a4b6c1852efd1f0e32693268bcf31041c78bf6874b1fbc1d287330ef244f42cf83a50b421e0c3e185e712ee1e9c3d5897c8bcf0e9457b87ed075e25b42f38ce28f87167c1d286930d3a1cd4345871f0b42170c3e185c692db0e9434d873312da25ec2dd49bd83de3c224bdc96d12b6171c1d2896d0b3e1a4c34e87350d161c7c2d087c38f4e1f0c1f883ef12f61c0c272853705a20884045496d937a1fb44b649bd8b860e9430587a70f563ba474b8af700aa015c02c8e111cc626f476a4af7874a1e0c2cf85a10b861e9c3d58abb12fb3ba474b82650d261a2c1f883ef12f60a741a187031cf2586471881732712591a4b6c3a5075e17345a747c38ef2256c3e145e580a6016428a43a58fde25f42f285a10ef2167c1d285471356256c19483f4874b1fb42e1897d0f7e1de40fc8af70bca16842cf879f0e0252a41d2896d06520fd419b8e4f168e3efc5178020874b1efc1d24af792fa1efc2f285a10ef2167c0fc94a915ee0fd41938329168e015485a4af78b421de42cf89ab066e393c2b98b4721692b9636b976a92fb1fb43f7897c93f71734643497d8bca16842cf83cb15ee0fc4190897c864b0c8c192808a92fb0ae4194807b141a27344c592b513f525ee1f88329864e0ca404545e58fda179466485e512f6334c2ed8b108bcb1fbc2f2440b8812102c5d046ab95ca41722afc5470abd179635585e512f633dc58b8b272f5225f2593c97b0d562c5c67b90b112fb17bc65c46ab8d5617944bd85db164e5ea44be46ab8bca0f2c6858747166a32c4bd486aa966b25ec593d0b112fd1aae66186af0a421f1449f88b90d562c9cb0145e592f6179459a8ce3169f176c58a4b3592f617944d4c5cd0bcd179666983cb0fde33b42c5853f135236345a687470bca352c8588d2c9353173c4d44b278866303a4d4c53f0b162d543a3939d127a23342ad85cb1351179e2f38b1695ef162c85949a988662cd431290b1169e132c593497b9352065c57b897b2fd130363a48c0c92f71fbc57b89a918a633fc6828c491972329c67a91e70e8e25ec5e24d0593522bdc6298cff0cea479c68287470b9a3294623897b178534162e68cea99ff42c433a4c5389f62bdc2eb8ebc95ef334c3f792d11bc626a42c58af70d760f9466186d9246e42c48d98f230c4a314c6768c091962341467f832f0a7e1dc46894af78ef2167c1e583f5135642e4999862515ed42ee36c96d50a252bde5558d0b19da32c4b9c8af6a17342c46614de39bc633da85ac3bb03b942c63d38d8b8d725e2a696cd2d0d5e1f1449e88cd0ab610cc21e86251b1533461ce808a93531fbc85a83cb07de0fc458189a919a2320c66587450ac2310a4d4c3f107de017c85a877913521ef42a388e7227a0ce45588a4d148a59842e390b72162175c67a8aa1191225145e250b788d60e42858cc41177a33c464049a987de0fc458183cb0b8642c467a8ce319de1d1c35492b32e723af4022893f194e1b6425392990a5a26a2858d0b1216b162c3f790b3992628543bc83cb07de0fc46858b0319fe4acc49b917f21661ef42a38ab118a6598447d8bcea16724f44668cd31a161d1c67b85c319da14fcb9c85cb0ab632c46618433036542c61e585cd19d6321c3a38561188d2056170881495ef4ecc9598b728e2f157438b8af6a15f1aa45b950ad805e5cba576caed19ed41de83b84f4904711ac01c46458c8a208a83bc4b320ed42a634b86890b8613d217bc2ed05ee1a92517ca2f2d79429e8ba87faa143120432a50959c923a0a849c68d0d3e13ca83fccf311763462702cbb52d6e3812835c42108fe117a82fc8ab08bd416e3ea85c6958320fc9b74ab989624eda529ca531582176c55c4b2d824a4ee247accf311763322010c8f5165a008459a486781f6219a6a6c16d1a9927062fd89c0a0af5aecb604ff9a6ba3fe249ac16d12692ca62ed8b288f1b02843c64b3b8db22cea5d9c0f11765094e129940e9b3b0594a2a44b989723672706c16d1c192f7e35b8bde9cdb03ec7364bdb89362f6a5a1c60b1685) (ReplayFast.packedGroup 6 0x19ee642870b17810ed62e984bb184e1ef40cb8a1d19be2fec6518c8522b61d2435783310cf60ed45e082812cc22db261cc5670ada40c260ec7ef1839309e029805912f9307660482a71a1633849b8893d119a25e46694b2b9656342a5fccbf9199e0e3c6214c0d9fda41c40d48f3e97d734a4391975a97c33ce4b259066972f073c28c4b87aa623b725c1c3bb258d2e0636c955f2582025a486c6030d9a2432500cbfd188e0e3c674480d98722802191c40d2cfa479c40683f5064645749824b678db24b042f492052abd2cae1ee8c0893071abc5b348dfa78a4ed49d38b8090bf4ed49b88c1c8e2b34340568b828e27311c3898cc6899f486c621437b89560dec1e984ce8e270a1467447078e2632b2267c707099d1c4e64d8ca0801f5aa4007470d85025b8415445b182fa5192267c7130e1a1c5426785b08ee7422c12283488ed73d2c683474ba26215a48164545926e237c49e87b10a8a5baa39dc42b139d0d26190924321165984ac6919306911c662b48567207517a665491b507210a9e15387ed11e910062008cba8bbf2874bc242a7854e2a8202dd0050c4a111c01c40238046063c20694cd296a016c4f042a7a4da065c36182a6899f1edc26745418d724b042a08390854f32242f48d751b1a1dac6b1932318e60ff419985df0f7a4644a018bad0e3259145f0885f0e761d3c3a586db184e3624304807b0cd62c0c1048b972fc20a048b986cf22ce0a9c8308d491a560c4485e45e999ee0f5c3b98beb136e17a48d187472342317c6af8b030d962e1a2f4c9b700be17a41eb92ad0cce1ddc11987af15da0e34624833313062caa5f5c5e907ae2bb4606856117d619b28d1c56118912e1ebf08b86981b1d1c60651a18e8e1d146ae46658eee1d4c332491d8d760c8414486e505a1231639e949b2769109e14984268f97134c5aa47738f96168a330c77306662472295c48f0cc223142954ae78f7e2b9a8cec72b28c9466e1f48d28a32333d41eb8c888f971fb43e5518ba456555a3e5d26d15421fbc0cb8cd719ee33d46648c8907ae1f2c624518987de0fc419c821b06e94606002860917ed45ee20b9648a2d3024c74595f499775cec8b48cbaa2f3105c5dc51758eee092a715c0ef1c55389671290f2a2d7347c92051658f7a1a3c34b84b52d61458e7068c2f1f91377e00284331bbd08c67eb835904613c0601e803b1e01444613082632221349667585c919bd08a613882289a2f1cd4a408376986f30dc68b85931a49456e66f8c8507a22fea8a9c71f0e4e1eba85ecd8b0722502c6544e25911642fc7128f409fa3126c9994dd98d1e1a5c3814d7f821e46526bbc353176a2c826a6c4e5182613b23d2c1bf1a991e6e3d2879b0e71352e76f962c9a3f1a4434c8702993b376415d802f2c8130de2c8858d1a3d2d363cb87a102fa564a1e6d0bd079a33820a5c38102952c2e0498fd08bd71acc6bb8b4d0bd6352a2efcd7f0bbe35d21fdc3fb193a2c2c2048c36a29f1d2419883b4a27712148a8505382d6414a561c5930b222b0a830c10b227658f2829c177200d3e567ca90611f0241bc8088e2b20a5409e0b98167204d4516161955ea2774cf42735105a20a17dc8314f1f9eaa17dc78f510382ea059c81f40b581e602d238ec71d0e4a1eba857c79d0f261ce2844cf3d1e220e0c7964f95a11203e40768f94a11341840778f80819703b40654d7da28217dc84440af82ee02ba696c1692021344e9c294b699cb4cac14d820506e1324e24d84950861318e10c837094b71ac485740958d4a0254995497184d63e4a2d7c69106110e262d7897107121c7c34587db1d62296c55d85e097ef33bc664843d194d25c6a7783888b5f16bc1c445e98ed61db46314389871217a4361c7ef11e90e261c486c3032e25c44fdccd50b9a33824b8c3890d86065c43dc5d3290d1b0e3618ce116422aac0f08cd30b1a428a361c5e90ba62c4c6628a9d03c2428c2c98cdd12e21b14361946916da4abc65143898bd20e2443d89fb192521ee43d86c312e234b243dc87b290e338243dc87b1986533c3f78bf69987173466a4bf78ed635f466185c90f6e33945fe8cc706622fda661c5cd19490e261c48ce11926330c5bd90b307a62aaa661cd290e4221841e6c5d119850e261e6978d00be0e22263cd7d198a164c66e44a9a7b24f6c5ac43cd90f6131c2548c8516da2fec1e690b28953131c2548bf327b242ca254c4c709512fde29e8d128953533c3f7979d0e4235f443084a9226e0f342e88bf6898f34a4a1283898ea254c48818389198a2fec66e84c71539440e6478bf31906131c54843899afa44dc7dd83cf071143c62e48c86a1d73374388c711198935f62c8858d199d29761fe8a828bd329742f481971afa335c67b85ed162d438e67a8aa121730f745ff5005843a01ea59dc29107c117a66be8a5d0f7a335c67b8a5b226e41f480281b50bd215a465c89c1206612ec36c8b3b226a14b45508c3101863b72802ccf719122c5c2018419225535f652e8d7d0332065c3de90cf127242e45aa4755a00a1d548094cd1873e334222dc45b15522de41ec8c069afb35f48598d71a1c635c45b283df1921438e5488a6507aa2aa286cc39f073a433286ad71d06e1434e8c981fd060a0a6a867d0cf0bee17e48a950cfa14617d484f50cd8a6e14d404550c9810e4eea860c1fd04de)) (q (ReplayFast.packedGroup 6 0x55347db8fc1a3b22b6a7dbc1dd01da3ece2e18197082d3ec635c87031c1a1b547d84b6785b62d9a7d8d77f18e1342e8838d0b21e53e3e3df8f8f2cc93eb686d90f305ba3e7a7d1c3052116557a650cca122653e86992941d1fa93e3ea8182c89f0f01642128a449e533ca47ed81a9209d3e0ea0885809ecf1dfc23a4f5d8bf6121c24091429e971efcbb74e1ba11a491470d8e1916a9383635c8dd909e530be7068c2e9e8f330c3c48be091530d1c7e188a920892dee5bd81329e7341d483d90790bea2eaa165c2b705961a9275fc039140655da411c5e510461452508c58100b228425d7c71b0e42160a5d4c3a3144a44625d1c3a317361d5c5d14a938ec22a4a5d1d01b17412e6e87f8fab222e40e471590e8944b3afc5004a218bee4122406cbaf17522e6c4068ba2874305541d0480999e622ec5108a2510113c763bc87210ea61e742bf94c512693c6e2ba92a69e071f4474583ec89fb13f47d84ebf8bce178cb744e2382ae58fc2b9901d2de137ae7c19055202641c4715906289fb13f42808fac985f30bc8b1816b1f6536b60ee81572de124d649a8ebf22aa122c8a34d6d809657b2694cd29213a12248474d29891a121c8484935891a3c0a0b7c9351ada05ba686cdad1c4606a46f5498182ea414a19fcd292011010e02184f307920cfc3958737227923464c086d319a50ec646885f51a1a0ec2786c0e305361442782cc81197e486c620416f82de41ba4eed24f13b905be0b781731f91358e77a8d631f013c0e243848f22993b7ea0e91d523c93afe244849122913af668690f69d0b098cb994cc3998641ea740c7792592493c6304d8d9c0a2ee25bdcb7b0bf217d478e81af1f9136262d0859f0115360601888cf082e413256dcadb1d7935d6026804b1ecd358e0d48f5c96f72dec2fd9132879f2ffc1e78c8897cf2f9c1e78c349ab74c2c579892c9a4334840d581ad1d0104ce0998d2b9e0a3c6a468d10b205e43d44688fa0984b30947e04d299f6e06a47864d218bf6330a686d10d20623e8c71590de9a173e7c8158e2b21b52d9e1708f8682673fcc0998b66998f07ec7ea4c5f8262317a662c26b23ad13e60188475092a473c27c874d8e9a377a661cff503523d1a659c28b1405234671590dc826706a47a240ed86461eec3be8ae50dae1fac3f697ad07de04cc9378a1d01da47f4b2184c1039a075c46893c31dba55f406140ed86461fac099926f143a151c5728c730fda1df4bd683f70dae0e8c1f7974f0f76158c0da8cb30b8e07340eb81d9209624ac13e936b1f2603b46618fba81db3a1472d90671fc63e645f0902121a200f40768ae909d20464490910b221243b441a848704aa4892661cbf90e9e1dac4898cb682670c8c5728c730fda0e8c1f7877d0b86054c7fb910f1f7604cc5fc4cbb8102093240fc81f19e5291e305863928461e44523878d1a4132de647838f186932ce45b93c30b05202624688088bcf179c65f48d18efa160c49588d082a7051c0a293c302a532c63ce84991d7d32862fb85f520f1325646781a51d62009ca11879f142131862c092c90b061264a354c5f851a1b1476f8ee70d49311e8658f8e8233042408c84ec89ab13547ef4c1d8746419a5fec08119290eae36383aa96d751e413986bf16d52e760c585a496f72d9c28f90cf0faa17d483d4b67a13e1f5483c4b59a72644325a7d1210bea447a413c7ab1bd2433a388d0c92c410f360378826876b5b2c8e64323854e0ed45a783230fda3372191c323076a32d4388819707991c461da8710969f0ed467083230bae32d24a2cd5b050a31b21dac2a70ba20ed2267cccf099e320a385d001214606a47aa43b5854e0c8c1da85c9196d0ed619183b5032e15166408cbf19660a1462043cd8b9633521dac7ed06460f341534323876a1fac19143d988225284395975a86470c8c5fd83b5054e0f64191854507ea116c6028c0717ce2d644a2873d0d622fcc1998b268a8b1eec6028c0717ce1d9439e8b4f0e4e1c2c5f983d706664ed42a2893717fa45fc25d88fb2cc22e72385c1970e152d3e5f394a12ec62fcc5ce88e587ae23ec91a93b486470c8c1ec83a307ea116c4728cdd19be31143d893710ece0cbc1c7893d1cfe51fc66248e58646116c1fa83d9054e23944a2c3b5054e10440cb94a1288225143938b670b890c8e1ec832321d60c8c1ec88e5054d25161d1910f0b922802472cf0307de0e8c2d184c70ed644349b88c5f17f1217e2c8867b8e863182191c3b507b20e8c15387bb0822065ca508d81051a510439587270b8a0c8c9a29095079619ec66e8cdf188a2f0466d838f11fe08dc66c90d723d6093233dc67b0b2217243a18ceb188e2d3c42f467b8b9233a21ecc7ed076b0a9c1da83d92dd2330c15383b50ba65ba21ecc67b076a0a9c5c08c1d0b46131c1ec85bd11c90f664a285d319462fec1ec8b6c89534f642548bf2928b2dec6048cb107b30f640568f550faa3d1a33dc945054e328415383b5128a307465d84bb29ee174c33d4cbb832e328260ec3b50fe119ee66e8bfb0ec219ea4a2d6e9076b0ed460e82a7128a32862e98cc2993748ac36c8abb240925162969701032e174c6628bc1190a25143f78cde98bf4cd44bc43b5983a0a9c62f83b51985101e2038c4698bf317c60e4c739e062fcc1eb8c0698bf174c153470b8b922ff21dac7ef0769) (q (ReplayFast.packedGroup 6 0x48a011c0ed0646008c0e581c92fae4b043f88de928561de463085830cce51aa465c3a3144a01ee7f690710356443a011c32301da010c46587bf0fe21de446887ab0f521e849278bfd2bea504c35d8c9b004651bc162968f00f62aec80e8549089e373426a870280472ff4afa828d2826493c04995850046356ca0e8155255a4b22468c32301da23443f887791196024c49683f528de0ef41df83a5058a5a3c49881d524822b6c91b8c9b142e504c65d820692635a3c3bc81dd031a160c07f8ab528d524b619180ed0086063c3df8adb23162e0464d958d15761aec146892d1492075ca5a492d8fe21de40c78093036a2b6c27d86d923162e0464d8ebf0d76599405e89f5200a07ec9ff8a552c5a37ac2fc89c10f4e2fdc8a548d185ae1fc2465c093008603b41918c732de2055c1f787f11d661de464a4815a21e43e47d28f4904c22052337d3252df6093a1edc6ed06a3042c5e942d78ef2054a13dc6ed20c1010e02180ed064606d413d87bd032e16dc1a886d91982309c5d28a1d125a1adc3f787d50d4a0e8ca9883b1082e363432d94d31712072c0e482d70a3225f437d95a525e20f6c7eb84a91a163af45da88d08763287449888ca86a309ec0cb83230a8e010c07681b5125a1fbc3ea83a32a6226dc1a889dd29a62e240e681cb03921c4416b85810b061dfc23a803704960c141d889570cdd27761d1895707550d46076827b125a1fbc0cb89b72a620e8c3e787d50d6e16dc0c887bd00860c8c57494692aae5634a0997d708ae59847f5957d082e239c65081dd0afa255c1a881ab0bf23fa24abd6e90bae179a496c0430b8d234e1d183ab11532804b7485cd111733cca948bfe8cdf19bc5f381af04911e1e2fc803d233d0eae5f08eff07550d461a88f048cdf381479d4347a9a62e240838bb7018509ee02185c084933ed47ec83851fc9010e19182490df609ec021805502aa07540e4811325822ad47e0404380861f541f781970b85010e12486fb04f6377c37486b901da0c8c1a387b923b21fbc31c95310aea063c33783cd1712073416b8043296a38242c0466f874604cc47a85f90756177e50085cd2dd115d619186b91bbe1ee48ec87cf2a6218e43f780ed136e069401896ef02561dfc2ba8b8903960b5c96097588aeb1fbc1d187b91bbe04cc5bd85f91e360e4451283ab984a419a1a3c7f10ce2199c3d3866f0cd60eac90b92c884f713a426d82490dd21ae407683230aea0d1c1e694d31712511c0e4942b2bee1e1caa48baf0bbe3e3c6f691d90fde13b4b77877f04f50d1e19180ed04921ba426d85750d720d1c0ab81d50bfe4b0445487b923b21fbc3e797d909da222c7c7933c91531fc43bc86670f4e170c3de8547032e32c4a4945758faa046c1fa83ef0fe20b2c3d3831b15750d1e26d82490df61ba435c80ed0646177c3dc91d90fde1f3c1d19531111657d450581311f1e0b247d096ef136e105cb2483910aea32845f38ec50bf20d1c7dd488b89d21ae4041808100de2edc276827b0efe3ce4b7745df8fe21de43d382b58c66170a13dc2b512d219ca124c6b901da0c8c13d80571116534c0e681cb039209242ef86ed09a6586486695191bda2d547c993070efe290a2efc1c91bb2347c7d88b4312ad09260e48b8929a6015c6c586b92856139426d95f72a9209242c08d1f0bbe37b43208abe8493534c35c810709ca1c0c36d86d50b8609243ea8cc6911709ec02b8d8b0d7203b4191888b125a055c0aa88b703aa075c7df8fc113ba1de43f788d309ba43346ff82670b861ef40cb8195143a0fbc63994cb0f2239cc5dc8ff10f3e2bb466185f71151234e35c8d1f0e06383492086d523aa01ec469492d864609ec02b892d0fde170c3de8547032e064450e8e3a92af1ae43818e0d0a56255a496c0ed04f6222c6c587f10faa24b426e92f106f20b3426980ed0fe254c43ea832323b21ae41d18a47004612a45128be0948f1bb43e787b900ae3b3c3bf8b43148e3ce61e389f89d9f196c127860f16a924b635c8dd91a3e1c0c7068d4b16861b6ca5c91e911a7093c469824c91171ae427284e91a3e1c0c36d86d5125a1fc42e18dff032e0de41f7888a9c771de42c4858329961e7c78d492d89d21f549788379111732ecac2452b9b161ae426e95f1239d09ee13d81c904f607540eb8305116e362c076852b1f821fbc2e1819707de3632295c27b03ae075445b832302aa055c02a84c509ca13a422b80931a3e24b43f785c3032e0fbc2958bfd1ab514ae3f78c7307de0c8c3bc87831c760c1407681b51b6a3b3c3cf88e72b02381483a9127225a222c2fc852a9d9f24d40b78ca117563ce48e39126925b0c8c6c580ed1f6d09ee496827b039a072c182427b8d7224b436d87030a6a137429b83232d9a362c7d987ef1bfe170c964895b143a412cbc287ab1b123b3c13d4fb38d721b6c38184d309ca362c07683230fe247643ea8a0b004654c42548a2507462f82496c3232d9a362c076892d0a6a3eccb0c92c91f6d3ece49685371b1603b4b248fc10fde3eca7e0c0ed06463ede7e087f0925b0c8cb668d8b01da347c7db94d317123ec4083942b09d257d42c08baf2592024ca63847526d24fec4964fb18d721c0c6c58e0d239e16044ab81890fde3ec27dbc3232d9a1ae43818d8b01da3edc70691cf1f82255e3f8895721513ede1918d8b01da) (ReplayFast.packedGroup 6 0x12ec864477389922d6a386c6b92e8d1b067ae8d288aeb26048138d2d20dd14468db847489b339bc6e58e871cb238ac70344d5832600e2227cb67188d10ae3b093e50f1d0ad63bc82b487db2a4cb7443dbaafa504a1e7c40d052649021d0cd07180e0e3c6284381860a38121bfc5050b0107de0fb8ec920560e0c86d43279fe63d140d490788647175c2e68d42856340dc7d4911521ce38ac87e42a187a61c3210ed0c521fe0a847a840ed9b0a172c6a74013802603b47218323002603b413a83a104922ebc2c086f70dfa1c04377813f07462ff410e87790fde209c2c190e30e5e1ccc2a396ef084e0ac45c383f5216a0c84288927c856358a4a0982bb057e3ee426c8cbd218644e46c8912e84931eac7e5421d874628c40a2c7790fde0ad2076c01306460514a5481c90b020874076854722de59c42c1877f171211d2076c32300260514a5481c9043a1bf45d791850e0203b41248cf31aca22ecbf442498bbe2d3a10ec32300261bf40a294a903922ebc8c2858100b207340e58d1d021a1bdc38086ef01da4da45c494d303ea37b41bf82b1049216dc50e8d3d136e1a94175895704390ac602c818f03262aeca5a84271046290496e86a48493004c37787010dee05140e48323295216045c4810d03ea37b41bf86fd175e461407687f126d215d42e0421d96b22f9c1248ec5035e17d479e4145864603b40a2821d170e0ac41d293c3181a5ba444585cd0bae28048b785e685630c8c0768145043a2e1c0098701219e0ac43f78cf3117654c45fc8c0c85631bdc37e87010dde1fc4a3783ef07ea1de4a3591532d1e065c0c78193236615fc4748583085613c40aa84c308ce0ca210ec1450646004c08494132c8658a415f82b101da54c410e83270f721fbc098960d11950c9e08494132c8658a419387f11b1248ac56d421d802658a415f81450dee1c040768323219e08743f787db136e1c8c5d781d72689087619180ed002654c40b781450e02433cb1482bf0dfa158c0da87f121c61e0c8c29135226e41f478e80fb24c107fe1328a5e828b051400986f70dfa1c043778323070201540ab815503aa08743bc87ef0b861ef42a381970b6e287469e86a505d65b342e384f3239e15fc8c1879f065207fa1c0c14500261bdc37e87010dde0c8c10e87790fde170c2e387bd0a8e16dc6ef85830b1213cc352859f0f3e3e1c21281fd2bb908760a28381278603b43f887d500261c04469819711ea2774b80821d22f10e0607687f10faa051400986fd0e0254c45bd8e7319e63d1c1e7819711a5051600986f70dfa1bbc0768323021258a4a0982b1064e05142e187f12096256c6c49152828b1ee4098814486ff0514306860b0396194423a4145821205121becca717fe2dc44ac8cee86330c84098927c843b2ed4b7441f79d920e041bf901882a7010401f90c6828b0464b5840bb84025d2203dc63f2ced010e35b87b907b5008e916912a8027010c076832300461adc3f7801323b245bc8fe81970d461a5c260819100f60f34a698b8903921c445268153111a1f441f68de12b020874741867280f701ec19180430026008ca9891fd0d36065c8ec87ef0f7203b4b478a4d01762e1c96383ed2dd21dcc5da40bb8646010c009802323fa13040cb91d90fde03b405e89f52afa051203dc0130646010c8fe86970d46065c01191d90d6e03b40e681d903ae105c18492d9149a09140fd807b01762e1a03dc7ef074654c472d84c12ce245bc05e89f5010611d41d18dc500f643bc7f68f9d20e2447c3c3911a80f713f42f3401380461fbc02180ed064601ec0fb83190d6e07240a981cb1a3a534c1d18563036a004c1f6837d2f263fb47ce902921de3cfc49082e1214d0df60e586b70392054c1df92411a3a2e24a6981b517463b7c123824d006e2f7cabd8bf9089e16042388ba880270e8c9218f8d17462e6c7f68f9d205243bc1be90d702ca3b04009431980f6008c3f783a3008603b4a9888a9181907de03d80230d6e1ee402180ed064607340ec81d7170e1f4485a83ed082e04c436d95f305125bbc71482d082a71f6cabd8bae80f7008c35b8043064601ec0838b89285607d40aa8baf0b021f6c0e597d7202a45a496080351ecd01ee01187ef008603b4191807b0fa2054cb4781f707da557c74c90b51c46433c47a41f781261ee40988e8b07d20adc3bf88cf00625bc46d68f2302ae03fcb0696490db63e8c27389c51119054e04987b903b20eec46783ed1e063604098877f0db657cc12589c5010258b426a9412828b433c4db40cf828e051403f95ba80f7008c3f786b7008603b419187db0e36054c1d188a900f5008e02180ed0646008c2a3916f23fa590c0cb819107de033c5c381c90fe21c443bc8dd90f4e160a067c3ef0d361a3cb2185470f7a51a48b2955713ea26647f580830102376436090af0ce61d747414023819e07340fb83ef0396008c1df83f50d760b4476f92430392010c0768323036a1fc46f4875717361de41d292ad0b063a0429d973d101a08e6760901b205107de01181f7019e072c68e81cd008606d46f488151a4d07de639845b02370a34be040cf8046010c19180ed2a623b74a37968f07de2aec0c783bf07ea1aec168829d1706046c78581b50fe225ec56d84fb246e29248c981f71bc60b6c12a831910da21a442b88170472033c1c28ed703aa)))) (q (q (ReplayFast.packedGroup 6 0x5b432244f78d161a4c27b87028fa304540ae464582e6379227bc7a7041d0c7e3d5820f818a0014219820f22a6191418f8953101e1f4427b49538e6a02145d747d18c8a1fbc3e8431f8c8a083c8a980c5000a10cc34d868b12a6420c55d808529ae203c279831e92a7083cb2787d50c8a1f46062800508661a6c34587d110e313cc2e346458c8a083c8a986fb2a8919161079153018a1cd432283732a062b8453c4645841e454c32580c50c8a593c0628005086613bc4b246458e6a18243ea8add12ce170c571899d0c89209612b82551ccd083e4b5820e8faf3854b79969116e51f46a6b954512cd13de277831faa122592107c20f1c62083c062800508661a6c345831f09ee284a18fc20f063e26f42ff9519025e1f4443887d700361ea4002804108661c9c399872d0c12182c307871f1d32254c1388e8d27be0d0ca5e9547100620944bb49538d3a1a2c38082ce8faf1ea43eb8952937f001421987270e661cb4304871f04e20d8c7464977800a3b8c6fa94571c21254e00284330d361a2c27b88c7818a284a3ebc01b0c1e042c2ff87d7169e3a64a099519053a131409788710fa23ba40028041118e200c00e8e4a841f26f400284330c122ba44a987a9137e083c0988976937f1c044de420f8f52254c4de8ae9000a10cc34e86090d16083c1698977913636924a9c7ef12a5258e00286091b5638fc5a28eb692a726f438089bd041e2ba434e868b05a61ea444d80c50e6a0ddc4a9845b0bee3ab24a9c609158a2b7459e89bf1d6d083e2e185c70e022ba406287270e661a74345871f041e0d8c16888191e26065c4bb83af12a648ac2f789629463006c70c80f51b3d284e002860929e9083e34e868b1aae083a4ded545018a2a824b2c0050c122ab4562489b800a10cc345860f04e24e02427c69d0e6a1a2c1bb82cf1b5d1f463e88004904f0dcc5b4480d95c21cd41b98a74841b3bdc00284330d361a2c27986091d5238fc5578a77041a299a1f1c62312c905de0bb884f1c5d0e56028804b1b9d0c7e1f1889a818b203406283950e6a182430787ab2952209c1b8831f1dde2952413c0c51027004c0f7480d872a0e946d180c48ca328742e2431f818a50ac1ca40c5863e03120d5c3a50b490316062865111522ba47588e31035637d2328c395018a12841d28651173a209c085873525de0dd400989bc8ca31f542e180c50fda0e543d383a51746171a322c97707dd10fea19880d0122457a062c0c5063f560c1ca40c596b60e5439386930e661cd4396860b0c1e183438f831f002603141d2913d0b3e22a41b98cd10bfe52f407f843f0c89031618f8b5b072a0014219869b0d16182c3069239054e1944454882709e61eac3ea85c5143a015402b8c670bf20312328c31f00260e5439a86090c1e024c3d583731bde0dd218fc00508662d6c40983950f06010439387330d3a1a2c305860d15960e9489e859f0b4222a42ff80610b1211d4328821501fe557c72a82d9063e0a74128909b2b0a2d641388a3115be50fc50991d295970e5456586b30fda0eba5adc7a7072911ee1628b32872b11ec1ca80cd072a1c9c38f8b5b0f5e50dc086968296b70e5423d800508661c9c34d87330d161ea40f7801316b613cc618858317be0a9a59fc7350c12183c59f4bdf97a63b8c2fa8eda97a71cd4304860f0b8e2cfe09887d51aa10e5623d8b5b141e2f4c8a9964f000a10cc393869b0e661a2caa284f30ca24efc2bf82a702b6188c59f8d371a460e54a4881bb1b812f4e4b5847a96b72d6c23d4baf84e60dc40a34aed95da38ba23dc7270d261ccc39a847b175e454c0f78013039207340e58c110b0621e44078651079a28742f84baf88f62ea6349868b286e043c086968096cf07343f3447b800a1c9c399847b104e3b8c2ff85831bea38c470885590bee15a46a9447b8e4e1c7c23d88a916ce1f542e186fb0f5e2ea418d9519143a4c4a5d4c47b11522d9c3ea85c30df6171c3f68ba3875e1c046c586b3054e287450cc5d30bae28625b3c47b11520014219869b0d1613cc82d447b8e4e1ccc305860d037a17fcaa28583054e115cad9847b0ca20854aaf86930d165fd222bc7330e4e17fc2c19545000a10cc349869b0c1234c42898623280e35cc51a8d531a6e10dc22b8395022a37446e78dbf18ca374a09cc559027106f60de8131002d05de0bb81751c39007642588a300392d6e55d94d696b3013c0268dfc969f0b146004aed9b6e06b475640958592025255fc12515f50e9ea958cf280ef01dc83280af20b101de6da928100ee02bc1d34abb804e01c40a0478182161394061463b8c761e02549cf59035e3bb230ec1a10c3a470a52fd7950e6a18243078375058a2956a69822a948f01d40398bb6946328c470e81691bf528c60b381731c01289636d930693bb50747478246938b0a4419549c1906a155a4dbcb1d0da62c4217dc2fb197d2606027804b1baa3e242fd8f8a92b31ad48de49578ce6347a498c05f233924b634c86a10d22300a469d32b1d1e0a6a468c4dd0b8d232e398812b2fb1230657e8b1d071e2bfa454d5591b3e38840d78dda90db4adc0f08af9163a2c6c58c88ff15fd21a63df84270dee1a92413d4ed1c6114a6240845d118214a2016c02f004a00b41478a4880874f9c02148238dde0aba40ac58d18d1203627294e88fa311fc2448ed28f0f) (q (ReplayFast.packedGroup 6 0xb4c30486b31696258c14f8b7316e2001461685f72de90076006869d0d1606f4169801d0012031400286930c12183c3f88703041608341049555045e46f41a1820f15da283c2448dc300ed083634e868b05a6031439386930c12182c3598b4b12c60a7c6b88b3d14ca48542c3886c837b0314004801d000a10cc39387330e5a1824307871f0fe206f41b6822f2a4e3a320dec7270d261f9c006868b0d3a0b447b1401d84920036a6b80098012003400e81bd0262520439a8e4309ee0dd41068ae110260a8a0dec1312c51007600481ef143a170a006c0090c1208340de8131001a00741d78b4b12c60a7c39a81310549003634581310d26005c00641bd841a002434e86090d1606f41698273075e2d2c4b1829f0e6a0a961d78377102611ea139c1bd04931bec16241bd8d261a2c0de87030012041c106869d0e6a1dcc1b995032b09083600480c50e4e1a4c9b48b6703dd007627b8008801b13dc381400980120034106801d115209cc09894811a2e092457082a3818a18243058a7b14fa29fc53082a30c9a0a92124c1311a2e520406286090c161c041249545074e308440f42738012003438082c4803b00743ea83e2841b031400284330e4e1a4c34d87330c165a9437f96952a8a377c24c8cf31176357c83f857f0a2652646a984591a65018609880c50e4e203200ec0090e0204c4162800d801258a400486090c1e4f7c006873506ee04c41068ae10fae0024304860f27be003439a8377037a1bf4190820d15c22134305869d1276031400284330cae0a74020801315be245c2ff8da7172213140308b591c6a385400e8802801b002408486090c1e4f7c06287270e6a0afc3ea87f107ea0fc41ba93952019002600280410d3a18243458273072a115c16988a914620ebc3598b4b12c60a7c5b9800d091607a43098da11bba0c740b6886b0012547a006c29f000a39346fc8dbd27ba096c006816d1ad210ec9d6447b8c122dcc062860b14c229ac534864d27b9115e13986930d1606f438143958faa031439387f12f5a3d8c407827308ae26fc104829d04421f5434586930e0606f42e385c31b1614dc8668a1d25da1d340b1820f072a28c434586930e06001402084330d361a7423d90731c3511ee06288f50c12182c95b81e116222c7458d85431631115e3ea868b0d2609cc38181bd0d3a0b441f1c0c50e4e1fc41f883bb2f5909ce23d86fb0c121a7439a868b0c1e09cc16988a91bbe2ccc1bb85c707c6306a139c0c50df61c9c39986090c1621241398673094a1264aa2857f054e115a424c47b104e1a74ac2447b8faa1bec23d82c4904f0314b2e447b904e1824307847a904f1cd49eb8375101f031439387d5101b1fc4a3797ac8faf0314304860b150229fc53d8a7d14e623fc1908a6e854b39341528dbc82ef044425081a280ef05dc5188005008210cc5768a0f15be02bc03b89151d6d031e09880c50c12182c0678b3f030655d404180c68f871294a6a4773818a18243059437010655d227bc0c509ed1ace34e868b059e001421986090fad1946b0c8702875f1cd4304860f075e08ba1f1c13107c513de5c494d3176d0f8e06287350c12183c59983772a250ebe44d8372863f0314aa9420f818a18243058aa515522a8c3e18aa6841b0e8c062c0c5041a01bc962820e86370f5442440c5841a0c6c02c8055018a0f8a106c20f063e5864106431f863e593c106431f841e5acc106c3af041e52a418f83af041e1eac062869d0e6a1824345860f285607bca6982d304560dc410693c309ed0ebe1d787ef041e19448a9831f018a0014219869b0e6a1a2c35984f32a82209a359c645041d19465d4820e89ef0c7c10780c50d3a1cd40e683c9109d0c7e10784f72c320c7a27bc31f09ee083c349868b1be1191632881ee89ef1e9c18fc20f0e4e1c7c18f810f09ee50dc3d744f7841e0c7c45894d3101d0c7e18f87270e3e13dc3d78e43041d13de37e831f8d160c7c21fc6930e050c7e0028433087e0c7c10787a90c8a550427b464594be13de6ef8bd2863f1ea41079503063e3474002843309de13dc34e868b05a2001421984ef1cf23a5c7258edb1b721dcc6fa44f7afae083a18fc7270e661c7c3ea83ef203a07ba151c0051c7e184c75b420f841e560c15142c59bbe171a151c31f05460b140628c7d10190a8e162820f000a10cc39a88c7054613bc7b984a102160c7c27b837306e20614b1544f78c12183c27b864517d208ba322c2a3000a10cc4638f7309ee083c0c284ef02160b1434587270d3a1cb41678f1489ef0a8c71882a3041e001421986090c1e13dc117829d063e1c7c3d38e89018a191400280410c12257c5518a9b0876549227bc0c5058a0c7c60d42a3858a083c39a831f0546560c1b942a3918e13dc27282c50d3a1a2c169820f0f4e183c304822f1696258c3f7845a853f0a7c1518da0858b0b14305860d041e0e9491c80c5000a01047188ed50036014423f87ab0f4e3a5c774826502e6489c0da93610376384221fc4ef118d0ebe0628005086613bc50942c5858a560c10742c590e21c041078871087e1fb41d287d5058a03141d78ac9000a10cc79585c7143a32a435942c5858a005a21fc871063e1cd41ba87d5041e0e9425086930d3a1a2c30583f5087e0b42438c31f0e6a13dc63e83750faa0014219869b0d160fd415f88708c8b) (ReplayFast.packedGroup 6 0x3c427f8014933b1cf4a4e49838d62260a4cac6d91d7121ce99988729327017cb35446f88de3402210c6bb084126167dd83d1186925de4f38d610071259e368800c92cb1ac43578b7e92c72ec45d082851795257ea5d837292a71de450185fe92772d8c5418a7514ca2a8c3b6832f17191c1e3838c7e841b08345774933a10626ba498c0992c2924b62db91f7139d1d2e61c874a8e8b1d1c3a28d6689db109c2764303a5120c0c3a6431d863a2ee2021c10525d900160028042805b00140164781800a1e021a8c00506a1232e00288ca924b00144964917800a24c23e5c0050f95208e002882290d300144344915800a2daa479c0051e9523c60028f1a91cf00147864119800a0462165c005059509ee002827a8b6300142d848c7800a2b9a1a4c005069122a60028d4c84630014118479b800a1e6a44dc00516990d86002836090e3001459d43e1800a0f82436c0051a2521ae00290ae909f00145c542c3800a0b0a426c00520c121260028b54906700145f14827800a4252412c0052959207e0029144812b001404a4813800a5f4a17bc00505ed203e0028c0e901b0014728480b800a4092157c005055d2026002977690070014a3247d7800a3cca3e1c0051de50b2600282c8858f00141634799800a5bba3c8c0051c891dce0028d8e86bb00141ae474d800a355239cc00519f91cd600297d88e6700144cf472d800a325a393c00517a91c7e002880a8e270014adf46f1800a26ca370c00529990af600282bc8137001404d46c1800a2722359c005136907e600281f88187001406146a5800a581234ec00511cd0dae002836a8d3700143c84693800a2922345c0052b1119f600291f48cdf0014bc24639800a18e232bc00523511946002945e8c8b00148404623800a412a309c0052cc1183e00288f08c1b0014b37460b800a5832304c005134117fe00289aa8b330014a9742f9800a0be22a9c00528450da600283688a230014ae64359800a0d6227bc0052ae513be00290a489db001437844e7800a530226ac00528c511ee002899288c30014a304459800a1e6222bc00509d910fe00284e6887700144924435800a45f2090c0050241108e00291ee884300148d94415800a24ca203c0050d490f8e002873887bb0f5c64743af8dc22a0a1d3c713190d0bee17d8c40872f108422f4395838a401a1bec6db0e7d0d1e2038bc2867b23ccaf5431f807a50fa18ec1c5067d07a60f48bb886175b74841808708950b464ee8648858b2a9c548921b1505035e24880d6854b52d426a429f8d760a7a151c6b50e050a7e8b889d1076d09ce57a83df163d09265b683df19bd08fe12a825b215508be35d828906423bec9cd420fad8606fc0dd8f6c841b0304547420b89765c92005c00b217d07b61368f8483d307040e38a931ef106f65538a9b15060a1454841b38976066c19e8704826300142da9024825f295c18540cf963e0f7457e40c78a3e1b02062cdb10cdd02c61e8914e80ef5f344d1400982d20022030c04b0161015e19b8ab280371cdc724400b807e3562001c00b0005005e2418460801b1ac42a9400984ae0e5a002c00d000a1a4c345800929521942004c005001a209c9624005801200340028433002e13bc00d80cd00123ba400284331ee613bc2628ee3001a1a6c345860b0c1a37d42ac81710366144476a870100c208fc0e580912ccd006e00284330012015a00bc0770036002477480051dc6122400680c5008237d42ac8171002e031c6dc84c91db6043c38094371cf207a4a8b80f5145616642b1812f03da188a063d7d7001901de004800d104e01dc5f68df480ef002403b8db9000a031c26486fb1db5031e0048ee3000a1564413800d018a1c9c3998d19186e07b42c14077818a1cb40068693068d006eb29800d801a006a00ed05f0fed006e0048e310036007406285a32afa4dac2b180c701161284062860b0c1200249b580771dd2542c1d340c7800a002403b8ee909160104305860f02c606140c5817f1bea3a5c708811704ca26141c1842280ef0314b3a4061801200144ca870104c639e200ec009018a182c304801d29de0e9a00ec01d00123ba200ec009000a10cc00e80578df613ba00ec6fb018a0024a84907f0c1618243068e311dc63b6c00d8175003a56cc24c92210ac65a54aba8e63104a202200ec009000a18240628cf31176357421a8e311dc605d49a88ed4802f0314304860b1a35002600b83cd0011005e004800d818a291c02c805700aa1c9c39986090c1644f45278623147e28d451b8a3b0c9a30b433e4009801a00245f7800d0e02003400b8131290200740de80090e6a55140308371019e377c8c04061801a0c7c0044017801a1c0400e8017037a003400480c52a8a33cc18f8061167a561c75b4061801a1824307806127be0b12030c01d0012535c77b401d818a1c9c34987d50fe21f9c7b180c5001a1c9c34987d50fe21f9c2e1806106420f9450e8414802f1bf4006c009001a0334345843f09ee0036063800d02620014219868b0c1e06f410580170faa01dc9c080850039082e0638832837b002406287270e66168ca6a849718621622063c009018a1f0c004800d018e06f437d8ddf026255141058b3f03060072105c60f0c122ccc1be8aa0837b1f54006401da1060022006c009003a033400e800d1bbe191203bc69d0d16))) (q (ReplayFast.packedGroup 6 0x1c06588df0ed5032e1248119126e45fc47d8c91190a31fcbcd93a31916192c5038c82800f32640da82df000e324463f8c8f191a2d94643898309564d9c30186cd04fe47fa003c31109f60ccc47d82831122223c449889510ca240443f87fd12860dec3b886cd0c6a08dc471838b0c96099431b82e902d2115424280ef000e42ec8c68467110e147c065834307361e242fe446791f622544a183a113061f221bdcd03276a340216fc0130b8a0fc47fc90e1046e0b7c6468b7519ce0dec655443791f643c21ebd0cf054d0cd6a698ed0850f2b14514836b155a4caa08cc7eb18a21f0408c8ba10fda313c14382a70f82104cbb1877b0ebe1cac90c8335050e092437187bb188a03749218c3507ae0f545ae43d78b221cf406e924300be1f041eb893d11f246fc3c7838d086e1724325924307ae24fc4318b6118da2594140864d18d6579c8b991930e020c1221bc0dd248612ecb80870110920fc46b590d306e10cd63e08249066a104c06e9243186a2d7414086b10162004c53943d78e7a4be48b08b5e866b004c3e0811914e10a1e3e081192e9e2e820efcc3507ae2a0a08ccc430fda4c8c08c95a10efa0cd435487ed0492519c49e88cd03be1bec29693a3050e20548b784370a8632344a284cb18b110de62d84cb18dd0a1e2c586d318b6132cbd38c6e83bf0cd43549467126e0464ad083f70efa1fb412486e30f7612e40ef858b0da630f4bd38c6f050e2a2a0efc5e50d52519c49e88cd07ee18443ae8747086e077c31584b1097a119c28283e288cf14ec2ad843d187d10de354946712821ff449e88cd0ac618443a381b50bfa11a469784670c5e4e8c8ef91dd08e2192cae48fbd0a7615cc57b864f0312157421b90130caa4262233c6111a5e4dacabe86a90bca0fdc3ae87470c563ef423381d90a29119e25e861108ce15c42878673158a24bc74689468c5717948f085190ae223c406d8505958a0cb44c282e5186911a623485050c2212c4b548fbd0e0a452a234d1df08e23ef44cf858082330b6419a86110fda1d7437185a30cb20a9c08c944108d2141425d84b12d523ef48a5843d18ae172462a41df83be433c7de850583b21462234c77b0f761bec37a929b0c5611b428288490402154c3c84119866a1aa41539467127a233408c852d1525046616c83350c221aa43f682a728ce24f446686590b46092437187bb0bca1be48678815096214bc2f4860b07221ae404a85c30a82046440684692c5a3284a9084992aea51cc0d348158e8e16fc493853b0ab61c1621e8c5b0a86316237cc2d917121be44ca46598da62054679433584920cd461a446985160764be78a4c866b244c16c87ed04921b8c3dd8c49189e0e9c4d68c4b09761ad4203896907ee1f8c4918fbb00be0cd462686030ec611a4622869d0a8e0cec0ca870488d326b43a387b10a7a196419683e30a9a153c6c38b5d07aa11a497c496989761b8c3dd95212882568491e871b0e52249c2f4854114f60b244b449139892244c1fb95a10b923112489c2830e8e244a565d4f10f8d2abe2588aae958b017c51483e295731b1c1458406956700bc5148cd118c52abe3638406955b1b1c203828f19652a4e61f8c4525ee310a489c913150529f61248c9090bf29f4544885f15992a0656b85c9159d268656c85c915a109264d086e30492004cbb581971b3529fe5fd8c45071e3372124c41129421cac371887928825dac0cb917114fe2a4c04b82a70b8a2a041268aad155e2acc1248ab9158a17246524ac5815a17245b74ab99ea23cdc16d8f2e8493092465188df0d5e24fc7208cdb04fe243466a4ab3978217245e14aad950210448b896cb239a2ab2540ca9323ce03745404aaf832e1b8cbb58d9b054d2ab60cb8a9308221714371976b054e45c443c87011502433c06a8f1706552a4e208917128821b8cbb5854095031044a2086e32ed6065c38082a70b8a3ae471c8b89219d29fe371976b032e3494153424f8b9233aa126c24f049a00cc2c74a7ba36a137455c476f8e9e1dba0d3cc73034e2aa251dc6d70c45069e6398a3b034d29e699c8c8a94ef1aec19095f303f60b3a0d3cc7314e9010e0da8a2f24620264980804325da433c0418a7711ea4b243bc8a11034e0eeca2e4a7794ee06d40104a7794ee06d490a9301145d29de49581b5034129be04c905694d71ee435b86928f8b597c3629171257210ea26ac4d50af24d82172c2e50f89293e2da819e885318842148360823b0474527815c94d355f41d2918694cf0d9ca5c4a61860207ec992415182ce06d42fd848d054e158c0a8928500d1297e2db85c486bf0d7c1f141ab835616b252cc18315e5295e0fd95b894ab0d0c0094347868e33b2527c5790ae613da251c4a3182d292609281c9269d291e2a996f094770f4454843ff8d7600b2010c3ff004128de2fc85f7223928d658785cb162903065f880c1186528c60098a7494571adc33e4a1d80262aaa509c3bb2d4d283e20e89d1061127261d29184937f464c0fd91d72e3d0186047804b01e600ec03095ce91c3296447049bd8e7a0c6a26ac4d524d126d625085ac93671eacbbf47a58a021e924d5c055259d268e3bc869c93431b8cbb582a6900359145d68800933f07448674963a882568423b47058d461a841f182050e0a285c75f817f2efd137e4b18bbe89a3137c2688406802b) (q (ReplayFast.packedGroup 6 0x2694b7f84791edd01be14c86a309ea433c02ad1712b4d014e3f1877b0efa1ca43f587ed0dae1eec29687010a6a11e4038805300de14dc380852d0c46534c0669437235a4c1c7c2805480e3007c26e84d30f9610c414c8297144e170a029c7ed0e0214b43bd87e30efa1ca4029806f8d460a64149865b0b76585402a4059898e083a02ac8f50eae2f72029c01f0efa1fb42d185350ef614b423c85370fd61c0437d87e322e21d7c19b805f0d721b5c3dd86232386101c40784d1079612cc25b95bd12f623d48828f1f0076014c0c7803900aa0db4a5d836518a63d7cb24875505b2131c940913b22ad015602a96491262384c72f89dd098e1d5c3858a7080ab4874372858f1f0a0e3402a89a114b61f2449e88f915021cf4561878e80ab1c2c5108b8480a7168c04d819f0b4e28bc08f89090e16238200fc3cd003d00ae0fc8372803f007c01589f70b9a27ba015c02b00b2014c36c84bb0a3900ae015801f05be2864013402b803e014c02a8a2f0b6e309c2ed85ef1435007e00f8a14804b06ec7bd401f80e201bc0fa802512ea258400f87ed00a6015472b8ed9140a27344d688e51315009e1538b16804b014c3f69247135601541078a0513ee16444f5401f941a009c0a18025033a007c16483cd0fde0b7c7958961054e00ac03a85bd08962aec012806f017a01c402c805300aa01cc1408d630b6e309c29c8e710faa04cc69080c71f9240444c4909685bf01c402c805500ea256c2d685808593007c037805900a601d4164964322de14e427e89e28593258400983cd0fde01bc0129425232e01c403a85ab054e2aec140870a803f050c038806f00e601d400f42a98dae101a0a1c96100e2009c039814300260f9c3f783a9028226ba0a1c1430d6e4ae460c83e70f7201c40138073157626444d785b523920d620a1c07100de01cc03a82a92572050caab8aeb0b7a0fa45f54143855201c4013814300de07ac4ba896100a6015464f87d503d10aa6038806f03d6274435b87b912c201bc01292b9078a0eec3118407017a16dc5c342a18ec219b2143c2f70839053e41788532872053a140c281145a164450f42818da6163451f426d8f5251da106c6af2cb2519a0fbc77118f5074e0cd819909761ef436c86b5080e1bc44aa829708d625dc7e9897c823304ac7e3819c81b73df40df81bb1ed502ee05d86c902fe4e8cae487a7274502ee9d190430ae6152c397853b0e424e8c325920704da1dfc36f971b0b1601fc95e818b030a036c289851527064c7434789e7048a07ec21a89dd0c5a1bf405d976b0fd60464003942707963c943b58767118902ee289868f0a2a10d400981fb0c5a563405d820d0f662a5c49d8a9a81b71bec9d1402d8fd60e4491587bb0dc612c40038ab903ee036c1c8922b000e12c437184230f762ae455786510d7600b416482b703a60a048da84250efa0a1a140c7bb000e1aec01686510dc612c455c839101b60b2455782b703a60b0c6c584990fda4d34aba867306e23c9c042833b0281093e55383dd1a0d074e3dd877b08da11ec51940db800e12c437184230f762abc0e9824f056e069c06d424f872248ac00384b10dc61eec55c81f799525da42128a450b85074e00987ed02322a9c1c78a7481b71b8c08c84b1258214b400387bb0ca22ae406287ed0746036c26281b509f61f7488580290a4622f447580cb0be5001e3f5800681b7074c5cb81f68053442c2fc9066800f001c96080db07221eec30586b924321fb4371852f0492239c01b8205049e0a0480693f51b16258c01483c085034cac1f88370849f093c00385410ef609240098007243254841fb8e16849f001c96081d92b41025e7fc81f6800f025c00387eb14f9001e04b800702321fac6578b7905422aa204bc0dd0232025c140873d0666093a06ed7632e9e104c06e82df0ef61c0475d808717123b42140c007012e1fb46568b7707aa0a0446f893f10c60aa455340978f8209245b287ed191e31fc4c1800702321b8c3dd8c8926ce24fc4328097190a5684ba7877d07ee2ec413f82e505ce3234366937685cf1fb48ee42e598fe1c842a38c87190624342658c8d132e322a04bcc7f26ce24fc43187c10b92321c25d8b6518fe0fc46b8809715224a341548f3104fa01f637b8406800f1b8c3dd83110fda1fac12480072b425484a20871b0ebe01f44c182e5191e32246428c8d0b222674325864d0b92322c64382df0d6a189c25d8407032a4caa172c07d0fda04641728b7707aa0a0446f8907126d0b9603e800706221cf416f8119066601f4127c9830fd60924173824f07f20b92173c98325062c9c5ab42dfab42037475180850669001e3f582491ae2001a127c7eb049235c2003c4130fd609243f684df0fda01f400388f480fb1fac12487ed0ed5001e3f582490fda046400388fb112a250c38393670f9a333a003c983000e1fac1248b65062a09fc189807d2f52321203ec24918fe1fb46479367127a23e449f8865126e1cf408c87671396271c3d8841307ee06d427d8591237e1e3c33d864b072601f402f824f191a0b9c53c8c82849f180c36682370ca6243c1748807095a572a003c7eb04921fb408c800705be093c46f893722fe10da16fc0070197158c15340078fd6092408c800719ea2d4c065893722fe23ec64440cb93065442003c41307ee1fac12487ed0232) (ReplayFast.packedGroup 6 0x2084acf40df82fe03ec0a386070c0a099424780df1c7a09bc0298b470212371c6d4804b0076488c04781670fa21fca06fc265007e059c5fa40bd80c239fc301860101be3aac24e8423017a05a475a81ff04de394c71e811526c252ec0e881cf1bce3a746e3834b05c6159208ac03f0c0618040b18167047a22ca06fc10d02f6018473f8ea7028e181c301848d022a0d340298e5304a209dc137804f1d6a38f40ba803f1206242c477806d10a62214078823b1b52371c16c8091039e037a08ac605093e124c75a8ea502ea240c455963880c305f413a806108ce01e47168eb5093a3a9408a811d9492387a08ac27500f211f430386050c06180408a8de72976158c45b845f06860d9c4568e3d1096097c10941159d563a9c2fd80fb02fa181430181151b5204746e384ff0a510476303809103aa057c10a856305e6217472941159d563a9c2fd81a91541018675381470c0e1814074810d0206042470f8dc71b52012c047803b023a3aac24684e30c221fdc6f387f3035204544448060823b05f46c9862b023a379a315c08f028e06a4433461180d604246d481031b8e023c0868e1f1d4e17ec27187a51bcd138e6c986050c064deca5d81b50ac622dc02f835b09ce3a9422f88212ac90ad6244817284d3181c300834b042505d630186010f120994248865c82e718143008559088505a613480bc82cf15dc7528051028e058c24295d282c7181430185630aee3a94242845e8293095412c8e6908463ad20a3c1471c3e059c701816d1bce05cc73f81751d56058c6c9811c828f2924701816501ef594c6f340a993b22c5c9bd81ef015202ae05581bb037e3c3c2308f688157402c78c81c308c23dea054c1ef26f6047c3c189d9162e2a8401d8147009a02a4ac181bb05fa421c0e1816b0ad23dec034809911b6067c0ce85b5029257b45dd80e901ee02ac735931925da421417786450a16138c2c08ca2829309440a49069241255b46ca89110f360f8ca5a917520810526308826104ae52d47358db320a102a69bd81ef028e2c5c0dd8aa103de0ad4ab6937b028e013401d811f0f06276458b82fd20d2560c0e181690c22421c7bd8569013257b40cf80e901ea02a498c92ed1cd61b9c25d916f055e0522308c25d0c22411a15ac0a32f5644aa0a3d00b154240e4ac181ad20562c5c051811f037e3da404c819f033a16dc0a3931925da1bc437387d910f20ad41b6ccd70bda33da0a3c07f0206051c80f836d07ca2cc45b8462783863e6a308c26104ae417435e9050881333dc2048c488c1b225c89145f3a17233d2238ca5d15210ede1f586c508e2150c30683b6854b063c15240578336015a2f2c32105125f1a05dc0bb291d16aea5581f48b1f5fa43f58cd28b17064c1b489a4854719ac1514587a2de1f3c3e988088ae714cc25e431383360c4a2b8cb83038e3b5a2b7c55315f5157e6448cf7189233c45e2455d9ff2464c14482cf21363be44c944eb946e41bc2fa906c859313ac16441f3a6b207cc89045438d321f948e1453b8bea3e02297c547079a157a291c6510b81074e36b81d288e3017c8b884110f8902ee23880ba853f1a6434881050869074e8b8805f0f761aec0218639053e1f5a00fc01f03a5046600f81188a3b007c5624515803e2aca289c01f14d5143e00f8d868a0b007c4bb44fd803e254a14fc01f053d0a9600f82a482ef007c0bb44f1803e22c21d8c01f076113ae00f8d8880b7007c02d44d1803e5fea265c01f21b1131e00f9092897b007c6684389803e0e2225cc01f21990c9600f83248653007c19444ad803e5a1a24cc01f201d11ee00f8ccc8037007c00d446d803e1dca234c01f1601119e00f878a8897007c4aa443b803e270a21bc01f2b85108e00f898e87bb007c41443d5803e2ad202bc01f00ad0f3600f8ab08783007c52643b7803e0eda1cdc01f14950e4e00f86928723007c4f9438f803e4d8a1c6c01f13310dee00f8a4486d3007c2754335803e28e218ac01f14510c4e00f8a268347007c0d142e7803e24e2172c01f14450b7e00f89ba85a3007c91442c9803e285a140c01f1411090e00f8a028287007c21d4133803e27fa094c01f13f1031e00f89ec817b007c4f4409b803e2462045c01f13cd01d600f89e480e3007c4f0406f803e470201cc01f0071014e00f808a80871fb435c86d70f76014c2c3939500e2010c9f493f5086a4b0403788752efa007c3f6804300a617fc03783370f76017c9ca854b0dae1ae44fc840713c2161c47a87e700e64fa421a92c1232a01c403a86492d9a23c437d809b041e17dc10785f51cb9026e51a88f480eb0cdc02f941d048601d2037c6d700a61f9c3dd806e80eb0eec9fe4073878a188a037c3c50bfe017c2a980728087014c36b87e70f76010c2ff805f00de04841e280738d72188cb4684068087007c0388053272a1b5c3f385ff0b0e1fac3f6833700be1eec4fc87390c1601cc02181f90ae24dac168404383de170c47a8043146901ce02f806f03f25df4043836880e3014c36b87e70bfe161c9bd8129262201be1dd89ae80ab17dc2b74053803e014c3f1877b0efa1fac3f683370d721b5c3dd85a311ea01bc31184070b8612dc867805529a607bc5c4965320ee13c49ab818f1fba13aa037c01f0fda1df447a85a300a61f8c8b8877b0e521fac35c829700de15042e183bf12aa))))) (q (q (q (ReplayFast.packedGroup 6 0x68c75384971d4a13fc22e40498002380c12e8257009238f4729851b1d39018e00e8e1f113a20b445388510002380c03180f901e603ec7348da91d4e037c0bb81351cfe0d0c757826909ca327471e40618002380c02789210ac601340a3806d00ba39a40308c771d39018608180011c06226408b814b070a39fc72982f313b6507475a825f1c79017613082631cfe56ac75a404f8002380c0268147036e06e46e38e9d18ee39a407c806d04aa098c12d8e531d6a298471e4011803a387c44e882d0002380c0a38d930022379c08b81390ab204dca24834301be36a40098ea708c217ec6e381b7162d004630180011c062284455805d1d4a010444e801d1c3e20bc40b88a711de21440268147210601fc0c18e7f02ea3ad4027806d04ba095c1308e3d1ca639a40fd863f00f6247c16c82f31d3a371c0dc814b0022032202ec56b20d5013e303860100c603e40798e691b5257d44c6829d042238f200ec8a710b6014400e804f1d56156407b404f914e216c02888a51022227445080410002380c02681470c0e18140278ea700ba03a40868101020e01b47348dc71b520524130825b0166023c7298e7f1c7a0a743f98a67022e379a02ec04f1d4e0624453885b00a2228445580410002380c02e95ef1d49017644e88a70002380c02681470c06180424b8a9904a201b407880fd1b8e39a4783834d034609bc75a8e531cfe08f471e404f8312229c42d8051114222ac47780011c06180c300810f0942014c2d68c1f04a21e0c2b1865d20d63ad475284f1182e013a028c0011c06180c2448487091611fc7558ea71d6a3a940c4810f094613c4027d16d0097394c73f82531c79007644e882d114622fc45088ab00820004701804d0c0e181430196531bce045ca108d9d0fe60d0c0468013003a36a404780a7014a371c8d6810109f61174752882b1d4e14942fa97571d550076b29889d105a00047018de7284201040268d9d0686004c0a38d930e2657dc6e39199030e39fc1a58e3d057639a413080ef00d900065248001009e387c6c985f90bee3a9c75584a102fe012a000cc311bce013c00e8e1f00023a84301856302ae05542fc85f71d4e3aaca0c8ea500a211fc1cb88ab0e02410c7348eb504c61652027c05d1bce52ec0308563009d017600e80011d4201747558489028e15640b988a311ae032c2cb4061a976387c03080f901f639a4753849502290186a5d857b0afa00740da8e1f028e364c3038601116e0d0c02f836109ce38f41ad8e7f04ba21140f3405d82fe563c2b18577009f3a940008ea108fe180c1cb889f003a387c0a381d503ae371c1868e9c803b387c00e942f1d55007600e937b1bce00047508147091215640b988a311ae165c2b185a6803b00742fb8eaa803b17e47538d9302fe128493485110b59000600e937b1bce00f40308e6900023a9c07e814714924c4ca1785a71c3e39fc75585630bf60984246816111ba236c42888ef00ce489413481751d4a013c71e8eb514ae394a00ec0611cd2000475380fd028e06d400e8a4903aa075c70f8dc71d3a3284170813b176500760da80011d4e01847348605024a34445fa81d528323a742b18dc71d4a0b84acf882100b9000608e80011d5605fc24d8d93003a012e0ae85111be5007600e80611cd203e40008eab02fe180c2bc8eaf09ba26ccbbf90432ea21e7c75a91110c8e27f40b3401d80023aac0bf85772ca900060308e69093629240b4804b0002499c0be8e7f04c2387c07c814702f63a940288567003905ee0bd8dc7093605a402580011d2505ee24d8a4902d2012c0008e1f26f6379c06f81bf14a10076302860309060072025c03d0076379c6d481790216014a000c0011d6a12440308e6904c606d40b48a491c3e03e424d814703c63a9421285f70096158c0aa8053021604146d48dc70a4e236c0b0404b828e52ec2398de71b8e037c02595ce8003292470f80611cd2364c0bd80011ca6073c75281d103c6098412d8e7f1c7a07ec30f8b390e6507466c98603007a00fc4fe81d11bce38f431e8037085258ba0f1c051036a03e40a386050c0648943fb88431156117c2b194bb1bce076e06f8e2683a300fc01d8e3d1c6e36a20e7c4250a12186c0e8400184aa00020bdc1b500c239a45248e1f01f2051c6c9806b09063a9421285090c3617dc0e88e5302f6073a0e8d5b90c7e080496f8406839f181c30181d082d301847348a491c3e03e40a386070c060204042825102d206d40e78eb50946394c2fb81e7107a214c0e8c23b05b60b7474e81db1b8d073e0da825101f2051c303860109220004729826b04ce39fc71e8175120a22bc4258841042629540f14001836a03e40a386070c0600046e381db1d3a17dc16d823b02f721640f34001809e181c30182dd0476214c42b87f7103600040644169810a499a030c70100c105860a38068822b158c088814702f213441728053069a39fc75a825104de394c71e81151d561e24248833d02e9037e0d48da9017b2ba47574061817a387c03080df0ac605846188de7035236a475781091a7d058e93294be82c3387c7538eab0bf6123407d8eab1c3e051c46c806881bf049405e8e1f1d4e018475585fb054e0582030c0bd1c3e018473f8ea71b2605fc24e80df1d6a09dc78382d11b8e04246d4816302ba11642d441638c0a158c2bb8ea51cea) (q (ReplayFast.packedGroup 6 0x5640af854b024e1b02031c6b50d4a3a42030c3150a3a213c121405da86e0dca028c50d0e9a0a7c2cc404fa5c22122025c7250e5e160a024d0e9047240e41c19116807f1fc4bd6877d02b900765fe81ea802b120400a401780e25cb2008c5f71c6500365448a8f14c61b2c00640018002018470f81ef036a00060008e03003a379c08b804b1d5602342ab883100223a840248603007e13ec00b8ea5009e585c6d4403f8c0a181c0008e03003a379c08b803f009a1fd40088ea10092126c63a8da9011e3abc6e384dd2c1d012e02480510096371c0088ea10d02137475740518092012c6e3810500a23a940008e03003a379c0088ea10936181c302860309f615b423188b3116a216c41c892118ba06d40e28e1f1fa63a740c482d90602014c4648e5280970004701803f003a379c08b80631b52014475280eb0a06012a028c0111d420124b088eae80970134025404f8002380c00e8de7022e00fc024804d09f6142c6e380eb0097023c0e1806c803b004475080490936181c3008051030a019c00e8da909c2042c02e8bdb08a6014c71e80352ac65a7414e937904225034027401d803a004475080511b26012c75a84851d4a55bc0fc404b8df6012200ec067007e01240008e03009a051c0348853009639a407a880511de007437d8eb4803b019c02881850092180c300801c809701440c280111d42012424d80011c06180c0bb811108760d34137804a80d3019c028803f00223a840008e03009a051c301860112061fdc07980f51c3e39a4211896d1d6a1e0c32e406780223a8402881850092094421d8e6904c2098c12d8e7f1d6a38f4310886e80a301240088ea10002380c0a38eab011a3abcb0888ed1d4a00d4241805128a222ac70f88d50bee01a2031c0bd009100fe0088ea1009200f46f3803f1c7a00ec6d4805d1d56042c270860313fa126c0008e032c2e088c7e88453252a3a9403785851d6a15ac73f86650f1228f202ec10b093606141118052809300447508d930c060124755849d00ba00f44fe8de7030a07e43bb877f0b510176753805d1c3e03ec0248eab00223a840008e03028e18140338da900d617e40528de7022e06a40f2883d107e210c455882f1096230c6bc951b1d4a158c031406b8002380c02e81bb1c3d019e0088ea100ce03fc69f8eae80c7109499895a509f61314423972100d63ad4a0a95ab00c5019e02e8e1f1d4e00047018dc7036e02946f3811700f6023c6d48eaf1d4e004475080011c0613a4ad28ea50ada019a052c0492b063aaa02ec0111d420124755849d00ba158c60f405d8002380c0088ea100923aacb298de7022e00f4753804d0c0e18140528921106220d43fa805d00ce3a94a6295a50d7e029c0598da92dae023c8d68dc68167004475080491d56594c6f3803d093a3a9c0008e03009a051c6c984370e2609446e380f12449029e0088ea10002380c75380491d56594c6f380a500ce3a94ad284c5084a2484418925d106e2144303860100d6123c75a8423282a39a471e8211103a0a74afb8da880cf181430190a080bb0624033945b1b8d01260248e1f00ba02960da81ee80bb3a9c024805d1c3d023600085691c0501ee07880111d420004701804d028e181c30287f500da20c427d84ff029a3a942b1933080bb017407b406d8c0e181480b406780223a84046808f2b5e36a202ec0011c06045c24685690bea35bca9940498002380c0dd80491d4d014630286030ad6117a024c5fb01f612340008e03028e15a40b18068802300440248eab056a379c02881811c3e1804302848908863abc22084c50b8e1b4c3f785f719e501460248eab00220ad48418de680930044302860100923a9c250805d1c3e06240288441098a16b475780658fde171a028c0491d4e128402e8e1f0312043c02982512b06379c245847f00a23ad4752885509e245b442580639cfe09a471e405d80ba018600081bb1c0501760248ea70942017473f818b134d017675786050c0200440308da900ba1314220848b1d6a012475384d301e6560c6f380df0002380c08b81471b2619e405a834306960a7471e86eb1229017607980491d4e000470195831bce045c020805d08fe3a945cc8dc72b8e2b02030c04915d23a9a02ec0df0002380c02681470eb61c047344049802201040008e03009a051c30286030c02121c22084c91b52012473f942b1c3e03ec02e87830f4e3ad413295e280bb00443028601090e110426284c907b636a2024c6050c0200442438441099236a4024942b1c3d01260c580491d6a1294a0b404981f6062c30286010022121c22084c91b5201040008e03009a051c301864b00921e0caf1825104b2098c12f8e531cd238f40848a99137d012626283da803b19743c189b4802301040008e03114e2284451885b102e20fc00e8e1f002211f403580650912121c245847f1d563a9c75a8ea5009239a402e8de7009e04140858dc71b5206dc3fd959705b20b7427d903d1ca501760008e03009a181c302811703b61fcc0da81b7011a20ac6e3404f8002380c3038603030a0f7460b8e7f1a8e394a024c01109163ad424386ff1d4d00460088eab0092560c6f340498082227400e8e1f009e004475588a1105e22ac0008e03009a051c30386050c06045c3f989210ac6018c036806100ba371c734808f1b5204240248e7f02ee) (ReplayFast.packedGroup 6 0x1d60788293083a01a403a8065075224ca03ac299052e0cdc08180390102022403480f100ca1fc402f861d2f1a01d44cd4103823e1864138837281e3063c03287f1032e017c34887db0df61704070c297051a162a03ac0530a72089408189b080d301fc0bb833700be1efc37687010df61bd4034818302fa0ddc03a80f1109218e405e96a301c20c240fd919304864e1a05ed41d26ea02f2078c17d010a0a3414b829312e24e049ba8c7080eb017c37a806500d21fc43ed833703060ddc0be807481171efc1c98299007101d629686f50dda05dc2e08335033252d404540698dea1bec376808502ee0cdc02f87bf135e0dc40bc813d00d201d407893a3011607f442480bda5be1602045c6f50df61bb4042808b08424e04ad2858080eb1bd437687bf00d21bec380805f02221f6c05e8074822301943f840f18dea1bec38086ed010a046c2c095a52702198c01b93752bfd01960bb805f00ca0e7c3f680f10df64612078c17700ca0e7c4d781810fde03c4296816081e301941cf89af027a0cdc1b8817701e2086c376846d219103c637d8181010a1efc37a90c9071201d63e584dd052e4e02032c06500ea0e74044808101e204420d6c87b13f5044614c89af023e603401c40418082003a03ac67102ee0e743f6805f230a26bc044808101e21fbc3df91c310920bd408f807100ea06da032c177066e017c3df80650ef204a44d182df07c6152408883730d0e12e42c0849500a614cc4e7884882231de43df84ee80cb12e43f781770f7e1fb40328111084e13b48e182f514be0e22032c7ed097205dc0d6927700ca0e220d6c7ed09721fbc0bb8337032e06b41bb85c5019a0e220d6c1970fda12e43f781770372014c24d85310c4a06b20dcc10f036f17141c441ad8dda1efc0cb81ad0456030c08d41ad806e00bc0fe84c3109105de19b817706e61eac19b8fcd02ef06140bb89b4834709ac133837082ef1e543df81f881e70dcc1bb8271097a56da064c185071102ee2388aaa81730ebc5554063858a1fc4b748d0501725ba403185d321d502e6009805f099e5ba41f687b907d65e3438380b90176175c17d40bb8976184c26f8bb52e7633c44a58c4f11f2496463c864b2f724de462540b9899e5ba41f68c8f186a1d0436985d71e0a12ec30984df176a1b44908842b12965ee447c94b31915018e8ec8707058a5ba435b87b91d9a51a40568063186a175c78286d9097633041d88407191a137c5da84170cb62c12031d6e907da0f4c2eb8f050762100426f400f962e003c0318b130fda02e2031c00f162e018c0d68b1480c702ec031801f2f5102ee00787ed12fe2c5a007c063161a2c5c00f8b1f163a4d9c49f88b916221abc0078b0f099a25043fe89b70a4217f407980bb087a2c6421c8433127a23e443b88cd0e8e25cc4b786b502ee49643c7895d0c960994ade8629244e017c10480c903521c5c57e4177963a1d9c57f400f80c62c3458880bb087a2c6458e800f1626068c3b1979b1635003e0bb8b170b92003c58a41a3963a2c5c00f8063161a2c7c9b3893d11f22c4492c864b02ee02ec21e8b19086626dc3d893a31636003cade8603162a017c29f834515f905de00f87f08177018c5868b17003e2c7c58e9367127a23344db8b110e8e08345a0855b161e2c4c29f97a91629007e00f8b16803b061c00e401f803e2c4c3f580b98ba62c8200fc0b900c62c340bb854701762c6c3f58b110fde2c7447b8b19003e253a0bdc5ff2dba147205cc7eb1642173458a4063836e2c5c4bf81a302f6018c25a86e1003e02e2031c1a3096a05ec3df86d90a5a108437092c10172018c2a041b78d72068c25a817b036e1df4bd687e5026506de58b81a3036e2c3c2e88b12836f1fb400741a383461fb40dc8b148347068c5888b1502f606dc0dcc9a9164106de58b8b1d00862bf436b877d0e8214fc3da93950fce2bfc4608af907ee0cbcb5c8b1b0b96529c58741ad8b9a1fb459041a3962e2c542e48b1282f705ec5838b110fda185a0bdcb1102f62c7c3a38b21160e3c842b08afe82f71fbc4a74177961e1fac59085d7162d003e3f58b1d02ee2c4425d86d7001e510491e8aff050a2c1c21085410b8d003e58884bb0dae1c3c039842102660eec5288b0d15ea2e0413986b5015a2c640078f4282ef2c4425d86d723fa4d4c1cd870e82eb0dcc4d78d3502561ad4067411d85e221f4175941d023905ce02f87af0eee3e120b4c87308a5036e34485ae803b004c00e40af830e2bca020cf71041e4cfc057804101b5059e2ba8f951d7a06b48448f351e223bd47a98f2c82c75a8ca0e41618b8e0e220afd31926023f4c0418eca829b56dc1b7414bae9641ea0a4c6b909e5051ea5a90ac82771eec1544139836a1a4434c8139078a0efc0f441399726033a02ac0551b06421a09bca2f14a104d63139022824f026c99b9635061d047635d82d4822b0fc402183f482170ff4199876d100104260e581ee820714b4bb241018dee0bda072c0e50db210d207dc54d086103e63db866081ef1b6c53b40f1806e1452036c7b900d903ae5c18edc81bf1bdc43640cf93b2204a065c743069d032600980ce817b1efc62f40b58d66231a059c6a1053d029e0ea93ae814b1cc448b408f87b20922046c6bb0d1501ee1668e2480db1b1418c406b85963c9a034c7271099012611c804880cf))) (q (ReplayFast.packedGroup 6 0x6cc3ee8063029500160d981ff000a32042eb86c283ff065c0a541b38fd63a7a0a5c7ef11ea00143f5897e8273176452940c1965217aa05cc5b3079901060f18a74803f078c6d34005803e1f5400f81ff09760014a989083023e01fc3e986d9019e1bc402c931927a900163f78041000a007c0ff81ef0fd616f40f188f52afa504c05c953907560304081c5db118102e6002936b0b4607fc3dc95b7135e0dcc39586d90b0d010600281e314ea400c43a81e314ea400c3d580058fde02e400f81ff03de010400286d90f721e0408184bb0d6e101c0a58293011204e4007414b803e07fc0f7804101721bec00286d90f721e0408181e3180a369c25483a30295040e0ff81ef0fd612ec30794f703f2106c5dc400589761b6435b801f03fe07bc3f585bd00b25b7437d88ed02060014a7b841d1aee2ee2081c0cf215a0cec0818e76817301043f581e314ea01641624041803e07fc0f787eb0b7a12ec3dc8041036623d43e986d923c22e94203846b0172112c05d841900a906ce0208547003e07fc0f787eb0b7a1ee43a8877913465ad42a994932b4a06cc0538afb0832082c6bb8055019b2ee4550404183fe1fac0f1804115a6084406680b9162e084c61485ed1829084e00f81ff013216d43dc817b0e56083a066c2110ea2010400f81ff03c61ee453a90030f2e154c04c80cd0339084600f81e303fe010456988f5017229d480187eb09761ee43e986d923c236643528377111a16d431d8358817307fc0f78b7a80831fbc10581ff0fd610740f7804101720842020c1ff11ea07bc25d80410a31084602a8aa083ff1fbc0ff420f904a0dca106c17f100507fe0cb88f50fd6018a00fc7eb22de07fc0cb808f003d07fe8b781ff054e1fbc031420194d24b120ffc4bb0b76153c0ce90ad013e144a0fdc5530a1d07e60f1800f1812100c5f941ebafba1fc20a1c05f028645c2077c3f906660a0c3ff888105d2478c1c3838b01de09844ea41d183c60f9c0e841e383c61fac3f78d0919e60d0c553801303b5079e2e785db19d9023e1b685d50bb63382003c08f000d078e3f581eb03ce0d0c0f1801303e72a842e68a9e83d70d0c50e81e283cf0d0c0f180130f060b140cb81e38f06078c47a41e583e641c20f1c7eb1a8a076e2ed800e83a328c4007414b8296419a0e7d4e728fa091452040cb91f221dcb2b969f019506e681181bb20d106de7a685f51e9d068e7fe85f51ff5035e2fc80d68307065428e4177867259a410d837104d6264a0b3c41309bd056e2278fac827b004c4f8413786c64d7410341119f22071c0e08f7481e701fc93340f1887e27d206dc6db0e0658b44ac80da81db017c1af40e180be0d5c1f140d78bee3eba066c553149e17fa020c041019a035c4e8805481af003c3f796e90db6102a066d0cf0faa1b8c3f48543074613ac46085d90bcd01064e88055219e1f3c3dc80cd0fc215bc02040cd8db635da020d0cf0faa0684b8790ad16f6047c9bd9531210625ac185819d0686021404c91d71cc226043748040817b033c1e280a58c7234e4203402b8f2a00aa02ec0130fde075c1e28411066e065c3dc85c1019a182c052805d0b0217c202ec0131336058c3f780cd0822065c2e081d903ae0f140c9818f0f7202f45a191bb2d9a1bf402e40a5aafa560c079405d8f72065c2e0860b0fde23d42c7801300b2064c0c7833700be06d402e88f1017a1b544548b7b12d6059c2c980a4817b182c05e8475006e2692066c08727ea24ca05ec60b00be11241b492dd00d100ae3d5802a80bb07bc009805d039a57f202ec1ef039a07bc009833700ba065c8e194b522e2063c15286990d46182400bc9a50b82111c00b403b84c600ec07a80d70ff502ce2608038814b33cc19180ec80ef02944af40758ba2172455b406f979e1da45e48ba10eda47b43678bbd178a174c2e68bc119822f0a034c6e90de6101a032c37104f2264a02cc0750dea1bec037806900ca05dc02c89af00ee056c044800f267e083c7b887891a1217b466e40898f7e4b84082867d01c901de037817700ea01a403b83890a5a065c2e04077832e01bc03485f080b301bc0bb807500d20e2402c81970b82063c037817700ea01a41c486fb0f7e03843e5405980de05dc03a806900ca1fc4a4b807700b223d203bd2e114563f4a02cc059003d01d619b805d821e033402e406f80de1f8c02180752386112c3f585c72ce101d6032833700ea0334584407580de1f8c8e182990d4652d419b97550ef63fe439480430fd601a4032807500ee02cc04485312c4a47dc23b4089a192022401c811f02060ea41b94089992614e49f485bf0092327c57f40758492063c49890c906a901be3df805f066e0f8c03a80431fa201bc2089171238652d4396899b0d221bec9c040758a9a112c37a85b9027501be3df805f066e0f8c9d5806980ca05dc19b805f00d21fac02186d72eaa2b9436087390efa15242df81291fa601d4b1e899b00de26bc9bd86f502760dfc4e7406fa7d209c49fa807926ae01bc76e813680eb0cdc02f8421018e086c592966880d301d48e1806900ca05dc02f87bf011214cc29b86f510921fc43ed85b70e7616040eb9266811301d48e181770f7e1bb437d884901125a8c0eb80bd133502263df8075066e01a403286f51092017c3f887db0f9624b429880530346040c24c82190a25) (q (ReplayFast.packedGroup 6 0x2ff405b8613263102de00580b10f2e1e843de880b0a8e226c098800f07962ff48ca801e816300141f7800a813700141f7409190465f1a041ca6f033901e619483250535016e2329492802b15ac00a400b81061fb43de87970f421eac3d48bfd0016026c68f8dd90122065c2a980932b0a57d4a09807900b61074a5a94de815f098c32f409ba49e2ff498586ef04ea21a404d817d097e12ec2db85b91f060e22048c00500162ff404187ab0f521e0c6a58197027e4c4ca1b8c2f1cca024422d8e73067e3bf46618ca11e02098c02685692e6502460028aa108b63282005c7bd0f2e0324005407b8f7a154a03cc7bd07c2184c05f400b816e2ff404187a900161b6c1f08079005e01ec39f80be80f7024403c800b0db602dc92787ed0f7a1eac03d930b0dee026c0be84070c8a16dc2dc838928124b2203dd39b07c21b6c04182a328ba0c1ca52826b040601ea048c079005e02dc00583e1249e2ff404187ed0f7a1e5c3d584192e02024437b809b05ee0c84b64811d255a4b74a4985b7071102463f6841900f202dc00583e10db6020c3d4962d0546529403d81d9025d01ee00287ed0f2e1e843d5869d040e566c0c3816080f3001405b800b07c21b6c0d3924f01061fb43de87970f520d0441281690a9a02c43128039080e537c37b807908325c0406c923f06121a14a5e4079a48203640488b9f00f5002e00280b7034e493c04187ed0f7a1e5c3d087ab0f521e0c20b8e05224e44b4894848d019a43cc07e826300f20d04412869d0a9a16c4815804d02d602bc311962d05461134114800b224502be36c86d5198a48fc86d91250c6227f432f4079a25a449c9278bfd006e00bc03c80af0db21b54071935d08ea3e7c86d815b224a13fc5eb40af8c460a8c05f844d294a01ea03cc02f225a43cc131912701fa44a4246924f17fa0a7435d962d10660b3c10b86d501c602bc52c919300f235d46178fef02b60c7a066c0050fda105c0d387ab1c0a44a40419127016e493c5fe87bd0f064c2c37786f709a2026c806817d080e3fbc83a8833205613041c681170bf6038c8028b2f28ea2c5c89180130b3902de5fe80830f52347c13a80cd016e0a2c4e240cd8f7a1c7a064c7a10aa502de13a8bfd0f7a0d04412854d0a1e00e414a832a81071fb43de87970f421eac37686f50106101c5fe80c9016e03340c88195286e0e24611869a816f1eac06487ed1afe0e243de86f50dda020c20380cd016e16d441240b7840a02da066c7bd0dea1bb4041840705320a5c0cc80390a9a0f1c41240c98dea1ef43768083080e1e844d18205078e02de09583408107020c25d84b517fa14e2041c7970fda1eac24a94930f56020c0438535000a07d40b040b3836a04e2058c42f0a9e02ca052c181019101c60028d7080cb001467a406195f607a200cc167001d000647a8fbb07a214f43a7939d127a000400c80f90d0619dc058401987a24e7449e88cd12f22a2a000c0051f761d3c1e8939d127a23345ca89790a7a1ec4198876f11f2158c2d1858d0eca17241a296a11b2e0004770834b0ba6391c2e38a95150e217c1f984b50dba0b1a00ac0150032270202ec00507e9007e5098c9e802f024cafa93e908f500163f58071036a3a7c0328783000a23d42e6801703a23c2200bc061003e3a7c032878300e223d42eb80050cea2e042e6801300be1adc3ed8f09031e01840388013003e001402e8059296a005c15240718d8600140f3800e80cb01943f787eb1a1101b603f808307ee381436d832501a501963f78cf3000a33fa030c7eb155600140f9405180a20c0a00fc7ef003e23d400287eb0359007e0308071003e1cdc39587230d8a00143dc81a123ee04ac405828d2336046405280930dde0b4a00fc7eb003d0106b2f819f024a284200fc06100ca152c036801f008101b63dc806c803f018400988f5003e07bc00287b90746033405b802116920fa49a2858f0da6107429181e4819b23d400285de816f0e8c20c81f920d10196030806500e3078c518406d8ea21de41f140658d8a00143dc81a1033e02841f4934501260a1c4e9406187d601949cd87eb00c2001420e9171034101960368061000a019419b81a080db0faca1280050f721ca42a58549036600e405b85c080cb018456987ef0fd60fac02f86c5000a1ee41f1877f0aba06846bd9171051a155415d8a0e80c30faca1286c5000a1ee43f7806100da01c42038a0b019a025416187811a3e232c03240cda84a00140a580cd0a5a1702066c0610296477c3dc86c500e2101c145828f141601b43f584171c0a1fbc1f5805f23c2141419d815711e2015408f80cc82af0fac5c494d326ae2c2497e8bef12ad052e3dc86c500c201c4505806d0fd6105c3f783eb000a052c395873502ae047c584837327d259220a5c7b90d8a01c4036805f000a1e62038c06d000a00c41f587ef02ee1a64030805f0f721fac3098827109201a437784171a96291c58580932a9a1cac105406d80c21ee41db828d104e001456d40618fde0faca12800500c205dc0c780710b81018634b87ef284a0fac030872b0efa05dc0a584b100e212dc25984db27e23b9c20b806d023e082e584904c80c35094002820b000a1ee41f5942500c212cc2e0420b896e17020ffc19309f906ce01b802f00c1052ea1280050b81018e19c884e800b1fbc00283ad0d86) (ReplayFast.packedGroup 6 0x15417080d70a763dfa0e9c117219d06ce3cf84d48363597c116419d800e074a012c1c5004902ce3de80b281ef0a4407b401f84f2007a07dc4bf01f50236337808c83170fdc1c0414b8ef20b22095c77918c1047608e9075038e3de206ccd411a1e33e406c4127895612bc68a411d83821e1208acc770235042e2db80bf0042135c6544107abf205ea07cc2bd218103be00394fc818303043d640cb819650da070c00b0e3e3a5206fc6a33005037602f816080f31d4c3358078819b589c08d409183fe1de404840bb81762a72065c7ab27d1013e02790ce817702ec55585d31541030e35d86f5007502ee3f681bc81731aec3dd81fb027502ce08b8eb2801b2a843f680b3001a2a3c2eb8a84801b1fb408c80b90166003405d8aa11522033469d80c314ea252458187f926822a8a006c0bb001a2a42061c7690bae2af2059c0b902321fb405d8a9101660036038800d02162aaa059c0b90fda02cc55080cb0df6304c3f680b30172032c3d386fb14e20a2441983210db62a843288349017e106433f91930bca030c08390ce819729c4144883306421aec14e86db01760df46c580bf01960d442cc89d70bc9032e27d8ec31dd639ec20c8c3b04c606d418b8dd681731fb40598a710cce02e414480cb274620cc56440cb8d0a1fb40598a710cce02e41be8ad5092a0a2435d86db019503363f68aaa81971ef491f861306a20f3404d939a81731fb408c8aab00e22a440858a8281670464059829d0f062a4454180b907a2052c368876d242225440778233046e4ab455240b991f622544a18951273a484456340b381762a4403880b301722a3c4b38a62817323ec44a895124222aaa059c0f90256047436897e08163017c26a40ad800e4e5203ad3f322023322003c77511ea02b40038075000e02cc0564007800e02b405880ca800f02b405c85910eea1df406680dd0196065c0039469017e168c7aa85d10b921c5206ec0ad00ea02ca066c0ad019a02cc06680ad00eb065c0038074819b02b406580430025032e2ea800e817302b43ba80b9032e001c67485dd197d02e63ba80ad0baa2c72059c5d514a102c62089171002502b6056877d19ad02b6058877d0eea33740598b6d0e7a1cac0568bc12eaa0f2c97c8941107624fc45c8a9d022a328c91781b1196a037400740ad81621df40598b6d0d621dd466e873d0ef6336c622871b04fe02e41e592f9127e24f443189010c6a598c3258cd90d6a579c065820917f60aac0218ca3015a2a7205cc77d188a1dec66d823705b202cc5b680b10e561f8c1e4865b0172003c0cb800719aa172c65a40b9880a436c1ef8a9c816702c43be877519ba1dec66d8c450e561c6c0598bc10d7602e43f1934481730f2c1f28bfb153a4dc449e88ff01963362059c77d0f76103c8b88a9d0026490c230891c81631df406640918f7e0f940d9407980161eba03bd4bb06e601dc0bf971c80230044772405b80b61c6481f405b8e3215b48a84057839a45c2012c1c3004900be0598aa0803f12940c5805280171fb4005801f005e1ef43cb87ab00ae03841b183e50b6a15342a7850f0a8e16e43de884901220f5c57d4057805e002c3cb87ab00ae0e242a383cd0b75015e005801f005e0e741cf87bd0f2e1e843d580b90aa6184c02b84171c0a157c02a84b90191007e00f80c900160e7c3cb87bd09de02e401787ab0f521fb4265805b00fa01e40cb803a80fb1064370841c80f35e9c153405b8192018c0988071007633245508079175621c402d4079977244a4274860c80b70fec5d582a7032a0dec1f0805b00f2347a031c5b50bfd00ee09880711941009e2988572803f1eac3d08797001600bc3f6801f2ce200ec3de855300fa433c3868cc91542018c76e809901c204c41c7854701d6114401381c1129901f63de86ed0dea18e428e85470b720e2442483bf0261018e5508edd026215c4935401f8f561e843cb802f0f7a1ea4aaf80df04f6376486785bb0aa607440498547054e009c0ce85b1003d00ee3de8365024213dc2a38388805f07bc017800b073e1ea4a1b91cd021e347a00acf9f205644a48928015224d00be0da800b073a0e7c3de87970f421eac3d4807d2ce20f04017803328a61a742d881cd032e072cb2980632bee04c40388e0f024e0c1401d406380fa02c4005839f0b5601f41e0879701621ef4005806304365f5c04840b180161e5c03e96710f7a0f0401785b90a3901f63d487a10f2e002c1cf80b1032e0e7405c807d036a1ef43d585b5104a0d6419c9437039607240e68987020e091c16680710077056c01d87ed1c0900ee8158f9f1e8244a4896803b21e501f63de86ef00f902c63de80e106c64734bca854d286e03245c4810f2bba3832005c00b032e02c2002c00503d504560028114807f001401f4211800a17ca105c0050a5d069e00281a6840b00141d04203800a093a0fcc005165507ce00288d083cf001463941e5800a46220f1c0050ed507460028b3c82ef001422d416b800a3f3a0b4c0051c2d059e0028f6282c30014a374157800a246a0a5c00526f904fe002839a827300143f84131800a0fc2097c005179904ae0028a6c823b00145464119800a2aa208bc0050b8503e60028af081b300146a440cd800a337a064c0050b8d02fe00285c4816f1ef4309400b800a02c400587bd0f2e1e841fa880b0b72)))) (q (q (ReplayFast.packedGroup 6 0x7c00c892b024a1b5c9a981d70a8e5d340ac80870052130425d81cf25b900a600c892b024a1b5c9a981d702b2021405686870a8e1eec9bd87ed0b76184c078881902e9007e36b9353003224ac0eb87bb2a6e04943f688f50de61bec05e90ce80331b5c3dd87ed0b4655f43be93530a8e006437986fb003e57240bf818503121624014841117a2081406486390b6e28ec002851d11a6109403584f28053151c3be86f30dae4d4c3dd863900520eec029c17b000900a600786f30dae4d4c3be87bb005204ec0998053025e01ce02f880880a70bfcab04029801e16dc25d92db145d00663f685a30a8e1b5c9a9877d00320f3407840198f761fb42d1877d0dae4d4c00c862300a601cc9ac854726d623d42dd8849027604fcac186b50d7608c40a68c0b034e000401440738b46151c03980c7819216ea039c3bb03ce168a029c6d70032188c3f685a326a61044064820480331b5c3f685a326a6151c3be87bb04fa1a4435183c50b7618e403980530796206406e82af01920014145937900f61c0c40484dd098e11a40da845507ee0062039c1cd26b1014e3dd86910dae1fb42d185470d4618e42dd958326a60f1413e83f70efa4dacabe811b166a1c0c029930f02fe162422a961100e606d45e880c903223e4c00283692dce033400cc01908de078c06387c7127e24dc480917f03ee0ecc61a40cd83c6080c0ef801908de23fc06640738a8e1b5c9a9877d0f76003c028812f00be0dbc8bb80730461046e3f685a32b061b5c9a983c526d655f4176832b055a0534002403f807e52ec0be837481ef001c3be877b001e4bacb6e81ef02be0092078c005032e02b408a800f03de05840cc83a3000205dc60e81c3037624a481040e5903234d206bc1ef039a5eb2066cccb19160a1467d40c78e7a1d12060c13106e5022637a808880cf017c033408d8bc22184060408b82da0594805402582d200947b481bf2015010602085f50561010681a90e51f4e43ec7159112805f1efc0d9402183de04543f6800f051a1efc04583e5077602340108701057e208c377810b005e20cc7638125193d008604583bb011a490c08a87ed001e044401080410dda1b6406083a5027a176c2ec80d717b1010614687bf01e2031a010c08b011a0f9408a87ed0d760a343df80210dda212431c810b005e20cc2f083a50ef20102017c00f005e030416b8570804304543f680c70d2e1ba436c8021018247f41d287790192524c2958148818f0ef435d81150f7e18e4210962d0f3a1e4c43585530b72067a046c3bb07ca1aec08a828d0f7e022423082090d2e023407296272602020415197c7106606c2046c3210bca422c151837881171efc045846127360332045c1150fda1aec00780f7024a031c9bd811d07861a1c1b9808b011a1072045d1f72cbe022c01040f7801e415c063c1150fda003c07b80c727360672063c28d018e470a07bc2110bb607e455540c7878604543f6828d0f7e10744e883210c2603dc078962d018e21aa08ac213022a050c1d18001001e04d40f7811a826b050c00083a3022a04d449480ad027104d60078135149206e4b678f9a8373071c0e08f76826b04d40e381c51ec9046e0dc81c10729045610981150426003c0a1811b116e0e8c00081ef267d027604e85072c29046e08d81d90229046e10a8213001e050c0b083a300020a343df8aa103de4cfc2d3942f09d607ac380811a83d72cb42a381ea842b050c1d18001051a1efc009800f03de058408a83ab267e2cb42d3942f0a8e23d40f584ea842703bc09c421184222a8208ac3bb0f7e118408a4209851a1efc41386132601050e35d83e504124cec0a1813884130a341f291c3064206742088138833b0a341f291c3033a10720e1c00f1f3206fc0e19067269e408206cc0d9199108163be91fd03cf151c1e68004825f069c82b40a3817e16d43de83e281370eec02c4083874e17248754005825e07bc002406193b2003c03081e9024a028c05540058106026c097800503ce07fe4ec800f023a47440538461023e0c72041c09b025e2764002800f03ce020c55f846120ad020e097808308321fb41d14083800a026c0978083075610643f68000810700140f3809b025e003c45b811f010506a60df8f5b03523bc20f8d493239e052406441eb81e22ba4b454169804a07040e38f60827b003c65c85ef19ed0016002812f001e2a842e78a9e800b00345488a75066202ec3de813d02321d241e881eb0dae2a84002809b07ee05a418d8a65074600049cd910f0f0200a20f5ca9114ea04bc08c83d10e920034198800f15562a9c20182a0827b04bc0f7400d801a02ea097c0131462069c54880bb027a5d3c538812f150504f60098119152228c45558d3b150504be08c8749159500363bc800c8207151cbf1949280e71b5c3dd861308422d42000c13d025e00041fb8bf9040a01cc7dd81a7196e4e7449b917f260501ce44588c100e6175453f40738002040c36b888b1182151c03985d90bce0324430412f940223042e7888a8003040cbee810314fe000400397ac80032fe41028fbb000232da081c103027a2304b7485db19e5040eb748bf9117604f4081406f978a07ac3f68bcf025e24dc0f8806f032e07ee2e68346825f04bc5388013278e4d045ab89df178d07ae0f580ef179d07ae3ee8138826f017c09b89c881af) (q (ReplayFast.packedGroup 6 0x21ac1b886f701b5023603e811f083a0f141e183bb0272276404c8301033e03347cb8313040e02343bc82d70a8e0d82046c3890d660232066c07d023e02640cf89d1027d01f61dd89d9019a118403e8edc819b27441e2802113b2024c066807d821601f406440cd88ae51a2049c3f7001e03ac517809301e6465a000c3a3000201740bb910e802f001409880171db902ee1b98e331bee05ac6dd40b78032045a058ce4f0655029e1dc8417051204c2030c79f00c100f67ff9141227e431487f8fab007a05c4246825b01fa35b203dc0cd258d01e6695832680cf153408b40618f2a4a7c08b87bd0241014e2da8116807f15c476e40338f4e45aa016c5790aee03ec016402f896a1ef420b83e10202347a016c7bd0b6a060a014c00d173e106403084611771005625a87bd006616d400a86e1000a00a400583e10c26249414a8131020d00560178019006600543de851f007e00b420f80051aee01e2016c00f083e169c012802d2602118485e403f805e006401985b5002a12d401480530bfe1e4c2d3800f00fa00fc6c593010049014e0148021001e1ef402e8177083a047498084612c4e42f2017c0330b6a00540338053005206640cd84b50f7a147c3bc802f08c205244748102805f0064007807b0f3e00bc4d18fe7004901ee0cd87790332008425a851f2d6a524c47481492bea01fca5840538ac60064007800d0f7a147c00290ad00be107c1a980790f06002c3bc80530206024c04c8e6d01760e944e486fd06ba03b40d48055210e56e40888b23047e05bc17e8dd52bd901e600788f500aa55f405893190049019e00c8033096a1b84002805f0f7a04e435c86db0ef22022019c00d0026017c00a84b500321ef428f8139001600cc0cb8035054e019c8c387592b061e9c3ca807b0b6a06541f18369041a0ce407281dd0c26091cb2492ad21621b6440f85e880cf015401d86131c0900d60cb813900160034009805f096a1ef43bc89a3032a0c5485b803527de0e448c280a7186201a437486fd0ce228940f8806b11a500d60ca800d002604e402f89a3062a42dc19c81910a8e065cac187a70b42167c1d280351c0a2ee4aa684e9250e11a201ac3e1064a347a019c0190d7204e425a87bd0a3e00cc0cb8779082e5e9c17b83e10f4e347a019c0190272002c006801300be005425a851f00661d64ac187a70f2a01ec0cb819506d2105c05b80e480670a9c3de81970076184c20b40158032147c03381ef0066073409c800b1712307c00681ef0026534c0cb801502620dcc69a872b00f100560f781970272002c5c48c1f001a004c15394d3096a1ef43098e0513ba068c956800d03de004cb348b89183e0a9c0da84b50f7a1854084837b1a7a11e407d84e9036e06bc00a8823008100ce0f79451006a00cc1bd40678a3e03740338547001a07bc00981c92ca64fbcb5a8b0880cf151c25a81ef032e0724b29813127de5ad42c086c72ec2019c7c3816b09e5037610080cb0a8e003425a81ef032a004c0e4958308f655eca1580370ef216247c38148805b00b400740cd838a048a05dc1b5001a00949bd81e8801b033405d87dd153e2a8400680dd0589003605d80cd153e2a8400680dd832e076a066caa10b9a02ee05d800d037902ee5558aa10032366c5558019153e2a8457285cf001d02e617a80b9000a02ec1cc81ef295203bc05640bb800a4c149a283b481730bd408681f5295250dc0c083730e565eb4056c139013b1bf4b8e4081800a232c39a811f06e501ce002813102e900fe007841d005b589c0124029803204e200fc6d701de00643dd800500be007c3bd944117a200a409886bb0f8500a600280190dae0dcc1b7941d2dce1bcc465401f81de001402f87ed00321b5c3dd801f06e60cb439597ad07ee00a40168edd017e1ae43cc402d9522046453289bd154d00a635d88ca803f03bc00280190dae04c435d801f11960dd200fc0ef02621aec002805f0fda006436b87bb04420b1c15c82272a2a58b400f87e30f85007e0ee891d013900663f680190dae007c01487e72882001c016923d2ee6456401f805b21d5019eb29976103c900fe01486d7005a5dcc351868f003e1fb447a80190f76049430a815d00a2433a016c6d700521f9c003872b003e1fb40338125297605740be80c91476001401f802d06e5019e3f686d700521f9c395800700ce1ca4a20801f11ea006406480050176030c51d8073010202b40fe8071007615040ff84dd0a6a0dec23c8b36815b1b5c3f38007000a030c03980810f7616dca2087ed0cae02542f480ac81031caca39896b06ed01ce3dd86d70c7228ec2db87e7000e1c6ca2087ed10320adc41182b30cae0a2c2f480f706f60774b248445295e585404086730e05019eb2980c9000a5d845848a3b06ea00b6159881880530bd400c87ed11ea00a436b813f0f761f8c0168005018601ca016c6d70fda23d400f8029027e032401690eb0fda019a056d0eb00cf17442a2402985ea00a2028c6230f0e101a014d67100521fb447a80190dae1eec86787e30dea18e402884110782001419c805f0a3a16e442480b903fa059c1b54051a19e1bd40078051145d00a6705801f8fda006436b93531256075c00f807f00ce03c200fc6d726a6006449581d70a8e5d343f688f52a6e007c01485bb027e2d42014c5b7096a12ecbed90ce803f) (ReplayFast.packedGroup 6 0xb600a80090036007c153802300223b42011c02903b2008a014c017000a00a433882672e3a0dd2014c017000a3e1433381728047105c36d8017000a0c24af980a700760dcc37d971c803f005c002805f0ef24614379866703da1ba437e801f082e075c0ec80df1485007e002805f002e46143bc86fb0dfa1ba4333801107aa1bcc069801f024a075408996f10f7a151c1e6809500d6055c1b7401f800a017c00b918500220f5433381dd01aa04aa00dc009002a004400b800500be292417a810929a647340fa810f00360a9c3bc9185009618cc37986e90f31006e0da8017000a006c1b9971d0cce07b40368040803704c40f292430a2e38140204009802a002400881e50036007c1bd85b70b6a4b0c0d5401f822e006e00a801700120e9415381e5009100560f780248013001400b81b50012005476e8a4905ea0424b0c94a929a600cc70289dd17350056002837306720cec1e096f08013005c3d3800506de00441b9873706761e3419c811706f64b0c2d281950192005400f801b232600b42b1800928562ba401780348013001400b86b906e61cc41b780110f060d0c279870109722124b0c8db50442234c1d58e5b00e20b64794833f070600240a78882803f13a426e80dd00f1004600b8005010a01fc1cf8011026257d400f8d3506e61fb4335833b2e3a062476e8025022e03240ca8368803f007c03f80112bea04c40388017000a0e7c0428087023e06040c281790fda009405980230052014c08b85b7028a03240188195080e0a9c85e8ce5194221c40f984690c4a1e8c11590d48053021c00b801100e204c40c081850fda009401180290149008e35a86b90192114c8598bf7225d007e37b80110262001400b839f00be007c0c287ed00e202e4056837101660094b6586db0102268c1538389194207cc2db804f0dfe03e200fc0112d961b6c0988071017201fcafa8017000a0e7c0428d3506e634347f080730d6a1fb405688cb0b6e0bdc0bf82f903b9004600f86fd007e007c00b8005073e008cb8e8051030205e4008405186ea0ae41b94023800a007c1908051231e59a400b839f0312061435d803f004a0c8470294db000a1bbc02d81171196008c0b592c680b71bbc3de837b097e208c0358bb880a3005c002839f010a017c95686670eee30ac4ee401f8d7600fc00b8005073e021402f801f255a199c36a877717ca58b43d78189030a013c08b88cb01761e62027c7bd00a100fe3f68016803f007c03f8017004a00fc0bf804f022e0324858866f22f5013e00f803f000a021400b839f030a3e14b3480250b420a9c024c3c1035900fe00f80250d76005c002839f010a00a41538011024a07540eb94bb144a381402a8d7d0dda1bec3c6871d2e3a01dc16383748023009435d8029054e005c002839f00fe063408f8031007e045c0088734807f00c40128005032a00fc702841703ba038c02a8d7d0a5a032201fc415045d00c601286db0db245ea014c017000a0e7c02f8779230a055431986e900961e6200fc017000a0e7c03f808514920bd40c48181021207bc3f68f85036a062c26c9669003e04ac1ff814a803f005c002839f036a1fb40c584d90d760a9c0208b9b0dda1beca35971d041e0dd415980510f9602fa00bc005002e292409c801901ae04240f78b8929a65d8401888cf0e561df43bd81cd171e11dc125801f03020dd458481310572490c08b80490eae016c5d3401f82720064467801729a6035c3bd824b171200c43be8477171e07bc0e697610212292400291cd1d36007c03881310e96056c04b8ba6803f005c09c81f5021e473406b877b0e565d84a698b890dae00643dd80050d7658b439a8673023e4e9200bc139016e006401888f50dae1eec002805f0052433c01f80170d761cd431c88cb024a04b4360801e807f560c86740298dae00643dd8029023e1bd439a401f8582007c23d40298dae001402f80190f7600c400b86bb0f321df404188f4803f00640d082c102d6007a012c03f083200fc014811f23a24dec012800e805300fc20c8029007e27640078025009e017407088f480bb013c01f81a1001e00a44ec802508c201ec2db800503c21f7c02e80ab17723f148058363009a411c031808b1cd603d412d806080c72764918962705de209c0984061a08e0bf44ec8461000a0d0c85683110d5650fc4dc82d920a23f4c062813080bb00fc5cf404f807e0684007802913b20094230807b0b6e474409680052dba026418a810706ea04c430982b31066039a014c03f2dba0684a17812524ce169c9758087013e00a409886bb1066033c36a847529261de409c4029807e2764014403f809e01f409c8021001e018401292670b4e01fc3bc95f5007e07a402e8063022d0186027807d02722764007846100c2023c03d8117011202644ec85b50b6e023433e80e70db2101c38183c710d5023e04c812524ce24a40cf807f05261914b1d4061813204e434786b90de60184a178125262651ac063819e80c31ae44ec8461009e01f400780c900f5013e09c800f26f6013c0308145011d02364ec96270dee0be2027c11f001e4dec03e80250132067c09c808d004227647cb82e70626051c02e805f009e1e5405a408d801e1024054407d80fa4dec08f841d13a20f0c1dd813900422764007808d20ae05dc0e8809b0056433c029896b017a))) (q (ReplayFast.packedGroup 5 0x2ba00bc007000a0a9c0048197002e1bec3d381d2802f001c00280ef002217fc0cb818f002e006a00ec05f043e579a00dc42d217617c200bc0050bfe065c0c786f50dda016400ad68d11e500460038779000a03bc15381970359000e0048005000e03bc0cb83370f7e0eec01580030ef2003e08b8388800700142ff8053000e0014206806f013607640eb83bb07ee1e0c00480ef036a0cdc3df90cf071207442b1836b2e5244d489b90331f4a058c0a891030a0212342cd90e1046a000a005c009000a00e427e80670711001e02f8009000a1efc00780250032001c021965f23ee154c05f803901325eb40498dc9145d002617a80110012043c0f794370015004672186ef000a1bf4a54810d2ca607bc0098057039603bc19b89af0162393c1df830f02e604e2004c00903de002eb2980050026065c0e583cf00de0cdc08b83751dbe1d5a004d653000a1efc00e818704da032c19b917128b637648b58d1f2bee470c1e5836303de063c0cb80ef00de58c408b80090eae09ac126824726ae1a1432080370f062094ad286a70aa2158c0058ced19a6049c022951c8017002c00885e3068d00462eb803c801703640fd821d008e2df2002c005023e00440a040098d7213d2002c03f002a004400b800500be0024005868d0d2a1a7c392872f0f7a233c3d587a90036007c6098703054e012c2bf81d527aa008c05f84f9255a19a41928db08047002c34f801f007e005400480170f56304c153804b03aa4f543de8125034a1a3434a87a90e06390c00d87252d2e3b740168022803f006c00587bd0e4a00fc0048017000a009c26580230e2203240168edc803700fc004801700161eac3de872f002a0014b7881252d6a0a9c609802724e1002e01f8009002e001402f801f0052006c017800b148d006e36d80170d72002c00d402f819200bc01f8009003e00b4002805f0052154c36d80111dba082c17a91cd03ea03440d2402f807e002400f802d002a00440648edd05ea04248e681f511fa09041e085f0805b001409883630bc9007e01f8009002a004400b800500be381420b801f004e132c49889f50e223b449638bb90ef20d5c051401f807e002400b80290016007a014c03f00121e5c00b401f800a017c2a98a47034a028404c93d500461ae400f4023802e001401f8009073a233c12392ad082e381405f92c70be229245c480cb2ef9007e002805f0aa6291c46781170959006e00b871f0e69002600b80090036027400280510181006e00b800900524ab400a801b003e0a9c008958f000a008c016802f07aa00c438e971d01860dd41b9870302620acc8458599126100be082806d00a9) (q (ReplayFast.packedGroup 3 0x5200dc005000e002400b87010dfa1bdc37780110006065c0c9833700be1efc08b84fd02520a0400e840707960e9400f40178022000c0048005000e065c19b805f0f7e005c08b812905020f2c1d2801b0df619ac034801f894e433c6648cef16e2019467186ad0089006e00b8005066e000c008805f05020e9400381970012064c27e81170ac61e0c4e4956d06c6006c1e791e728ba0754aaf8709185e25ec3858e7d1eae3c2c09190cf009a3a1200dc05f13920d8cab68005032613f400e83a5066e1efc0948783001204dc31786d5246e190c33484e7298a12f485a8c2f02a603a449880ff00ea24d47ab8123009a) (ReplayFast.packedGroup 2 0x3400280090006004c0128019022e001c08a8000800f002400180130fda0092001c009000a1efc19b8003022a0f9401580210fda065c048800e8007001400380ef0272001400380ef031e064c00180110bfe005c00d8015000a0cdc3df94b50056002a00ac6f70dde00142ff8197031e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38714 : (runProg 6 (evenMask 217) (s38714,get4 s38714 0) p38714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h77 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,(R Z7163 u46 46),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z4452 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R (R Z5346 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6190,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3579,Z7453,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R Z4797 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z6494,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3789,(R Z7663 u46 46),(R u68 Z365 68)⟩,⟨Z1172,(R Z4955 u91 91),Z1172,Z1172⟩,⟨(R u47 Z1986 47),(R (R Z5644 u32 32) u96 96),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u128 (R u120 Z2905 120) 128),Z6738,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4138 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1347,Z5135,Z1347,Z1347⟩,⟨(R Z2237 u111 111),(R Z5822 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3050 u91 91),Z6941,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3390,Z7238,(R u65 Z21 65)⟩,⟨Z901,(R (R Z4561 u106 106) u112 112),Z901,Z901⟩,⟨(R u1 Z1663 1),(R Z5397 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6310,Z2602,Z2602⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3632,Z7477,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1088,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z1088,Z1088⟩,⟨(R u68 Z1862 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z6537,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,(R Z7723 u46 46),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),(R (R Z4990 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2032,(R Z5671 u106 106),Z2032,Z2032⟩,⟨(R u121 Z2933 121),Z6791,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z4294,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2278,Z5974,Z2278,Z2278⟩,⟨(R u128 Z3091 128),Z6995,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3471,Z7398,(R u4 (R u1 Z39 1) 4)⟩,⟨Z944,Z4638,Z944,Z944⟩,⟨Z1735,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2658,Z6370,Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3691,Z7526,(R Z279 u78 78)⟩,⟨Z1117,(R Z4858 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1917 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),(R Z6586 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3878,(R Z7787 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1282 u91 91),Z5023,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2091 57),(R Z5725 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2949 57),Z6839,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4362 u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1484,(R (R Z5238 u32 32) u96 96),Z1484,Z1484⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6042,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3158,Z7071,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3530,Z7429,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R Z4752 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,(R (R Z5472 u91 91) u106 106),Z1790,Z1790⟩,⟨(R Z2692 u56 56),Z6430,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z329,Z3735,(R Z7593 u46 46),Z329⟩,⟨Z1137,(R (R Z4886 u78 78) u112 112),Z1137,Z1137⟩,⟨Z1963,(R (R Z5624 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2845 117),(R Z6673 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1322,(R Z5094 u91 91),Z1322,Z1322⟩,⟨(R Z2162 u46 46),(R (R Z5771 u106 106) u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3000 57),Z6902,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z762,(R (R Z4426 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1521 u32 32),(R Z5296 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u47 Z2414 47),Z6122,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R u128 Z3242 128),(R Z7114 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3355,Z7192,(R u1 Z8 1)⟩,⟨Z864,(R (R Z4462 u32 32) u96 96),Z864,Z864⟩,⟨Z1572,(R (R Z5351 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6202,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3586,(R Z7457 u46 46),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6501,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3797,Z7689,(R u68 Z372 68)⟩,⟨Z1178,Z4968,Z1178,Z1178⟩,⟨Z2009,(R (R Z5651 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u57 Z2917 57),(R Z6744 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4202 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1364,(R Z5154 u106 106),Z1364,Z1364⟩,⟨(R Z2241 u111 111),(R Z5841 u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3072,Z6965,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7244 u46 46),(R u65 Z26 65)⟩,⟨Z911,(R Z4578 u106 106),Z911,Z911⟩,⟨(R u65 Z1694 65),(R Z5402 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,Z6318,Z2609,Z2609⟩⟩,⟨⟨Z242,Z3641,Z7490,Z242⟩,⟨Z1100,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u53 Z1874 53),(R (R Z5592 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6546,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3859,Z7736,(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),Z5003,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),(R Z5690 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2937 121),Z6808,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z663,(R Z4314 u91 91),Z663,Z663⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5214 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2292 u106 106),Z5989,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3096 128),Z7004,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,(R Z7407 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨Z1750,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1750,Z1750⟩,⟨Z2665,Z6382,Z2665,Z2665⟩⟩,⟨⟨Z302,Z3707,Z7567,Z302⟩,⟨Z1121,(R Z4868 u78 78),Z1121,Z1121⟩,⟨Z1937,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1937,Z1937⟩,⟨Z2806,Z6606,Z2806,Z2806⟩⟩,⟨⟨Z512,Z3882,Z7806,Z512⟩,⟨Z1300,Z5033,Z1300,Z1300⟩,⟨(R u121 Z2123 121),(R Z5736 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z6844 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4370 u32 32) u96 96),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1495,(R (R Z5242 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u47 Z2402 47),Z6062,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7077,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3545,Z7435,(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R Z4763 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R Z5478 u91 91),Z1799,Z1799⟩,⟨(R u120 Z2698 120),Z6453,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z334,Z3741,(R Z7601 u46 46),Z334⟩,⟨Z1155,(R Z4891 u78 78),Z1155,Z1155⟩,⟨Z1968,(R (R Z5629 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z6694 u46 46),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4027 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1329,(R (R Z5116 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u47 Z2196 47),(R Z5782 u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3010 57),Z6908,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4434 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1535,(R (R Z5317 u91 91) u106 106),Z1535,Z1535⟩,⟨(R u47 Z2418 47),Z6130,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R u128 Z3291 128),Z7122,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7197,(R u1 Z12 1)⟩,⟨Z887,(R (R Z4466 u32 32) u96 96),Z887,Z887⟩,⟨Z1595,(R Z5379 u106 106),Z1595,Z1595⟩,⟨Z2560,(R Z6218 u46 46),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3594,Z7463,(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),(R (R Z5519 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z6513,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3806,Z7695,(R u68 Z379 68)⟩,⟨Z1182,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨Z2022,Z5658,Z2022,Z2022⟩,⟨(R u57 Z2922 57),Z6759,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4262 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1403,Z5164,Z1403,Z1403⟩,⟨Z2248,Z5895,Z2248,Z2248⟩,⟨Z3076,Z6973,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7252,(R u65 Z30 65)⟩,⟨Z916,(R Z4586 u106 106),Z916,Z916⟩,⟨Z1706,Z5409,Z1706,Z1706⟩,⟨Z2623,(R Z6334 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z250,Z3647,Z7504,Z250⟩,⟨Z1105,(R Z4844 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1900 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z6554 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z447,Z3863,Z7749,Z447⟩,⟨(R u57 Z1242 57),Z5007,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2062 120),(R Z5708 u106 106),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2941 121),Z6819,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4326 u91 91),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R Z1470 u13 13),(R (R Z5222 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2320 u13 13) u46 46),Z5998,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7023 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,Z7414,(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R (R Z4738 u32 32) u78 78) u96 96),Z970,Z970⟩,⟨(R Z1763 u106 106),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,Z6406,Z2670,Z2670⟩⟩,⟨⟨Z310,Z3713,Z7578,Z310⟩,⟨Z1125,(R Z4874 u78 78),Z1125,Z1125⟩,⟨Z1951,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2821 53),Z6630,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z518,Z3886,(R Z7823 u46 46),Z518⟩,⟨Z1311,Z5049,Z1311,Z1311⟩,⟨(R Z2131 u106 106),(R Z5753 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2973 121),(R Z6852 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z737,Z4378,Z737,Z737⟩,⟨Z1507,Z5255,Z1507,Z1507⟩,⟨(R u47 Z2406 47),Z6078,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u128 Z3197 128),Z7085,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3550,(R Z7440 u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R (R Z5491 u91 91) u112 112),Z1808,Z1808⟩,⟨(R u120 Z2710 120),Z6462,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3762,Z7641,(R u4 Z341 4)⟩,⟨Z1160,(R Z4903 u78 78),Z1160,Z1160⟩,⟨Z1972,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1972,Z1972⟩,⟨(R u120 Z2895 120),Z6722,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4070 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1336,Z1336⟩,⟨Z2217,Z5795,Z2217,Z2217⟩,⟨(R u57 Z3014 57),Z6915,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4441 u32 32) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5326 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2423 47),Z6146,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7129,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z7217,(R u1 Z16 1)⟩,⟨Z892,Z4520,Z892,Z892⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5390 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2585,Z6302,Z2585,Z2585⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3601,(R Z7470 u46 46),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u117 Z1069 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),Z5564,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z6519 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R Z7708 u46 46),(R u1 Z395 1)⟩,⟨(R Z1205 u56 56),(R (R Z4985 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2027 u111 111),(R (R Z5665 u106 106) u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2929 57),Z6784,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 Z644 77),Z4278,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R Z1419 u32 32),Z5191,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2266,Z5954,Z2266,Z2266⟩,⟨Z3086,Z6982,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R Z7261 u46 46),(R u65 Z34 65)⟩,⟨Z938,Z4602,Z938,Z938⟩,⟨Z1723,(R Z5425 u91 91),Z1723,Z1723⟩,⟨Z2645,Z6354,Z2645,Z2645⟩⟩,⟨⟨Z270,Z3675,Z7517,Z270⟩,⟨Z1113,(R (R Z4852 u78 78) u112 112),Z1113,Z1113⟩,⟨(R u117 Z1909 117),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6570,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z464,Z3874,(R Z7764 u46 46),Z464⟩,⟨(R u121 Z1270 121),(R (R Z5014 u106 106) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2078 u112 112),Z5719,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2945 121),Z6829,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z711,(R Z4346 u91 91),Z711,Z711⟩,⟨Z1475,(R Z5228 u112 112),Z1475,Z1475⟩,⟨(R u77 Z2339 77),(R Z6014 u46 46),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7048,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3503,Z7423,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R Z4745 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,(R Z5449 u91 91),Z1782,Z1782⟩,⟨Z2681,Z6416,Z2681,Z2681⟩⟩,⟨⟨Z321,Z3727,Z7586,Z321⟩,⟨Z1129,(R Z4881 u78 78),Z1129,Z1129⟩,⟨Z1957,(R (R Z5619 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6654,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3988 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1316,(R (R Z5075 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2151,(R Z5758 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z6886,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u77 Z745 77),Z4410,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1517,Z5267,Z1517,Z1517⟩,⟨(R u47 Z2410 47),Z6102,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3204,Z7096,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3568,Z7447,(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R (R Z4792 u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R Z5498 u91 91),Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z6478 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3778,(R Z7648 u46 46),(R u4 Z351 4)⟩,⟨Z1165,(R (R Z4924 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1976,(R (R Z5638 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u120 Z2901 120),Z6733,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z574 68),Z4120,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,(R (R Z5125 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨(R u121 Z3028 121),Z6936,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4446 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1564,Z1564⟩,⟨(R u47 Z2463 47),Z6162,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3331,Z7135,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7168 u46 46),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z4458 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1569,(R (R Z5347 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6193,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3581,Z7454,(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6497,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3793,(R Z7674 u46 46),(R u68 Z366 68)⟩,⟨Z1175,(R (R Z4959 u91 91) u112 112),Z1175,Z1175⟩,⟨(R u47 Z1995 47),(R (R Z5645 u32 32) u96 96),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 Z2908 120),Z6739,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4140 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1349,Z5140,Z1349,Z1349⟩,⟨(R Z2238 u111 111),Z5830,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3052,(R Z6942 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3412,Z7239,(R u65 Z22 65)⟩,⟨Z903,(R (R Z4562 u106 106) u112 112),Z903,Z903⟩,⟨(R u1 Z1666 1),(R Z5398 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2606,Z6312,Z2606,Z2606⟩⟩,⟨⟨Z228,Z3633,(R Z7479 u46 46),Z228⟩,⟨Z1090,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1863 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z6538,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,Z7733,(R u65 Z422 65)⟩,⟨(R u120 Z1215 120),Z4996,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2051 u56 56),(R Z5673 u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2934 121),Z6794,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z4302,(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5210 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5978,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3092,Z6996,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3472,Z7400,(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R Z4669 u112 112),Z947,Z947⟩,⟨Z1736,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1736,Z1736⟩,⟨Z2660,Z6374,Z2660,Z2660⟩⟩,⟨⟨(R Z280 u78 78),Z3692,(R Z7527 u46 46),(R Z280 u78 78)⟩,⟨Z1118,(R (R Z4859 u78 78) u106 106),Z1118,Z1118⟩,⟨Z1919,(R (R Z5607 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u117 Z2787 117),(R Z6588 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3879,Z7798,(R Z490 u106 106)⟩,⟨Z1288,Z5026,Z1288,Z1288⟩,⟨(R u57 Z2093 57),Z5729,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2950 57),Z6840,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4366 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u77 Z1485 77),(R (R Z5239 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6050,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7072,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3531,(R Z7430 u46 46),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R (R Z4753 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1791,(R (R Z5474 u91 91) u112 112),Z1791,Z1791⟩,⟨(R u120 Z2693 120),(R Z6434 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z330,Z3737,Z7595,Z330⟩,⟨Z1146,(R (R Z4887 u78 78) u112 112),Z1146,Z1146⟩,⟨Z1964,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1964,Z1964⟩,⟨(R u117 Z2846 117),(R Z6674 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z546,(R Z4008 u78 78),Z546,Z546⟩,⟨Z1325,(R (R Z5095 u91 91) u112 112),Z1325,Z1325⟩,⟨Z2189,(R (R Z5772 u106 106) u112 112),Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z6904,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4428 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1526 u32 32),(R Z5297 u112 112),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u47 Z2415 47),Z6125,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u128 Z3244 128),Z7118,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z7193,(R u1 Z9 1)⟩,⟨Z877,(R (R Z4463 u32 32) u96 96),Z877,Z877⟩,⟨Z1573,(R Z5373 u106 106),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6206,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3589,Z7459,(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),(R (R Z4810 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R (R Z5515 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6502,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3799,Z7691,(R u68 Z373 68)⟩,⟨Z1179,(R Z4972 u112 112),Z1179,Z1179⟩,⟨Z2010,(R (R Z5652 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u57 Z2918 57),Z6746,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4204 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,Z5157,Z1367,Z1367⟩,⟨Z2242,(R Z5842 u112 112),Z2242,Z2242⟩,⟨(R Z3073 u64 64),Z6966,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,Z7248,(R u65 Z27 65)⟩,⟨Z913,(R Z4579 u106 106),Z913,Z913⟩,⟨(R u65 Z1698 65),Z5403,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6322,Z2610,Z2610⟩⟩,⟨⟨Z243,Z3642,Z7492,Z243⟩,⟨Z1101,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨(R u53 Z1879 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z6549,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3860,(R Z7737 u46 46),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1229 u96 96),Z5004,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2056 u56 56),(R Z5691 u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2938 121),Z6809,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z664,(R (R (R Z4318 u32 32) u91 91) u96 96),Z664,Z664⟩,⟨(R Z1446 u96 96),(R (R Z5215 u91 91) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2293 u112 112),Z5990,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 Z3097 128),(R Z7005 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,Z7409,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),Z4722,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1760 u106 106),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z6386 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z303,Z3708,Z7568,Z303⟩,⟨Z1122,(R (R Z4869 u78 78) u112 112),Z1122,Z1122⟩,⟨(R Z1945 u46 46),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z514,Z3883,(R Z7808 u46 46),Z514⟩,⟨Z1302,Z5035,Z1302,Z1302⟩,⟨(R u121 Z2125 121),(R Z5737 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z6846,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4371 u32 32) u96 96),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1500,(R (R Z5244 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u47 Z2403 47),Z6068,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3183 u46 46),(R Z7078 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3546,Z7437,(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R Z4765 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,(R Z5482 u91 91),Z1802,Z1802⟩,⟨(R u120 Z2703 120),Z6454,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3750,(R Z7619 u46 46),(R u4 Z335 4)⟩,⟨Z1156,(R Z4893 u78 78),Z1156,Z1156⟩,⟨Z1969,(R (R Z5630 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u120 Z2891 120),(R Z6696 u46 46),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4031 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1330,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1330,Z1330⟩,⟨Z2198,(R Z5787 u106 106),Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z6909,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4436 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1544,(R (R Z5320 u91 91) u112 112),Z1544,Z1544⟩,⟨(R u47 Z2419 47),Z6132,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7123,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,(R Z7198 u46 46),(R u1 Z13 1)⟩,⟨Z888,(R (R Z4467 u32 32) u96 96),Z888,Z888⟩,⟨Z1599,Z5382,Z1599,Z1599⟩,⟨Z2576,Z6226,Z2576,Z2576⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3595,(R Z7464 u46 46),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u117 Z1064 117),(R Z4818 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6514,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z384,Z3809,Z7699,Z384⟩,⟨Z1183,(R (R Z4982 u32 32) u96 96),Z1183,Z1183⟩,⟨(R Z2024 u111 111),Z5661,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2926 57),(R Z6760 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u77 Z639 77),Z4266,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1404,Z5171,Z1404,Z1404⟩,⟨Z2254,Z5914,Z2254,Z2254⟩,⟨(R u128 Z3083 128),Z6976,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,(R Z7253 u46 46),(R u65 Z31 65)⟩,⟨Z917,(R Z4593 u112 112),Z917,Z917⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨Z2634,(R Z6336 u46 46),Z2634,Z2634⟩⟩,⟨⟨Z251,Z3649,(R Z7508 u46 46),Z251⟩,⟨Z1107,(R Z4846 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1903 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6556 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z459,Z3866,Z7754,Z459⟩,⟨(R u57 Z1248 57),Z5010,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2066 120),(R (R Z5710 u106 106) u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2942 121),Z6823,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4330 u91 91) u106 106),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R Z1471 u13 13),Z5224,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2326,Z6002,Z2326,Z2326⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7038,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,Z7418,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z4740 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2674,Z6409,Z2674,Z2674⟩⟩,⟨⟨Z315,Z3719,Z7580,Z315⟩,⟨Z1126,(R Z4875 u78 78),Z1126,Z1126⟩,⟨Z1952,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2822 53),Z6634,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z523,(R Z3976 u78 78),(R Z7833 u46 46),Z523⟩,⟨Z1312,Z5055,Z1312,Z1312⟩,⟨Z2138,(R (R Z5754 u106 106) u112 112),Z2138,Z2138⟩,⟨(R u121 Z2974 121),(R Z6859 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,(R Z4382 u106 106),Z739,Z739⟩,⟨Z1508,Z5259,Z1508,Z1508⟩,⟨(R u47 Z2407 47),Z6082,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u128 Z3198 128),Z7087,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3563,Z7442,(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R (R Z5492 u91 91) u112 112),Z1813,Z1813⟩,⟨Z2716,Z6466,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z345 4),Z3763,Z7643,(R u4 Z345 4)⟩,⟨Z1161,Z4905,Z1161,Z1161⟩,⟨Z1973,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1973,Z1973⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6725,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4071 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,(R (R Z5121 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2219,(R Z5796 u112 112),Z2219,Z2219⟩,⟨(R u57 Z3015 57),Z6933,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4442 u32 32) u96 96) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1551 u78 78),(R (R Z5327 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u47 Z2426 47),Z6150,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3317,Z7131,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,Z7221,(R u1 Z17 1)⟩,⟨Z895,(R Z4528 u112 112),Z895,Z895⟩,⟨(R Z1603 u96 96),Z5391,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2598,Z6304,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z213 65),Z3602,Z7472,(R u65 Z213 65)⟩,⟨Z1070,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1070,Z1070⟩,⟨(R u68 Z1857 68),(R Z5569 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6526,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3835,(R Z7714 u46 46),(R u1 Z396 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4986 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2028 u111 111),(R Z5666 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2930 121),Z6787,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4282,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R Z1420 u32 32),(R Z5193 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,Z5958,Z2267,Z2267⟩,⟨Z3087,Z6983,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3456,(R Z7274 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,Z4604,Z940,Z940⟩,⟨Z1726,(R Z5426 u91 91),Z1726,Z1726⟩,⟨Z2647,Z6358,Z2647,Z2647⟩⟩,⟨⟨(R Z275 u78 78),Z3677,(R Z7518 u46 46),(R Z275 u78 78)⟩,⟨Z1114,(R Z4853 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1911 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6578,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z466,Z3875,(R Z7772 u46 46),Z466⟩,⟨(R u121 Z1271 121),(R Z5018 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨Z2946,Z6830,Z2946,Z2946⟩⟩,⟨⟨(R u47 Z712 47),(R Z4350 u91 91),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u77 Z1476 77),(R (R Z5235 u32 32) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2342 u111 111),(R Z6016 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7049 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3505,Z7424,(R u4 Z143 4)⟩,⟨(R u4 Z982 4),(R Z4746 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,(R Z5451 u91 91),Z1787,Z1787⟩,⟨(R Z2689 u56 56),Z6418,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z322,Z3729,Z7588,Z322⟩,⟨Z1134,(R Z4882 u78 78),Z1134,Z1134⟩,⟨Z1959,(R (R Z5620 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6658 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z541,(R Z3994 u78 78),Z541,Z541⟩,⟨Z1317,Z5076,Z1317,Z1317⟩,⟨(R Z2157 u46 46),(R Z5763 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2981 121),Z6892,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z748,Z4414,Z748,Z748⟩,⟨Z1518,(R Z5276 u106 106),Z1518,Z1518⟩,⟨(R u47 Z2411 47),Z6110,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3209,Z7097,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3569,Z7448,(R u68 Z166 68)⟩,⟨Z1018,(R Z4793 u78 78),Z1018,Z1018⟩,⟨Z1817,(R Z5502 u91 91),Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R Z6480 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3780,Z7654,(R u4 Z352 4)⟩,⟨Z1166,Z4926,Z1166,Z1166⟩,⟨Z1977,(R (R Z5640 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6734,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4127,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1342,(R (R Z5126 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2230,Z5804,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z6937,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4448 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1565,(R (R Z5343 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2472,Z6174,Z2472,Z2472⟩,⟨Z3333,Z7139,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z7190,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4460 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1570,(R (R Z5349 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6194,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3583,Z7455,(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),(R (R Z4802 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1828 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6498,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3794,(R Z7678 u46 46),(R u68 Z367 68)⟩,⟨Z1176,(R Z4961 u91 91),Z1176,Z1176⟩,⟨Z2004,(R (R Z5646 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u57 Z2914 57),Z6742,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4166,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1358,(R Z5148 u106 106),Z1358,Z1358⟩,⟨Z2239,Z5836,Z2239,Z2239⟩,⟨Z3062,Z6944,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3413,Z7242,(R u65 Z24 65)⟩,⟨Z905,(R (R Z4563 u106 106) u112 112),Z905,Z905⟩,⟨(R u65 Z1689 65),(R Z5400 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6314,Z2607,Z2607⟩⟩,⟨⟨Z230,Z3635,Z7481,Z230⟩,⟨Z1093,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1864 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z6541,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3854,Z7734,(R u77 (R u65 Z424 65) 77)⟩,⟨(R u120 Z1218 120),Z4997,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2052,Z5677,Z2052,Z2052⟩,⟨(R u121 Z2935 121),Z6795,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4306,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5211 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5982,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3093,(R Z6997 u46 46),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3473,Z7401,(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R Z4672 u112 112),Z956,Z956⟩,⟨Z1739,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1739,Z1739⟩,⟨Z2661,Z6378,Z2661,Z2661⟩⟩,⟨⟨Z281,Z3694,(R Z7535 u46 46),Z281⟩,⟨Z1119,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1119,Z1119⟩,⟨Z1924,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u117 Z2788 117),Z6594,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3880,(R Z7799 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1291,Z5028,Z1291,Z1291⟩,⟨(R u57 Z2095 57),Z5731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),Z6842,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4368 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u77 Z1487 77),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6054,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R Z3180 u64 64),Z7073,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3540,Z7432,(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1793,(R Z5475 u91 91),Z1793,Z1793⟩,⟨Z2694,Z6442,Z2694,Z2694⟩⟩,⟨⟨Z332,Z3738,Z7599,Z332⟩,⟨Z1151,(R (R Z4888 u78 78) u112 112),Z1151,Z1151⟩,⟨Z1965,(R (R Z5626 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u117 Z2847 117),(R Z6676 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4016 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,(R (R Z5102 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2193,(R (R Z5773 u106 106) u112 112),Z2193,Z2193⟩,⟨(R u57 Z3002 57),Z6906,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z780,(R (R (R Z4430 u32 32) u96 96) u106 106),Z780,Z780⟩,⟨Z1531,(R Z5313 u91 91),Z1531,Z1531⟩,⟨(R u47 Z2416 47),Z6126,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R u128 Z3246 128),Z7119,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,Z7194,(R u1 Z10 1)⟩,⟨Z882,(R (R Z4464 u32 32) u96 96),Z882,Z882⟩,⟨Z1593,(R (R Z5375 u106 106) u112 112),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6210,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z175,Z3591,Z7461,Z175⟩,⟨(R u117 Z1058 117),(R (R Z4811 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),(R (R Z5516 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6506,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,Z7692,(R u68 Z377 68)⟩,⟨Z1180,(R (R Z4979 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2013,Z5655,Z2013,Z2013⟩,⟨(R u57 Z2920 57),Z6754,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z595,Z4252,Z595,Z595⟩,⟨Z1394,(R Z5158 u112 112),Z1394,Z1394⟩,⟨Z2243,(R Z5852 u112 112),Z2243,Z2243⟩,⟨(R Z3074 u64 64),(R Z6967 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,Z7250,(R u65 Z28 65)⟩,⟨Z914,(R Z4580 u106 106),Z914,Z914⟩,⟨(R u65 Z1700 65),Z5405,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6326,Z2611,Z2611⟩⟩,⟨⟨Z248,Z3644,Z7501,Z248⟩,⟨Z1103,(R (R Z4842 u78 78) u112 112),Z1103,Z1103⟩,⟨(R u53 Z1881 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2760 53),Z6550,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3861,Z7739,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1235,(R Z5005 u112 112),Z1235,Z1235⟩,⟨(R u120 Z2059 120),(R Z5692 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2939 121),Z6813,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z666,(R (R (R Z4320 u32 32) u91 91) u96 96),Z666,Z666⟩,⟨Z1447,(R Z5217 u91 91),Z1447,Z1447⟩,⟨(R (R Z2294 u106 106) u112 112),Z5992,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3098,(R Z7018 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,Z7412,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),Z4726,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1761,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1761,Z1761⟩,⟨Z2668,Z6394,Z2668,Z2668⟩⟩,⟨⟨Z304,Z3710,(R Z7574 u46 46),Z304⟩,⟨Z1123,(R Z4871 u78 78),Z1123,Z1123⟩,⟨(R Z1948 u46 46),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2819 53),(R Z6614 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z515,Z3884,Z7810,Z515⟩,⟨Z1305,(R Z5041 u112 112),Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z5745,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z6850,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4372 u32 32) u96 96),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1505,(R (R Z5245 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u47 Z2404 47),Z6070,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7080,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3547,Z7438,(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z4766 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R Z5483 u91 91),Z1803,Z1803⟩,⟨(R u120 Z2704 120),Z6458,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3754,Z7633,(R u4 Z339 4)⟩,⟨Z1157,(R Z4895 u78 78),Z1157,Z1157⟩,⟨Z1970,(R (R Z5631 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6716,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4039 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,(R (R Z5118 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u47 Z2207 47),(R Z5789 u112 112),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3012 57),Z6912,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4438 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5321 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u47 Z2420 47),Z6138,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R u128 (R u120 Z3295 120) 128),(R Z7124 u46 46),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,Z7200,(R u1 Z14 1)⟩,⟨Z890,(R (R Z4468 u32 32) u96 96),Z890,Z890⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5383 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2581,Z6294,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3596,Z7466,(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R Z4825 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),Z5533,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R Z6517 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z387,Z3823,Z7700,Z387⟩,⟨Z1185,(R (R Z4983 u32 32) u96 96),Z1185,Z1185⟩,⟨(R Z2025 u111 111),Z5662,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2927 57),Z6781,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u77 Z640 77),Z4270,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R Z1415 u32 32),(R Z5175 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2256,Z5923,Z2256,Z2256⟩,⟨(R u128 Z3084 128),Z6977,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7259,(R u65 Z32 65)⟩,⟨Z922,(R Z4596 u112 112),Z922,Z922⟩,⟨Z1718,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1718,Z1718⟩,⟨Z2635,Z6342,Z2635,Z2635⟩⟩,⟨⟨Z254,Z3651,Z7510,Z254⟩,⟨Z1108,(R Z4848 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1905 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6561,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z461,Z3868,(R Z7755 u46 46),Z461⟩,⟨(R u57 Z1254 57),Z5011,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2068 120),Z5717,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2943 121),Z6824,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z705,(R Z4334 u91 91),Z705,Z705⟩,⟨(R Z1472 u13 13),Z5226,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u77 Z2328 77),Z6006,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7042,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,(R Z7419 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z4742 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5445 u91 91),Z1765,Z1765⟩,⟨Z2675,Z6410,Z2675,Z2675⟩⟩,⟨⟨Z316,Z3725,Z7582,Z316⟩,⟨Z1127,(R (R Z4876 u78 78) u112 112),Z1127,Z1127⟩,⟨Z1954,(R (R Z5617 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6638 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z526,(R Z3986 u78 78),Z7835,Z526⟩,⟨Z1313,Z5056,Z1313,Z1313⟩,⟨Z2140,(R Z5755 u106 106),Z2140,Z2140⟩,⟨(R u121 Z2976 121),(R Z6874 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z742 77),Z4386,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1509,Z5260,Z1509,Z1509⟩,⟨(R u47 Z2408 47),(R Z6086 u46 46),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R u128 Z3200 128),Z7090,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3564,Z7444,(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R (R Z5493 u91 91) u112 112),Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6470,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3775,Z7646,(R u4 Z346 4)⟩,⟨Z1163,(R (R Z4908 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1974,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1974,Z1974⟩,⟨(R u128 (R u120 Z2899 120) 128),Z6726,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4072 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,(R (R Z5122 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2223,(R Z5800 u112 112),Z2223,Z2223⟩,⟨(R u121 Z3026 121),Z6934,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4443 u32 32) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5340 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u47 Z2459 47),(R Z6154 u46 46),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3319,Z7132,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,(R Z7223 u46 46),(R u1 Z18 1)⟩,⟨Z897,Z4552,Z897,Z897⟩,⟨(R (R Z1604 u91 91) u96 96),Z5394,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2600,Z6306,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z214 65),Z3613,Z7474,(R u65 Z214 65)⟩,⟨Z1076,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5571 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6533,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3837,Z7718,(R u65 Z415 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4988 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2029 u111 111),(R Z5667 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2931 121),Z6788,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4290,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1435,(R (R Z5195 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2268,Z5962,Z2268,Z2268⟩,⟨(R u128 Z3089 128),(R Z6988 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3469,(R Z7279 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z941,Z4609,Z941,Z941⟩,⟨Z1729,(R Z5428 u91 91),Z1729,Z1729⟩,⟨Z2648,Z6361,Z2648,Z2648⟩⟩,⟨⟨(R Z276 u78 78),Z3689,Z7520,(R Z276 u78 78)⟩,⟨Z1115,(R Z4854 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1913 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),Z6581,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z469,Z3876,Z7782,Z469⟩,⟨(R u121 Z1279 121),Z5021,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6834,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z713,(R Z4352 u91 91),Z713,Z713⟩,⟨(R u77 Z1479 77),(R (R Z5236 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2382,Z6022,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7068,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3506,Z7425,(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R Z4748 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R Z5458 u91 91),Z1788,Z1788⟩,⟨Z2690,Z6422,Z2690,Z2690⟩⟩,⟨⟨Z327,Z3730,Z7591,Z327⟩,⟨Z1135,(R (R Z4883 u78 78) u112 112),Z1135,Z1135⟩,⟨Z1961,(R (R Z5622 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u117 Z2843 117),(R Z6660 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1319,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1319,Z1319⟩,⟨(R Z2159 u46 46),(R (R Z5768 u106 106) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2998 u106 106),Z6896,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4422 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1519,Z5277,Z1519,Z1519⟩,⟨(R u47 Z2412 47),Z6114,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3211,(R Z7103 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,(R Z7449 u46 46),(R u68 Z167 68)⟩,⟨Z1023,(R Z4794 u78 78),Z1023,Z1023⟩,⟨Z1818,(R Z5507 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z6486,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3782,Z7655,(R u4 Z353 4)⟩,⟨Z1167,(R (R Z4939 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u47 Z1982 47),(R (R Z5641 u32 32) u96 96),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6736,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4130 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1344,Z5127,Z1344,Z1344⟩,⟨Z2235,Z5816,Z2235,Z2235⟩,⟨(R u121 Z3037 121),Z6938,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4449 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R (R Z5344 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R Z2480 u46 46) u64 64),Z6182,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3337,Z7140,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,Z7191,(R u1 Z7 1)⟩,⟨Z859,(R (R Z4461 u32 32) u96 96),Z859,Z859⟩,⟨Z1571,(R (R Z5350 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6200,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3585,Z7456,(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R (R Z4805 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1831 4),(R (R Z5513 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6500,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3795,Z7688,(R u68 Z371 68)⟩,⟨Z1177,(R (R Z4966 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2007,(R (R Z5650 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u57 Z2916 57),Z6743,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4193 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,(R (R Z5150 u106 106) u112 112),Z1363,Z1363⟩,⟨(R Z2240 u111 111),Z5837,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3067,Z6961,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3415,Z7243,(R u65 Z25 65)⟩,⟨Z908,(R Z4566 u106 106),Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5401 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6316,Z2608,Z2608⟩⟩,⟨⟨Z237,Z3639,(R Z7484 u46 46),Z237⟩,⟨Z1098,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1871,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1871,Z1871⟩,⟨Z2753,Z6545,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3858,Z7735,(R u65 Z427 65)⟩,⟨(R u120 Z1221 120),Z5001,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2054 u56 56),Z5682,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2936 121),Z6796,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 Z651 77),Z4309,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1444 u91 91),(R Z5213 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5986,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 Z3095 128),Z7003,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3475,Z7402,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u91 91),Z4674,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1744,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1744,Z1744⟩,⟨Z2663,Z6381,Z2663,Z2663⟩⟩,⟨⟨Z289,Z3696,(R Z7542 u46 46),Z289⟩,⟨Z1120,(R (R Z4867 u78 78) u106 106),Z1120,Z1120⟩,⟨Z1931,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1931,Z1931⟩,⟨(R u117 Z2789 117),Z6602,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3881,Z7803,(R (R Z492 u78 78) u106 106)⟩,⟨Z1299,(R Z5029 u112 112),Z1299,Z1299⟩,⟨(R u121 Z2121 121),(R Z5735 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),Z6843,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4369 u32 32) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u77 Z1490 77),(R (R Z5241 u32 32) u96 96),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6061,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7076,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3543,Z7434,(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R Z4756 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,(R Z5476 u91 91),Z1796,Z1796⟩,⟨(R u120 Z2697 120),Z6450,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z333,Z3739,Z7600,Z333⟩,⟨Z1153,(R Z4889 u78 78),Z1153,Z1153⟩,⟨Z1966,(R (R Z5627 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u117 Z2848 117),Z6682,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4024 u78 78) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,(R (R Z5115 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u47 Z2194 47),(R Z5776 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3003 57),Z6907,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1533,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1533,Z1533⟩,⟨(R u47 Z2417 47),Z6129,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R Z3263 u111 111),Z7120,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,Z7196,(R u1 Z11 1)⟩,⟨Z885,(R (R Z4465 u32 32) u96 96),Z885,Z885⟩,⟨Z1594,(R Z5376 u106 106),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6214,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3593,Z7462,(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),(R (R Z5518 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6510,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3801,(R Z7693 u46 46),(R u68 Z378 68)⟩,⟨Z1181,(R (R Z4980 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2016,(R Z5656 u112 112),Z2016,Z2016⟩,⟨(R u57 Z2921 57),Z6755,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u77 Z637 77),(R Z4254 u91 91),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1398,Z5162,Z1398,Z1398⟩,⟨Z2245,Z5861,Z2245,Z2245⟩,⟨(R Z3075 u64 64),Z6972,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z7251,(R u65 Z29 65)⟩,⟨Z915,(R Z4582 u106 106),Z915,Z915⟩,⟨(R u65 Z1703 65),Z5407,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6330,Z2613,Z2613⟩⟩,⟨⟨Z249,Z3645,Z7502,Z249⟩,⟨Z1104,(R Z4843 u78 78),Z1104,Z1104⟩,⟨(R u53 Z1885 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z6553 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,Z3862,(R Z7744 u46 46),Z440⟩,⟨(R u57 Z1239 57),Z5006,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,Z5699,Z2060,Z2060⟩,⟨(R u121 Z2940 121),(R Z6814 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,(R Z4322 u91 91),Z669,Z669⟩,⟨Z1469,(R Z5220 u91 91),Z1469,Z1469⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨Z3102,Z7022,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,Z7413,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R Z4733 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1762 u106 106),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,Z6402,Z2669,Z2669⟩⟩,⟨⟨Z306,Z3712,Z7576,Z306⟩,⟨Z1124,(R Z4873 u78 78),Z1124,Z1124⟩,⟨(R Z1949 u46 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2820 53),Z6622,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,Z3885,(R Z7819 u46 46),Z517⟩,⟨Z1310,Z5046,Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z5751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),Z6851,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z736,Z4374,Z736,Z736⟩,⟨Z1506,(R (R Z5246 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u47 Z2405 47),Z6074,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R u128 Z3196 128),Z7083,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3548,Z7439,(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4768 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R Z5485 u91 91),Z1805,Z1805⟩,⟨(R u120 Z2709 120),Z6460,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3756,(R Z7639 u46 46),(R u4 Z340 4)⟩,⟨Z1158,(R Z4902 u78 78),Z1158,Z1158⟩,⟨Z1971,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1971,Z1971⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6720,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4069 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,(R (R Z5119 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2213,Z5794,Z2213,Z2213⟩,⟨(R u57 Z3013 57),(R Z6913 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4440 u32 32) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5324 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u47 Z2421 47),Z6142,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R u128 (R u120 Z3301 120) 128),Z7128,(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7206,(R u1 Z15 1)⟩,⟨Z891,Z4502,Z891,Z891⟩,⟨(R (R Z1601 u91 91) u96 96),Z5389,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2582,Z6298,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3599,Z7469,(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R Z6518 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R Z7701 u46 46),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2026,(R Z5663 u106 106),Z2026,Z2026⟩,⟨(R u57 Z2928 57),Z6782,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u77 Z641 77),(R Z4274 u106 106),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1418,(R Z5176 u112 112),Z1418,Z1418⟩,⟨Z2264,Z5934,Z2264,Z2264⟩,⟨(R u128 Z3085 128),(R Z6978 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,Z7260,(R u65 Z33 65)⟩,⟨Z935,Z4600,Z935,Z935⟩,⟨Z1720,(R (R Z5424 u91 91) u112 112),Z1720,Z1720⟩,⟨Z2639,Z6350,Z2639,Z2639⟩⟩,⟨⟨Z264,Z3674,Z7514,Z264⟩,⟨Z1110,(R Z4851 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1907 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6562,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z462,Z3873,(R Z7759 u46 46),Z462⟩,⟨(R u121 Z1268 121),(R Z5012 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2072 120),(R Z5718 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2944 121),(R Z6825 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z710,(R Z4338 u91 91),Z710,Z710⟩,⟨(R Z1473 u13 13),Z5227,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u77 Z2330 77),Z6010,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7043,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,Z7421,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4744 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1773,(R Z5446 u91 91),Z1773,Z1773⟩,⟨Z2680,Z6414,Z2680,Z2680⟩⟩,⟨⟨Z317,Z3726,(R Z7584 u46 46),Z317⟩,⟨Z1128,(R Z4880 u78 78),Z1128,Z1128⟩,⟨Z1955,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1955,Z1955⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6646,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z532,(R Z3987 u78 78),(R Z7844 u46 46),Z532⟩,⟨Z1315,(R (R Z5060 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2145,(R Z5756 u106 106),Z2145,Z2145⟩,⟨(R u121 Z2977 121),(R Z6879 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 Z743 77),Z4398,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1510,Z5263,Z1510,Z1510⟩,⟨(R u47 Z2409 47),(R Z6088 u46 46),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3203,(R Z7091 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,Z7445,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R Z4787 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z5494 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6474,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3776,Z7647,(R u4 Z347 4)⟩,⟨Z1164,(R Z4922 u91 91),Z1164,Z1164⟩,⟨Z1975,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1975,Z1975⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z6727 u46 46),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4080,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,(R (R Z5124 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2224,(R Z5801 u112 112),Z2224,Z2224⟩,⟨(R u121 Z3027 121),Z6935,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z811,(R (R (R Z4444 u32 32) u96 96) u112 112),Z811,Z811⟩,⟨Z1553,(R (R Z5341 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u47 Z2461 47),(R Z6156 u46 46),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3321,(R Z7133 u46 46),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7229,(R u65 Z20 65)⟩,⟨Z899,(R Z4556 u106 106),Z899,Z899⟩,⟨(R Z1605 u91 91),Z5396,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2601,Z6309,Z2601,Z2601⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3620,(R Z7475 u46 46),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1087,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1087,Z1087⟩,⟨(R u68 Z1860 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),Z6534,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3839,(R Z7719 u46 46),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1209,(R (R Z4989 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2030,(R Z5669 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R Z6789 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),Z4291,(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1436,Z5205,Z1436,Z1436⟩,⟨Z2276,Z5970,Z2276,Z2276⟩,⟨(R u128 Z3090 128),Z6992,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3470,(R Z7283 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z942,Z4612,Z942,Z942⟩,⟨Z1734,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2649,Z6362,Z2649,Z2649⟩⟩,⟨⟨Z277,Z3690,Z7522,Z277⟩,⟨Z1116,(R Z4856 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1914 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),Z6582,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3877,(R Z7783 u46 46),(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5022 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5724,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),(R Z6835 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4358 u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u77 Z1481 77),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6034,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7070,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3527,Z7428,(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R Z4749 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1789,Z1789⟩,⟨(R Z2691 u56 56),Z6426,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z328,Z3733,Z7592,Z328⟩,⟨Z1136,(R (R Z4884 u78 78) u112 112),Z1136,Z1136⟩,⟨Z1962,(R (R Z5623 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u117 Z2844 117),Z6666,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1320,(R Z5090 u91 91),Z1320,Z1320⟩,⟨(R Z2161 u46 46),(R (R Z5769 u106 106) u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,(R Z6897 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z758,(R (R Z4424 u32 32) u96 96),Z758,Z758⟩,⟨Z1520,Z5287,Z1520,Z1520⟩,⟨(R u47 Z2413 47),Z6118,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3233 u64 64),Z7108,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,Z7451,(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),(R Z4796 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6493,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3784,(R Z7656 u46 46),(R u68 Z361 68)⟩,⟨Z1169,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1169,Z1169⟩,⟨Z1984,(R (R Z5642 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u120 Z2904 120),Z6737,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4134,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1346,Z5130,Z1346,Z1346⟩,⟨(R Z2236 u111 111),(R Z5821 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3039 121),Z6940,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4450 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1567,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1567,Z1567⟩,⟨Z2507,Z6186,Z2507,Z2507⟩,⟨Z3339,(R Z7141 u46 46),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38714 ok38714)
