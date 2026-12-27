import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37632 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375445) (lf 1153040264211398712) (lf 90119)) (node (lf 12416524453) (lf 102262098051100) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 125351037239350) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 7231790286609372577804) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 8412499018511429255212) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 9371900864724097204300) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 140748226986004) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 102263507337270) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 810743596478529582) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330785941) (lf 116556286525524) (lf 121510330785941) (lf 121510330785941)) (node (lf 66527500640313) (lf 7969849208440028119066) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375858199) (lf 9060679792) (lf 6375858199) (lf 6375858199)) (node (lf 8523341879) (lf 927840486801653812) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905947) (lf 124805576917028) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 1044953871544025176) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1153030369009254462) (lf 1597579)) (node (lf 11745452171) (lf 113256140750876) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 918836585008037946) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 990888684440387596) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 117656670355484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703057) (lf 1026915279751790636) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 1026932873280389196) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 1153029266679037972) (lf 974947) (lf 974947))) (node (node (lf 83573018345606) (lf 102263507779642) (lf 83573018345606) (lf 83573018345606)) (node (lf 12416516248) (lf 837765196256067630) (lf 12416516248) (lf 12416516248)) (node (lf 9003002018649834291348) (lf 7516979290) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753864851676) (lf 855775199403425830) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 12013854883) (lf 94566053412892) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 98964100300852) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338127) (lf 1022418281489170468) (lf 6510338127) (lf 6510338127)) (node (lf 3440941) (lf 6789194543922755797030) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3424615) (lf 1153040265822011472) (lf 581639)) (node (lf 103915460059301) (lf 1026938369496236060) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 963872581281824826) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 936836692953399310) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 94566925910060) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 927836087278747692) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192781) (lf 113257751461966) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 120957017702422) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 963886874261880839) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 963865985285799982) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441649815) (lf 139646433427552) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358756543) (lf 972878685319921720) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412490009117514285188) (lf 98959670804508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 954865381221548086) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 120958627897400) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473719) (lf 8560118009296671146032) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 1035953265466703900) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1035930176393625658) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941709) (lf 1153043559927758862) (lf 1941709) (lf 1941709))) (node (node (lf 1204243) (lf 1026916381478387758) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 94566053789740) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916739) (lf 116554675732564) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 828750302701617178) (lf 8121147495) (lf 8121147495))) (node (node (lf 102264984453258) (lf 125353251864672) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094074925) (lf 98962489393204) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348821) (lf 1022420479438716948) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 1044939577892864062) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 117653515976732) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 113257214492726) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229124) (lf 124809335406672) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 990895284463042616) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 1153049060304551992) (lf 548875)) (node (lf 15637881001) (lf 954875276826345500) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 139646433230902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642341) (lf 792721504743063564) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 6862999537914772619308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 8486466156383682871372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 1153011674492731412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840616371656237060) (lf 8926216246) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 837765192095285294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237781) (lf 117655261102166) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543862660726840) (lf 1153035864151556122) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1288081174635397134) (lf 810742494416699420) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 34638576148527) (lf 954862083492184116) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696388194831515674) (lf 124806919094328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490079) (lf 17181671584) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 1153040264614051902) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 113257751363612) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 927843783860142138) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 8560226075896518934540) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 9060483100) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 7896044227642150830124) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405532684431) (lf 1144026463994773580) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 1153043560330412052) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 112159112298572) (lf 1677910037) (lf 1677910037)) (node (lf 33539064487963) (lf 7896125293534955274286) (lf 33539064487963) (lf 33539064487963)) (node (lf 48934106488855) (lf 125352379449434) (lf 48934106488855) (lf 48934106488855)) (node (lf 134156258083004) (lf 855780696961564720) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 55528894341157) (lf 837765192095219740) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228358201) (lf 98963563479092) (lf 4228358201) (lf 4228358201)) (node (lf 6376087639) (lf 140752723410980) (lf 6376087639) (lf 6376087639)) (node (lf 3457327) (lf 1153022670817132582) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3457387) (lf 1153043564893814872) (lf 1630343)) (node (lf 103915728511117) (lf 1144031961552699420) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197963) (lf 102261024571450) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 140748226936846) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 94567060471852) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579221) (lf 954857685445673004) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553901283135817486237712) (lf 113257751511118) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131093) (lf 6936723451720333836310) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969822190145161576596) (lf 1035944469373550599) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 95665565417518) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 126451891175526) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708850118846) (lf 140749837697080) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1368103) (lf 954862082686615580) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 1026922976333217846) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 140749837197368) (lf 827491) (lf 827491)) (node (lf 3440955) (lf 7969849220534656024624) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646737) (lf 3252619) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 126451354222620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301325) (lf 1144016568390189114) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 720660612706942996) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 98964972421172) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 94565516967980) (lf 101716973625493) (lf 101716973625493)) (node (lf 963886882651390098) (lf 1144030862041104468) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800663) (lf 972865490777735194) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 9060679776) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665325) (lf 7896044232040197341236) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526963769417) (lf 124805308399638) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 1044942876427747396) (lf 3178765) (lf 3178765))) (node (node (lf 7046766631) (lf 126450682740764) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 116554675683382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 124809335472216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 7674701319752812838968) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1153029269363392572) (lf 1204357)) (node (lf 3959791659) (lf 1026932871938015260) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 126451891093558) (lf 5973286983) (lf 5973286983)) (node (lf 128108541542600) (lf 882793497290637324) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217805837) (lf 95666571690012) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 810742498443296812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945547) (lf 112156629221452) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488242360368) (lf 1153018271562596372) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 810731505810817156) (lf 8926396470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 1035923578652377134) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510330671253) (lf 117655798022230) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007675) (lf 828752502127525924) (lf 1007675) (lf 1007675))) (node (node (lf 1319056) (lf 927836086473162780) (lf 1319056) (lf 1319056)) (node (lf 69823216705583) (lf 9371900851529957670964) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 124807724400708) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 6936768495413189017636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3514795) (lf 8560226106682844512324) (lf 565253)) (node (lf 33538124849165) (lf 116554675683356) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 954865381624414266) (lf 15638077641) (lf 15638077641)) (node (lf 1007659) (lf 7969669057857863204878) (lf 1007659) (lf 1007659))) (node (node (lf 113811198713999) (lf 9060614172) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318323159184) (lf 837764096207568940) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781587041621250719886) (lf 954876378753957966) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 747685509140365334) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 954876376337989639) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 927837188803641390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 139646433427546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 120958091526192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414894044227608580) (lf 963865983540641820) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1441185969646010416) (lf 1026919679140855860) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 6376054863) (lf 828759095103651888) (lf 6376054863) (lf 6376054863)) (node (lf 3391797) (lf 1153040263003439142) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598057) (lf 3408241) (lf 1153049062854688862) (lf 598057)) (node (lf 130304812884133) (lf 7516930076) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386436) (lf 102262635184186) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 7969849201842958352398) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 1144008872278605868) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 9371900847131911159852) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791167120) (lf 1035941171509903438) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852433461) (lf 7969849206241004863510) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738724379) (lf 117656670437462) (lf 50031738724379) (lf 50031738724379)) (node (lf 846779546229620890) (lf 95665565597742) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 135804116066455) (lf 124805308317708) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105598) (lf 120958896832572) (lf 2105598) (lf 2105598))) (node (node (lf 88859811120682653817520134) (lf 1026919677798285340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 954875276826345526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 1044959920737026108) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 8560226095687728234544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 139646433361948) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 927853680941187148) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 846764700808478740) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 98964972716084) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1026915280557473836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 116556286394452) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 140748227035162) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127759) (lf 1144039658604183652) (lf 1812127759) (lf 1812127759)) (node (lf 103916332548268) (lf 9371783757939645825076) (lf 103916332548268) (lf 103916332548268)) (node (lf 119311441764553) (lf 1022439171270885398) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293453) (lf 140750777221190) (lf 3293453) (lf 3293453))) (node (node (lf 3825606697) (lf 918836583665713180) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 1144030862041055286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 140752723837016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 8560145035292481929272) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 990910677894496316) (lf 1204359)) (node (lf 12550774955) (lf 1144026463994478620) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 7600977394952135344186) (lf 7047028805) (lf 7047028805)) (node (lf 128108541313192) (lf 999887087602483212) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81000834017453136398098436) (lf 102263507337244) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288719401) (lf 918828887084285996) (lf 3288719401) (lf 3288719401)) (node (lf 131406606508239) (lf 112158239883340) (lf 131406606508239) (lf 131406606508239)) (node (lf 958563) (lf 1153022669609173012) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 918836587491065914) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 7896044228741662457902) (lf 101716906541208) (lf 101716906541208)) (node (lf 8117540287063797563540) (lf 117655798153302) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248919741) (lf 1044925284241702948) (lf 17248919741) (lf 17248919741))) (node (node (lf 11208532131) (lf 94564442800156) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 963869284357554228) (lf 8523341879) (lf 8523341879)) (node (lf 6510338139) (lf 15235514528) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 990893084097576996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3424613) (lf 1153043563685855302) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 116556286296092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107537483) (lf 954865383100809274) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 792721504877281294) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 139646903238684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 918828888426643500) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 963883577471844430) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 855771900197453846) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 113258623926350) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 8412670156396781273134) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610110881991) (lf 126451354222688) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358953183) (lf 846777895753318456) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99517413531813) (lf 1035923578652311580) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926021652528) (lf 98964100481076) (lf 175926021652528) (lf 175926021652528)) (node (lf 14967029966) (lf 846777891659677752) (lf 14967029966) (lf 14967029966)) (node (lf 3522869) (lf 7231952435987167510576) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384583) (lf 3506545) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 126450683084828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301387) (lf 102262098362426) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 1153035863346249742) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 927837185984806917) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447603) (lf 963864885774172204) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107603027) (lf 963886874932985940) (lf 6107603027) (lf 6107603027)) (node (lf 16443547861) (lf 999920073622405142) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403070090) (lf 125353251864666) (lf 10403070090) (lf 10403070090)) (node (lf 4094124077) (lf 927840484519755828) (lf 4094124077) (lf 4094124077)) (node (lf 9076770979996205891734) (lf 124805308334094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 936853186835775550) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 1144013269854748700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747289283) (lf 1026932871938015286) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 1022431477910601798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 1153049059767681072) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885902347) (lf 3187075) (lf 2885902347) (lf 2885902347)) (node (lf 131403519221903) (lf 7822203208151649861676) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 954875277631717452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 972865490375082004) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 98964972896308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 94566053969964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 1026937271326900308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440295513) (lf 990893083426488346) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6375563279) (lf 126452763656294) (lf 6375563279) (lf 6375563279)) (node (lf 516155) (lf 918833286473154612) (lf 516155) (lf 516155)) (node (lf 119311374647448) (lf 124805308432410) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277077) (lf 1044949473497514064) (lf 3277077) (lf 3277077))) (node (node (lf 11879653543) (lf 102260621656092) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 125351037190198) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 140753059471464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457359) (lf 7969930289725995352120) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 1044956072177893432) (lf 548871)) (node (lf 15637749925) (lf 102262634922012) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 126450683084854) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 720658413146783756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 8486285994806401679404) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 963882476483821644) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 6789140490831622602772) (lf 17114718415) (lf 17114718415))) (node (node (lf 83417800140907063963435012) (lf 112159112134710) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 810743596881182766) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1144030862041284692) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164312) (lf 8191210137324945391642) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858191) (lf 139646903238768) (lf 6375858191) (lf 6375858191)) (node (lf 516143) (lf 927840487338524724) (lf 516143) (lf 516143)) (node (lf 12765696389844703002698) (lf 124805711134758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490077) (lf 140751985180760) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3539291) (lf 7969930293024530235454) (lf 1335443)) (node (lf 12550758563) (lf 1026933971449659420) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 8486421110491804434490) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 8560081960708442816524) (lf 892971) (lf 892971))) (node (node (lf 7527046280383705464964) (lf 8926216220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 94565516623916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439694991) (lf 1035940071998275660) (lf 122609439694991) (lf 122609439694991)) (node (lf 974931) (lf 1153030366190682132) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 102263507845178) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 9371783754641110941742) (lf 101716906541208) (lf 101716906541208)) (node (lf 1761367) (lf 8053850202) (lf 1761367) (lf 1761367)) (node (lf 140753864851644) (lf 140748629737510) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12013887651) (lf 1144008871808172060) (lf 12013887651) (lf 12013887651)) (node (lf 17047216314) (lf 1144013269855060020) (lf 17047216314) (lf 17047216314)) (node (lf 8523620447) (lf 1022420480512458788) (lf 8523620447) (lf 8523620447)) (node (lf 3457325) (lf 8560081975002093977638) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171591) (lf 3457383) (lf 1044956073788506192) (lf 1171591)) (node (lf 103915460059277) (lf 1035945568885194780) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 8412679170193105797178) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 972865489972428814) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 837764097616855084) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 8412643133699505373228) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418129) (lf 1144027563506221134) (lf 62127843418129) (lf 62127843418129)) (node (lf 1108019663920054450) (lf 999887088273571862) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458905) (lf 116557158760532) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 963865985822670894) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804250415255) (lf 1035953266137808996) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310257855) (lf 120958628397112) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526037914533249156) (lf 837768490630152220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 963872580610506806) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818520) (lf 124809335210040) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277113) (lf 1153022671488221232) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646725) (lf 3473779) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 125351842578460) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 1035930176930496570) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 1153049057485979662) (lf 1941677) (lf 1941677))) (node (node (lf 1543675923) (lf 95666438012974) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1144008871808548908) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1026937269984641108) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 846764701211131930) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 126452763508832) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 98963563135028) (lf 4094074909) (lf 4094074909)) (node (lf 66526426882133) (lf 124809334915092) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 140750240350270) (lf 3260681) (lf 3260681))) (node (node (lf 2751782949) (lf 6040240156) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 113257751363638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229092) (lf 1022439175163199568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293509) (lf 8191201146618365050936) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 7674701321951836094524) (lf 286739)) (node (lf 8560118009301034123428) (lf 963882476215304220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 125351842578486) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 828750301762093068) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 7822230229749414133804) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 963882477960216652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 6789194534027151147028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190675) (lf 9060433974) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 963865983540707374) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 117655797973078) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496542763149099064) (lf 1153040262198132762) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805772432) (lf 94561624227868) (lf 10805772432) (lf 10805772432)) (node (lf 4228341815) (lf 8412670159695316156468) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825607806998102042) (lf 101165808181304) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522847) (lf 1044957170078908510) (lf 3522847) (lf 3522847)))) (node (node (node (lf 106501) (lf 3440993) (lf 1153043563148984382) (lf 106501)) (node (lf 33538393350181) (lf 1144027563506122780) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 927843784262795322) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1153049057351761932) (lf 909355) (lf 909355))) (node (node (lf 5301985295) (lf 125353251864604) (lf 5301985295) (lf 5301985295)) (node (lf 97318457409704) (lf 837764094731173932) (lf 97318457409704) (lf 97318457409704)) (node (lf 131406606491791) (lf 954876376740692046) (lf 131406606491791) (lf 131406606491791)) (node (lf 679987) (lf 720660612841160726) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 1026932874152804428) (lf 3825410071) (lf 3825410071)) (node (lf 33539064422427) (lf 918829987938271278) (lf 33539064422427) (lf 33539064422427)) (node (lf 65426915254295) (lf 126451354222682) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089087) (lf 882802294725836848) (lf 2089087) (lf 2089087))) (node (node (lf 88253503491431971867082756) (lf 918829986595848220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228358193) (lf 98964100350004) (lf 4228358193) (lf 4228358193)) (node (lf 69825364451407) (lf 1022413883576811558) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522863) (lf 7010609516003201613862) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204817) (lf 3506539) (lf 1153049062452035672) (lf 204817)) (node (lf 130304812916909) (lf 6443188252) (lf 130304812916909) (lf 130304812916909)) (node (lf 927853687049044106) (lf 1026922976333479994) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1071986468854513834) (lf 1153012773601722382) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 9731956877) (lf 1026915281966759980) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 8412670155297269645356) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912791199944) (lf 1144027563506270286) (lf 114912791199944) (lf 114912791199944)) (node (lf 8121131061) (lf 7305658333195195957270) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 116557158940756) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 1026916379263762478) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 135804653068487) (lf 1144040757645934694) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061708849987774) (lf 855787294031331388) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 56628540203047) (lf 963869282075574300) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 102262098051126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 140752723574840) (lf 843875) (lf 843875)) (node (lf 3473723) (lf 990896383437815856) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384601) (lf 3375481) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 126451891093532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 7822347340931912024140) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 738678309751390228) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013707411) (lf 837768495663366196) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 94566053838892) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 1026937269984690260) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 120957017735194) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279038238836817932) (lf 1035953267547095140) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 837768492777685044) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769369) (lf 1022425977131155478) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 140750643003460) (lf 3195149) (lf 3195149))) (node (node (lf 3288670245) (lf 7516635164) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167501956) (lf 1026937269984591926) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 1022439175700070488) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 7969849224932702535736) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 7969930291925018607676) (lf 1335429)) (node (lf 3959808043) (lf 1035940071326973980) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 8053981238) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542568) (lf 936836692819181580) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 80999653353768227677749252) (lf 98965106622492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 810742498980167724) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 112157702963276) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312604388730732592) (lf 6936804515414115024916) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 954846693886673028) (lf 9060614198) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120639543) (lf 95665028251694) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206549) (lf 1144031961552781398) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248985309) (lf 846766900637040676) (lf 17248985309) (lf 17248985309))) (node (node (lf 10805772432) (lf 954857684640038940) (lf 10805772432) (lf 10805772432)) (node (lf 8523341883) (lf 963869282344288308) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034775) (lf 124807858618438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260709) (lf 8560081973902582349860) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155205) (lf 3539297) (lf 1153049061109858372) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 1026937269984591900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 954865382027067450) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 720660612304289806) (lf 614443) (lf 614443))) (node (node (lf 113811198697611) (lf 8926461980) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 963883576398102606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007251) (lf 792721505414152214) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 963883578881130574) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 7896161322331974303790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110882003) (lf 1035953265466703968) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884496544365527102) (lf 999895885037682736) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413499043) (lf 95663551791132) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441185969646010416) (lf 9371972909123995729972) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8523604055) (lf 124809335144496) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 1153043561538371622) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 8053800988) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386380) (lf 1144016568389943354) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194605) (lf 1153025967741452302) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 810743599364210734) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 963864884297777196) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912656949392) (lf 1035941172046774350) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007269) (lf 1153025968278323222) (lf 2007269) (lf 2007269))) (node (node (lf 6107389979) (lf 117656670568534) (lf 6107389979) (lf 6107389979)) (node (lf 855786745484361882) (lf 1144009971320356910) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002144061571270) (lf 1022425976460066828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 999902482107449404) (lf 3260675) (lf 3260675))) (node (node (lf 127005338443943) (lf 1035926877187244060) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 963882476215304246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3375425) (lf 1153040263674527792) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 139646433427484) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 927853681478058060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 855771900063236116) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 98965106933812) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1026915281094344748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1144030862041153620) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 7010555466210603302938) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228079639) (lf 1144039658738401380) (lf 4228079639) (lf 4228079639)) (node (lf 1564735) (lf 7600977391653600460852) (lf 1564735) (lf 1564735)) (node (lf 119311441764505) (lf 1044959918186889238) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 972891879459455056) (lf 3162383) (lf 3162383))) (node (node (lf 7046832169) (lf 927843783054671900) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 117655261069366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 124809469722718) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 1153025970560024632) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 140752253845564) (lf 1597575)) (node (lf 11611234443) (lf 954876376337989660) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 7822338323837052616762) (lf 5973352521) (lf 5973352521)) (node (lf 128108407095464) (lf 1044923083876270092) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112711552835723) (lf 102263641554972) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703087) (lf 954857684640120876) (lf 7583703087) (lf 7583703087)) (node (lf 122609573945487) (lf 1144026463994642508) (lf 122609573945487) (lf 122609573945487)) (node (lf 958547) (lf 990895282047123476) (lf 958547) (lf 958547))) (node (node (lf 5838921751) (lf 954865384510095418) (lf 5838921751) (lf 5838921751)) (node (lf 12416614568) (lf 837765194242801710) (lf 12416614568) (lf 12416614568)) (node (lf 9003002018649834406036) (lf 1144031961552978006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248788669) (lf 140748495519780) (lf 17248788669) (lf 17248788669))) (node (node (lf 11476967587) (lf 1026915279751708700) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 98962489688116) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001999) (lf 124809469231198) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 8560118002699601379364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3457381) (lf 990910679236673616) (lf 122887)) (node (lf 97318390292645) (lf 1144030862041055260) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 954865383637680186) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 828750301896310798) (lf 1941707) (lf 1941707))) (node (node (lf 927837190414786694) (lf 139646432673799) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 8412634126500250615852) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412365) (lf 963883578008715342) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 882793497961725974) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 113258624057422) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 954858786031042606) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653084887) (lf 126451891093600) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358953151) (lf 855785095008075832) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692598437) (lf 95665028186140) (lf 125905692598437) (lf 125905692598437)) (node (lf 175925887434800) (lf 1144013269855240244) (lf 175925887434800) (lf 175925887434800)) (node (lf 17047478486) (lf 1022420481854636088) (lf 17047478486) (lf 17047478486)) (node (lf 3359031) (lf 7969822198936891752496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646727) (lf 3539313) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 7516979228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 102262635233338) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 1153040261392826382) (lf 1941733) (lf 1941733))) (node (node (lf 14027071633) (lf 927837185984806919) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 94564443177004) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107619411) (lf 8412679184486756958292) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 140752253534230) (lf 16443547829) (lf 16443547829))) (node (node (lf 12483518610) (lf 8926396506) (lf 12483518610) (lf 12483518610)) (node (lf 4094124061) (lf 954862082686631988) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061472918) (lf 124805308383252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 972881983854805054) (lf 3383707) (lf 3383707))) (node (node (lf 1035920284480454790) (lf 102258474139676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840311491) (lf 112157702848566) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1022435875957178438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 7010609525898806263864) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 7895990184446622285868) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 8412670172889455689804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 120957017686036) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 98964972961844) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1144008871808729132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237843) (lf 9371972926716181774420) (lf 121510599237843) (lf 121510599237843)) (node (lf 66528306077785) (lf 8191183115727181119514) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6375858203) (lf 8053981189) (lf 6375858203) (lf 6375858203)) (node (lf 8523341883) (lf 918833287546896436) (lf 8523341883) (lf 8523341883)) (node (lf 977398781112287384) (lf 120956614631450) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293461) (lf 140751448309840) (lf 3293461) (lf 3293461))) (node (node (lf 12416524455) (lf 102261024309276) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 7516930102) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 720654015100207116) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 1153035866164822072) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 140752253812792) (lf 155659)) (node (lf 12416589993) (lf 1144016568389681180) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 7516979254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 720660612170072076) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 783720901215895596) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232238784527) (lf 963882476886474828) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718383) (lf 6936714443421567451156) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980732527781374738436) (lf 116557158711350) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 810743597954924590) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 1144030862041350228) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872496543863466164280) (lf 7969930273233320935450) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1288081174635429910) (lf 139646903238776) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 8523341871) (lf 7896161325630509187124) (lf 8523341871) (lf 8523341871)) (node (lf 12765696389844703002650) (lf 124806382223408) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522845) (lf 122060555944030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8560226103384309628990) (lf 1597587)) (node (lf 12550758539) (lf 1035941170838618140) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 918836586081779770) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 7231952416195958210572) (lf 909411) (lf 909411))) (node (node (lf 918828891447050372) (lf 9060433948) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526761) (lf 7527109346167288709164) (lf 97318524526761) (lf 97318524526761)) (node (lf 131406606491847) (lf 1035940072535146572) (lf 131406606491847) (lf 131406606491847)) (node (lf 974899) (lf 990910675210141716) (lf 974899) (lf 974899))) (node (node (lf 117657945956486) (lf 1144016568860000314) (lf 117657945956486) (lf 117657945956486)) (node (lf 1531963) (lf 7600977388355065577518) (lf 1531963) (lf 1531963)) (node (lf 52232775721031) (lf 139646433230938) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753864720572) (lf 828759099197292592) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1351717) (lf 810743593928343580) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 1026919677798645812) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909938767) (lf 124809335046180) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359023) (lf 6936804525309719674918) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1237127) (lf 3359083) (lf 140752254009424) (lf 1237127)) (node (lf 103915728511141) (lf 117655261069340) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 963872582355566650) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 120957017636878) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 954857687928700972) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 7896161321232462676012) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62128917192777) (lf 1026933971449806926) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 1044923084547358742) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 116557293027412) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 95663954804782) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631495) (lf 1035953266674679908) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773386943) (lf 999900283084193848) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526040113556504708) (lf 918833285130780700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 102260621656118) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 120958628094008) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 7010609521500759752752) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253521) (lf 3506547) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 125352379449372) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 102262635364410) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 720658413683654676) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 95666438078510) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 1026915279752134700) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 116555749474388) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 855771900465889306) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025429) (lf 8926396512) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 98964100005940) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769431) (lf 1044959918052671508) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 936856485370658884) (lf 3293449) (lf 3293449))) (node (node (lf 3288670247) (lf 6442893340) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 963886874261880886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 1044959922079203408) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342661) (lf 8560136028093227171896) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 7969849227131725791292) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 112156226453532) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 125352379449398) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 846764700271607820) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 94567060045852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 810742496966901804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 963882478497087564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992432) (lf 6936768486617095995412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136283283) (lf 8926265398) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 95663551856686) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 1144031961552732246) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 999920073890840602) (lf 1040507) (lf 1040507))) (node (node (lf 10805772432) (lf 837764092583575580) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705591) (lf 954862084565925940) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 124807187529788) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 140752387833950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 172037) (lf 3473761) (lf 1153049060707205182) (lf 172037)) (node (lf 26941055082509) (lf 963886874261880860) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 927843785336537146) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 720657313769357326) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 125353386082332) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318457409680) (lf 837764095133827116) (lf 97318457409680) (lf 97318457409680)) (node (lf 8781650092566125297862) (lf 954876377143345230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 7969687076654419230742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 112159112429644) (lf 5972893719) (lf 5972893719)) (node (lf 32439015923739) (lf 918829989548884014) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641372183) (lf 8053981274) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 936845490254381104) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 927837185984806940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325425) (lf 1144013269855109172) (lf 4228325425) (lf 4228325425)) (node (lf 6376087631) (lf 1044959919260631078) (lf 6376087631) (lf 6376087631)) (node (lf 3309873) (lf 1153025969352065062) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598033) (lf 3285391) (lf 140752388325470) (lf 598033)) (node (lf 130304007577741) (lf 125351037190172) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1035930175722438714) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7674638246268285353998) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 94566926385196) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 954857686519414828) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 1026933972255146062) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564565) (lf 6936804516513626652694) (lf 7852564565) (lf 7852564565))) (node (node (lf 3959660571) (lf 116557159006292) (lf 3959660571) (lf 3959660571)) (node (lf 855787295844221082) (lf 95665028595758) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122609976533143) (lf 139646433427568) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708313116862) (lf 936852087324147772) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88858040197222780681601030) (lf 98962086723612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 102262634922038) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 140749837393976) (lf 1876195) (lf 1876195)) (node (lf 3506491) (lf 1153025970023153712) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646745) (lf 3408249) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 1144040757645852700) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 7896134317226884448332) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 792721505279934484) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 918833288956182580) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1144008871808598060) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 1035944469373648980) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 999887088542007322) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279055281468424212) (lf 125353251962980) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685107373) (lf 837768493180338228) (lf 12685107373) (lf 12685107373)) (node (lf 103971162662587912732344344) (lf 1022435872735952918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 936857584882286662) (lf 3244301) (lf 3244301))) (node (node (lf 3825541157) (lf 8053506076) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 116555749425206) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1044959922616074328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 990896383974686776) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 8191291220809935880252) (lf 1597573)) (node (lf 11745468587) (lf 112157702848540) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 139646433361974) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 972865489838211084) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000833945388945089052676) (lf 8925921308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 9371756731943835041836) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945543) (lf 1026932871938179148) (lf 122609573945543) (lf 122609573945543)) (node (lf 974965) (lf 990893083023835156) (lf 974965) (lf 974965))) (node (node (lf 954862087049461892) (lf 8926462006) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639541) (lf 95665565122606) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 1035945569556414550) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985277) (lf 882795697656070180) (lf 17248985277) (lf 17248985277))) (node (node (lf 10805772432) (lf 963864884028997660) (lf 10805772432) (lf 10805772432)) (node (lf 4228309039) (lf 963869282746941492) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034767) (lf 124808529707088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309861) (lf 6936804524210208047140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3375461) (lf 8560226107782356140102) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 1035944469373550620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 8412670162993851039802) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 7969687072256372719630) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 9060679708) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 8412679181188222074958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007219) (lf 828750302433181718) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 963883579015348302) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 954858784554647598) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748167) (lf 125351842578528) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457101795695841518534718) (lf 1044931881311469616) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692565667) (lf 95663954444316) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926021685304) (lf 1035926877858742324) (lf 175926021685304) (lf 175926021685304)) (node (lf 8523604047) (lf 1044959919931719728) (lf 8523604047) (lf 8523604047)) (node (lf 3473717) (lf 6936804530807277813808) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 139646433181724) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 1026922976333529146) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 8191246159524894654478) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 95666437537838) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 963864884700430380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 113257751642190) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7969930271034297679894) (lf 2007253) (lf 2007253))) (node (node (lf 50031738707987) (lf 117656670634070) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 1144009971320422446) (lf 1548349) (lf 1548349)) (node (lf 8191327264458147414166) (lf 124809334849548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 1044938478381236284) (lf 3416479) (lf 3416479))) (node (node (lf 127005338427555) (lf 98963563118620) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115941660810297348) (lf 112156226453558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1022425980218163268) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 999920075367235632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 6641611587432091074604) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 7896161338824648720460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 882793497827508244) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 98965106982964) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 9371972904725949218860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623812) (lf 8486529211176512684116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 990888685379911706) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375563287) (lf 126452763590758) (lf 6375563287) (lf 6375563287)) (node (lf 4228341815) (lf 7896125296833490157620) (lf 4228341815) (lf 4228341815)) (node (lf 119311374647496) (lf 140752723296278) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195157) (lf 120960239009872) (lf 3195157) (lf 3195157))) (node (node (lf 7046897705) (lf 954865381221548060) (lf 7046897705) (lf 7046897705)) (node (lf 118211393167559) (lf 117655797940278) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 127558584336488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 990899682509619256) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1153049060572987452) (lf 1204363)) (node (lf 11745452195) (lf 963883575726948380) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 7896125300132025040954) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 140748226920460) (lf 909421) (lf 909421))) (node (node (lf 112711552868493) (lf 113258623778844) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 94564040228908) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 8486529206778466173004) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 8191201126827155750932) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 963872583764852794) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416614552) (lf 837765194645454894) (lf 12416614552) (lf 12416614552)) (node (lf 9002984002601856041108) (lf 125351037239386) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443482301) (lf 792724804620124198) (lf 16443482301) (lf 16443482301))) (node (node (lf 12013838499) (lf 1035922479140667420) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 1026919677798596660) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338135) (lf 127558583844968) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 1153022670682914852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3506533) (lf 8191327260602071187536) (lf 188423)) (node (lf 103915728511147) (lf 117653784674332) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107521091) (lf 9371900854828492554298) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 846764700405825550) (lf 1941675) (lf 1941675))) (node (node (lf 927837190347636870) (lf 783720902088310828) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 918828889500385324) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 113256140849230) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 936836693490270230) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 113258758275150) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 954858786567913518) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110881943) (lf 8053981280) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358887647) (lf 882806692772347960) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 95665565057052) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1144013269855305780) (lf 4765294659) (lf 4765294659)) (node (lf 17047478478) (lf 1022424879901212728) (lf 17047478478) (lf 17047478478)) (node (lf 3408183) (lf 990893084902883376) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 8053850140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 1144016568389992506) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 999920073085534222) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 954858787440328750) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 1026915279752085548) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586627) (lf 963886876006727764) (lf 6107586627) (lf 6107586627)) (node (lf 16443416757) (lf 1153049058022850582) (lf 16443416757) (lf 16443416757))) (node (node (lf 12483518602) (lf 9060614234) (lf 12483518602) (lf 12483518602)) (node (lf 33539064504349) (lf 963869282075590708) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076798001593970114710) (lf 1022407285298987028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 120959031050302) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583082487942) (lf 113254932594716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182403) (lf 113255738097718) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 1022439174492110918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 7231970454783723536440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 783720899202629676) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 954875278705459276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 999887088139354132) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509587) (lf 98965107179572) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796951) (lf 810743594062610478) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 1035944470044786772) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306077753) (lf 1153022670011826202) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 4228046863) (lf 8926462064) (lf 4228046863) (lf 4228046863)) (node (lf 4228309039) (lf 918833288083767348) (lf 4228309039) (lf 4228309039)) (node (lf 119311374549144) (lf 124809334964250) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162391) (lf 120960775880792) (lf 3162391) (lf 3162391))) (node (node (lf 15637749927) (lf 1026922976333217820) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 8053801014) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 720657313635139596) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178833) (lf 990910677626060856) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286731) (lf 3473749) (lf 1153043562746331192) (lf 286731)) (node (lf 15637815465) (lf 927853678659469340) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 8053850166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 738678309214519308) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 9371729710346070769708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 8412679180088710447180) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040714415) (lf 990882087907393556) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840614172431630340) (lf 117656670355510) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 810743598491795502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007239381) (lf 117654187360342) (lf 134705007239381) (lf 134705007239381)) (node (lf 13872496543863466033208) (lf 8191291202118238208026) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288081174635429902) (lf 783720896249823260) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1040447) (lf 954862083089530932) (lf 1040447) (lf 1040447)) (node (lf 12765696389844702937114) (lf 101165807984696) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408159) (lf 127558114082920) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597603) (lf 3375457) (lf 990910678028714046) (lf 1597603)) (node (lf 1417261) (lf 113257214492700) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 7822347331036307374138) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 990893082486964236) (lf 1007727) (lf 1007727))) (node (node (lf 918828891648401540) (lf 8926265372) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526737) (lf 7822257251347178405932) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609439662223) (lf 112158240014412) (lf 122609439662223) (lf 122609439662223)) (node (lf 811091) (lf 140752253517844) (lf 811091) (lf 811091))) (node (node (lf 117657878806662) (lf 112159112249420) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638710399003) (lf 7822338317239982850094) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232775720983) (lf 125351842578522) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753327849660) (lf 846773497706807344) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 55528894275619) (lf 95661135872028) (lf 55528894275619) (lf 55528894275619)) (node (lf 17047216302) (lf 1035926877187604532) (lf 17047216302) (lf 17047216302)) (node (lf 69825364451415) (lf 1044959919126413348) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440943) (lf 8560118003799113007142) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1153049061915164752) (lf 1368199)) (node (lf 97318390243469) (lf 117655797940252) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 963872582892437562) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 999887087736700942) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 954857684640038919) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 954857685043019820) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 113257214640206) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131109) (lf 140748227002390) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 1026937272199315540) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 95665028546606) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631447) (lf 1144039658134306916) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061708850118878) (lf 1044936279357980728) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8412526040113757855876) (lf 927840484519739420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 102261024309302) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 1044959920468590648) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391803) (lf 8560136023695180660784) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384593) (lf 3539315) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 1144039658134208540) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960662733) (lf 1144016568390123578) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 1153003977911222292) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1035922479141093420) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 116556286345300) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 936836693758705690) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537051025421) (lf 8926462048) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 1144013269854765108) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526963769429) (lf 140752723279892) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 120959433703492) (lf 3326217) (lf 3326217))) (node (node (lf 3825541159) (lf 125351036895260) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 116554273030198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003056068993060733092) (lf 140752723771472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 1153024871048380472) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 990899682778054716) (lf 1138821)) (node (lf 3154485291) (lf 112156629106716) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 126451354222646) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659625) (lf 855771899526365196) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 95666437472284) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 810742497369554988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 9371909871923351961676) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510795824) (lf 990888684977258516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136316053) (lf 125353251864630) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 95663954509870) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 117655261151318) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007707) (lf 1153043560733065242) (lf 1007707) (lf 1007707))) (node (node (lf 1319064) (lf 918828887084204060) (lf 1319064) (lf 1319064)) (node (lf 4228341807) (lf 954862085102796852) (lf 4228341807) (lf 4228341807)) (node (lf 14832795852) (lf 124807321747518) (lf 14832795852) (lf 14832795852)) (node (lf 3195173) (lf 140753058922600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 303109) (lf 3490145) (lf 8560181070686570725444) (lf 303109)) (node (lf 33538393350157) (lf 116554273030172) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 7896161328929044070458) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 720658413281001486) (lf 811051) (lf 811051))) (node (node (lf 113809185431691) (lf 8926396444) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318457376912) (lf 8412553061706957799468) (lf 97318457376912) (lf 97318457376912)) (node (lf 8191291231262545068174) (lf 954876378217087054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023669) (lf 990876590483390486) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 112159112495180) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 927837187193028654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151174) (lf 139646433362010) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 972874287273410608) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 954858784151683100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107697) (lf 8486529193584326639668) (lf 4094107697) (lf 4094107697)) (node (lf 8523604059) (lf 140752723427366) (lf 8523604059) (lf 8523604059)) (node (lf 3375413) (lf 1153030367398641702) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598041) (lf 3375473) (lf 140753059414120) (lf 598041)) (node (lf 103915460010125) (lf 126450683035676) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 102262098313274) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 1153022669206519822) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 94566926450732) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 954857687056285740) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791199888) (lf 1026933972792016974) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852564533) (lf 7010609507207108591638) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107144219) (lf 1144030862511161428) (lf 6107144219) (lf 6107144219)) (node (lf 855787295844155546) (lf 95665565466670) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135804653068439) (lf 15235022971) (lf 135804653068439) (lf 135804653068439)) (node (lf 1148553160883421374) (lf 972880884343177276) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88859811084653856798556166) (lf 98962489376796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 1144016568389681206) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 124809335242812) (lf 1892579) (lf 1892579)) (node (lf 3522875) (lf 1153030368069730352) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646761) (lf 3424633) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 8053981212) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 8412643151291691417676) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 828750302298963988) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111059) (lf 954862085975212084) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 8486529189186280128556) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369429) (lf 116555749523540) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 1044923084815794202) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279055281468424204) (lf 125353252028516) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058221) (lf 837768494790950964) (lf 12685058221) (lf 12685058221)) (node (lf 103972048106303450790821912) (lf 124809334931478) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260685) (lf 1044943975939375174) (lf 3260685) (lf 3260685))) (node (node (lf 7046766629) (lf 139646432886812) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 116556286296118) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 140751984681048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391821) (lf 8191210153817619808312) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 8560226102284798001212) (lf 1138823)) (node (lf 11611234467) (lf 112158239719452) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 139646433427510) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 120957017620492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 9060139036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 837764092583657516) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858267791) (lf 112157703012428) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007733) (lf 8560117993903508357140) (lf 1007733) (lf 1007733))) (node (node (lf 954862087250813060) (lf 139646903238710) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94300641405253634983526424) (lf 7822257252446690033710) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9003002018649834406084) (lf 1035945570093285462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248919773) (lf 936838893184614436) (lf 17248919773) (lf 17248919773))) (node (node (lf 2617548835) (lf 94564040146972) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 963869283820683316) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 124809066578008) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 7231952429390097743908) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3391845) (lf 1153040265150922822) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 116555749425180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 8486457139288823463994) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 990876589946519566) (lf 1958125) (lf 1958125))) (node (node (lf 927820697673220230) (lf 139646432673797) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 918828888023990316) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 8486466157483194499150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023651) (lf 846764700942696470) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 113258623877198) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 954858784957300782) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 1144039658134208608) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953199) (lf 140749300826160) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229436579) (lf 1026916379263352860) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926021685296) (lf 1035926878395613236) (lf 175926021685296) (lf 175926021685296)) (node (lf 140202699579599) (lf 140752723509296) (lf 140202699579599) (lf 140202699579599)) (node (lf 3506485) (lf 7010591507102250238000) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 125351037239324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1035930175722487866) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 1153030365788028942) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 837765197128482862) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 8412679162496524402732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 963886874530332756) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 1153040261929697302) (lf 2007221) (lf 2007221))) (node (node (lf 102264984453258) (lf 8926265434) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094124085) (lf 918833285130797108) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571222) (lf 1044959917515800588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 140750106132540) (lf 3514795) (lf 3514795))) (node (node (lf 783718705347707014) (lf 98964099989532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 112713432342723) (lf 112156629106742) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 124809335308356) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 140752253747248) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1812045835) (lf 3539321) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 7527055302971760164908) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 954875277229064268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 936836693356052500) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161240211) (lf 1026919680013271092) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1035922479812231212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623764) (lf 1026937270790029396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 8191147086930162090010) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228079631) (lf 126451354222599) (lf 4228079631) (lf 4228079631)) (node (lf 4228341807) (lf 918833286070501428) (lf 4228341807) (lf 4228341807)) (node (lf 977398781112287384) (lf 87971265798170) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227925) (lf 999913477223727184) (lf 3227925) (lf 3227925))) (node (node (lf 11342766245) (lf 963872580610506780) (lf 11342766245) (lf 11342766245)) (node (lf 127007486189767) (lf 6443188278) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 1044959923018727518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408207) (lf 1153029269094957112) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 7674728344649111994430) (lf 1335435)) (node (lf 12550791339) (lf 113255738097692) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 918836584605384762) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 7231916387398939181068) (lf 893027) (lf 893027))) (node (node (lf 774698310208405636) (lf 113258757996572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703081) (lf 94564442882092) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 1026932872743518284) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007735) (lf 7674701299961603538964) (lf 1007735) (lf 1007735))) (node (node (lf 118207768879251) (lf 1026922978548154426) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 837765195719196718) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002017000365523092) (lf 126450683084890) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15906611389) (lf 828753601639153702) (lf 15906611389) (lf 15906611389))) (node (node (lf 11476983971) (lf 94565516541980) (lf 11476983971) (lf 11476983971)) (node (lf 12819316910) (lf 98963563429940) (lf 12819316910) (lf 12819316910)) (node (lf 69825498701903) (lf 17181728928) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391789) (lf 8191201135623248773156) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3359079) (lf 8560262142076933308496) (lf 319495)) (node (lf 97318390292621) (lf 117654187327516) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521035) (lf 963872580879171642) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 855771899660582926) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 810742499852582956) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 7822347323339725979692) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 113257214591054) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 972865490509299734) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 113258624122958) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648939) (lf 8486466139891008454702) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804250415303) (lf 139646433362016) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358887615) (lf 936849888300892216) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6641602578041397330052) (lf 1144009971319816220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 918836583665713206) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 972878681226281016) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 8191183127821809025072) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3391859) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 139646433230876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 1026922977138868282) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 140752253468686) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252850316) (lf 95666437832750) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 94565516918828) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 963886876543598676) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 792721505682587674) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 8926462042) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064438813) (lf 98962086740020) (lf 33539064438813) (lf 33539064438813)) (node (lf 1777753) (lf 1022418280415428628) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 999903581619077182) (lf 3211529) (lf 3211529))) (node (node (lf 1035923583015338118) (lf 116553870131228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 113256140750902) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474179749) (lf 1044959921408114758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 7969840217733447778360) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 783720899605282860) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 954875279242330188) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044923084413141012) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 1144013270325116980) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 7822230230848925761582) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 1035944470581657684) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528305946681) (lf 7674701303260138422298) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375530511) (lf 8053981191) (lf 6375530511) (lf 6375530511)) (node (lf 516151) (lf 927840485727911988) (lf 516151) (lf 516151)) (node (lf 119311240331416) (lf 1044959918455324698) (lf 119311240331416) (lf 119311240331416)) (node (lf 3375389) (lf 999917875270238296) (lf 3375389) (lf 3375389))) (node (node (lf 11879653541) (lf 1035930175722176540) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 139646433181750) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 6789068428839538032652) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 8191327247407931654200) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p37632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ea8b3c64d0cc2198c32d8b7d15262ec421c820f0b9218d28b2c55b0f5619e4386873311061d5440d906d974243ec26c8b8f0b1a2df483689d6a2c713642c247638ec6014a8b0c2030c31457e0558e60a1f743ec2c2515d89b614c28adc39d0e9945663ad879ca2af1aec1a551558cd61cb2424c8490c69454e37a8746a2a30c0c5b2514f897a1a3a8a6c21f0c95452e16082c3221e192a8a4c21f073a1a148a3c74f228b1aec1a9514387c211ca8a0c6b50d82146a89fc21f073a1a141a5913d8d761d3a89dc881103144a62ad9128a2731c34399513780d201b40c6513589821712899c82f16c944c633b8732a25f063c7c6482f8dd61cc23abc757105d44b60c78f84a25703bc0935129a1d21cca893c6d50a3515e62b085308aeb15d40368578855b1384271802885570ab403382aa8ab72e842cc8baa8aab156c35c8554a24b19e438686eb072e1cba891c449088e00a2890c70d0dce19c4397511f840e185a88ec5cf0cfe100437b85f8a237110487e5119873a1d2288bc1fd03ee178a88ac5cf0ba60762425c84b0c69444e3ad88450c69212e425858310431d5c410511190fa206a887c445088600a2267c4cf103544360128158a2171b0c1e4c08b079203dc014510986da198c12b5107853a1a32882c8411109440e2e885d300511fce42b87f2a203417442750ff9102213a87ec665217543ee0a789d6a1f319ac87bc70d0e5d43d614e868ea1e71734369865b0bc543c60d081dea1df087c14650ed897202a425850eb8b9a197c85d47ab872e2d923acc7590f5543a61c08b648f4f1e9c420c8711081439e107829704d10c7618e8634a1cb054c77648119086215c40850e385720cba396c70d0e5943862c1845321bf206444087eca1bb084c14d82688f53215c3d44763909a1d8a86dc3c108090bee01b81f70332070a178c2f10d6a0bea86cc0d90329027e0198249013d03b607680eb0d85435e15d834aa1ab1aec3608552a1a714cc29d86c2a1a3434479281f51e6943460f881f31e8d3dce8688f81083a3dca868c41f08363de2867c41108363db2866c035027e01c22f9c5cf0be6192a865c1990381432602483c50882100a863c5cd0ba20f92862c1f903ee095a85fd0bf1ed210547bc50c39b26103c6ca50c1893e0f1420150bf883a10647b250bd83e607bc79282471e2142ee10c864aa16b051c21990b4a17319fc85bc4410c9542d602381fb00e142ce0748110a1630e7c34283a28a9703a409f81108a8b152c2a286c2a15f01242138070a15b3e3c3448f7aa1573e2c3a08f8ea1533ccc3a08f36a14f173c37986c2a14b093c84e50a3867a055a850c0d30315427e2188618a13b00cc04f478f90f61e3a84bc047212d42660fb9098a137050c0c95099808e06640ed509783b6004c0385095808e07e40ee509380a60fc43ae87e790f21f9a848c38f0156061a847c6ab0b11423610c825d04ae0d4403e80d50141422e32d86d30e45422638686eb07321cd2843c86110e21f22842c3131e91420e44087c4a103220441344cf8eaa220a265c4cb00d2133a83fc4bb0b89416614a90588f8f1c343e387cd0eaa1d5c44188210e5a18a42c342378cb208da83ec6610b1d41ee15d82f88bc317342f05079869a0d3c35a90778c7a1ca2839c70d0cee10ec39686a30b0541b60a7906ca0e3222c1db906f8eb21f6a6a4c153066d06460c88d48a0af41744134d4b823606126a1c1bd1a5717341f085e89a2b220c5dac87d0f8d08de048823690ff0adc19741919a96168c38686df03221b1436586c7176a350c32d887f06d631843a883930e42415c398487f83221b1c6a1865b0d8a10fe3a887228323352c837819118c241c46a586df0b461c34398887f176a0aec36b8d150c7a0d2c21f8d2a9a2b41c46a585a30e1a415c394487f9a96168c36f870d0e6221fc3ad886b032231848388d150e0e0c446074d1590fe1d6c41a855f0ace159467e8d150daa137c82b87290a2e193432d8663079a350c57b85c90352177282bd07320ae34aa838c36b0ea2063c5da831506363d220c8cd4b0dbe168c38683930e62220c3aa87c7032241dc1aa83330662084415b8af706de2ed20c8d0711a96168c36f870d07261cc444187550f8e41dc0c88330a0e341c483bc14d14d141d625d85c0a0e3352c2d186df0e1a0e4c398907320e22ed41ae8a68a0e7220c3aa881b10fe1d6c41385c30ace33f42c68ca320da34aa838c6d70e52198c57b835f14d141be1cc8c0e9dfb10b430c49778bf61c123fec15304261ff42c2443f874e352c2d186df0e1a0dcc39888830eaa206c3e3843f18c2054c2c385850c661ff63558336887f09848378d4b0b461b7c38683730e6222243ab878911061d5440d887f0eb6209c3e98977043e1d446078313076a0ee42e185c506aa15a40648efd06a2052c2c38187087610fc05684c90ee621e43fe4efd85760d1c18d90571df941be6a585a31a961c3436f83730e62220c3aa881b0872415c2c3506d8872161a835c63511060c7643e884686370c74035831aa0d30b040ed50678aca1b8c36583150e0d419638784d90b05418e38781530665418614a8679070a0ecc397905f8fa64176440887ea0b71b54394505986ca0eda82bc14f14d141561b29053812205ba0c8c2b9181d063e0c780650321184e032806b05611846308806f0c25) (ReplayFast.packedGroup 6 0x1d964408764901b220441f47eb910220323ddc8810f750036426800c8f2721343c9476f909a1dba3f0c8690fc11e6643487988eef21a43bb47dd90d21faa3dcc7dd0f711e2e3ee878a8f0b1f743c248139062204a404c83110111fd641887f48f1320c43c4478390621e0a424c857109120e642b8854904b21c443747b390e21eca402c87110091f9643888388fa31f443f247ad904a1eb23cdc8250f351e5641287948fbf21ec3ef479790f21e5a356c8670d59217643286ac8ecf218c356476590ba1ab2029c76700a51d7e3b280528ebb1d7c02947538eba014a006c753001917761e786550d9a1154047825d034a17723e7c7cf0fba222c39a481b8b5e0e4c0a983310d561c3419986330d4a18ac39a888310fa206c2c551318e1a44c2197c711065d0cde388833686631c4419843358e220cd239ac70d0e69161e38785868b171c3c2c545838e1e160a2c2c70f0b09162638785888bb717242ed45dd8b9217728c8c04923a5456e02191d0a25701148c8475580861d5288bc68522b543c602390f0813f035404f51158b9a445a86dc04921b5442610c9108a197011489550c180924302863c1f72195152e01a854aa16700d485941d7808e075a0ecc04703b1076e02381da83bf011c0ef44078092101a202c0490809100e02484028813012420441dd808e07720e0c037038141a60239068814b00cc05240a1806602821e5c5d10795045601a8114822700d40894111806a044205cc043017102f602180bc8bf3173c2fc4123808a048a093c045024d049602281248177010c05d40b5808602d205bc043016d028e01980a2814f00cc0534121808a048208bc035022d178e2e685e28bcf17342f345f78b9e17da2fac5cf0be906fe01b81be838f00dc0e341c3806e070a0e2c03703890f9601c83e487c700e41f143e980720fa21f3c03907cd0fae01c83ea8bcb17342f245e98b9a17a2810c04323a93f3e02391149f5f00e486345b196262fcc607868308122f848f585b107de019c7e7903903ba1d147d78263204140b61d3902ca3e320fc440886b0e0647be2b28c049fa7304c5f9857d180a15947e951ed98262fcc8f3857d180a159472d51eb96262fcc607840917c202ec05583ef1cad47a68568f36a3cf02d404291e5810e192a8f1c603062640227eccfd91fa61c047e151e19c0639940b18eaaa3bf1b0c07c91d6a3bb191c112822323b71b0c8ecc4e509ce00a28ebc6470c8a023488151d581a2124c8e851d3878a10128e8c087016d473e02180470515195e32b81a90465473633a86e70e69472e2e98647038609627d6c4370976122a729ce5304ca3eb28c7c0210892463a8e4c4df0a39471e0a281948633051c18c51c5888212ca8e1ceeb1d8205c472251c1802e00640ac483b8f9e1f7441d51bfa0ba20d28acc5cb0cea1bbc0e585f08f8b45643e247a390ae1e8a8dec381118146ee21d9064a373058c6bc51b780be46d602e8192a3673b7c73681631c11417e82f83b490ff084c43f51b1847a192a8d7ce811c3a058c77851ad89b6169c2c247f990ae1fe28d5c5a70e5946a670681631dc514d629a86c28f4306a43d051a7856e0b528d2c2c50d8520ee44591208f6b0b5441d88570f69468e108835922dd1e8636785c90cae0a5410783610bb608cc41c88710f41468615a830f060d1f6e3ed86ad0fba219a843d0870d591e9644087a4a327464c029519f80a6464c04c519d85a20b4c1d8519ba1061f4a8ccc035007214742af85c09033206444088270b81465e42b883a8ec321a43b080528fff1ffc029518980a646240d5519584e207623bec8790ef9217e43e885f0d5924d6241852912691dd643d8774a3271dac3af5191827604828c7c407096d1efe43887be90c321c443086ac8f6321f43d8481590d220523b9c8790ee544163738671096612c42c883ed0e6a44142f748118dda14bc40885ee8ed721ec3b5518d879a13d28c5c053035a46263c7875e8fff1d8443487fe92e7010c148479190d21e424b8c97112e601c28c3c0d100e1148682f83b282bb051c038415b82ba00740ad45198a321acc2905185842e00a28c1c0db0326460603684d0a2ff0b0c160910ea2331a1488c517d8f9e1f74411517b8de619f43a451798e220e3441751578872166487fc75b22d5420684088188ab72e845d5855b13ad21168ab8748901f21c440746358c6a1a2c87f8844a2ef1f743e751758f82210e42b8842a1c71c441c690e2a2e70a54135472f8e1a1cbc352832ea2e30a4c144516f8e220dd4871508f8e220de40a99163066218cc847516d89b6164c2c1516b8e22054c2cc8586a2d30374269916780de0ac28b1c37920c51d6e40c875b104e1712899c6bf0c951fb639186b50695156e387855b0c9a19843318b7d17722a4c21c84c10122114c3f6875b1032053c2c350e98bfa37d2836d0e920d944a637386710e5941b638691328eab033c05b473393ae0e1c5dc87330cc62a4c1b291668e67156c3868bb90cd644a44418755103641b48b48733160e087c82d8729171e1ad41a8814b22c62e828b4c35506da2a4c1c38bb922cf1c34335829d20e244a2423c6130f5708141914733908e0d543d586790e1a156c1b68a93052a41c43995165852a0eda87dc44108e5211e8b2855b0f5619e4386873311061d54423881b1742459c82d8b8f09b2)) (q (ReplayFast.packedGroup 6 0x303c11d806b00ca304c30c8e57182a44a44419111110a20944028bfb2406439e5f686d523e6439a901c6e10ace1b2426c90610e0613d45ed85ff079a1984605915f8da6178272bce611cae42548fb8b130176457c5f04e578dea39842db8be117f6395c88c8bcb23f22fb436a8f0ba3e63c2a8fcc56723fe1bfa72bcbe1181e2c4c0ee80bb0156392c7278e630bda1c0472b85391cb5450e32e914290cb1984390484b810602da11dc23b181e3014730884b23ea47e44329095182a44a44419111206f1b6432d90370e41213621c884ca12b1a148a9502d8d0a1d32425cc05047640b484a8bf3182615f42b292030afa2fcc6028c130aca37c47308bfb09b6196c4258bdb087247fc2c15205904e170a425c6870882453442552039826303c60586110bfe412a900c58523ff42042e15095847640b46028e61181e16dc60a8bfb0dce44a44428883104a444484a90e797b610e47e9cfd30b0d42566098687180a398460784410cc2212c84a821f0c9617348738df8a3fb17648f8c4f5231f202441e50738b1e1c82816d02d0b79414632e86d907c21782816cbe1047616e460286f522322fec5e5884b1e172f6c25d91569097198442586d523e1212e6098bfb1796054c6028bed0afe159c0ad8f0a847708ec8c78be1109640b460a484b8b2247dc4254e618b22168c2ce85a1182a2fcc8fb8be090cb304c6078c0b0c2217fc828423b84762c4c6078e6110ca47d48fb9072a3f7198439151f9980a304c5f6857f0ace41228fbc68322a547d66028c1317e615f42b2904890cb12e4589849b10c947ce33091f18b1a1c828f7c5670b813b5e06d818c90cb30144328c05182616dc0928bf30afa2fec2b284db1cb63b5c2e0817123db20a48f5d1110b0939866098b13181e13445f0806701a202ac0ee86191c9e392c7318e610e0217b472d8e5723cf14e42be4865982a0e6c43291d3911247363ab85c49f63136c72cc4390b0508ee11d8fb10dea39642c887470d062f848c7c5ad17f5396611d8fb10dea2c4c6078c1323aa16dc5f08c050156396460586110bfe411c73184bb017602f40658bdb00421114330847908ee45b62c683e69cb308ec7d886f523aa1b4c32d85cd180a16dc5f08b131cb2178486d918f17da137c8e9916d0d8539663698c050b6e39648e68beca3ab2c4c3a3868317c202ac73080bb019a3e328b6d16d0ab1474e1f0850517b612ec8224e5996262f84055861900ce080c05d8e5909762f6c32e8d2aa39b2c4c8c7c5b70dfe2f840558383231d1bfe2db86fea39710ec2c1518f90461e2c5fd89eb029e061a8b6c0f10241438627a90a3900a20727d8cc151f6240b62d78bfa9fb303bc0904fb19f6243648c74fb1962630541cd8c0f10ca221c38690e118262c4c60a839b181e21944419111110a20943739095205a302c36987210bc2178c81b9099180a2fb42bf85671fb2412c824916d1f62099486d84a71cb540b62ff902ca12b304c2fd86110da61c84602903717da40e636485670e0540de2c689eb17f62f6c7d9c14f1f5310e42c34edd8ace170a37fcbe123762fea376c5550aa6139c09045b1879e176211dcc0f162619d409285b1182646b411d865b18161b1c2ff86ec847716c442590a3235a304c5f98125181e2c4c33a823b20121bb434d86ff239a204272ac6630555212e4258bf28477303c60985ff181646b484a8b131226395476e823b08122f848f580ab019e395a11dd1ad18262fcc3418c050afa159481b840721824414013823a9dbb304c1f685ed1f521c042be916c9cab42546078e551f661abc2f685e1220a40e2376cc1317e63b748e58c0f17e61bb48f885eea3a3159438151cd97e6049476e91cb8a5215f482545e584260cda11dc5cd0bc2179436d81ff0c9608ec0df51ad840e18628cfc6830e8d39565f98b13181e1d1c341840917c20fbc0558e55232b033c05d518f962630541cd83a71ec541ce60a839b20e53f4e0a789ea895f190425745b197e616c4425c5a917f516c65f98c0f162619d42e585b10c9a19843318bdb1546083c42545b198262fcc60785b10bf617fc60586d30bc21c842f190991fa644148f7916d9f6217b481b51058782101a7e9c5050af516c648990a30b62304c5f98b131fa630142be85651be2412c30c806703fa47b41328fb08b63244c2d8484b97f61c3c26d84391095439e2ff8c0aa1c3303c33a85cb0c9a19843318bdb1546083c424843917f542f62b18702a1472c4c60a839b17e616cc2dd9073874e40aa830c43920c935263869104910300ac8cf487f8e1e43823fec38f0ff921f602191e690f717348e54879802e463a408c5cb102121c6386906090df07d485e48698b5641ca433c7111a91219638691cc90c71c4443f4857808e465242ac70d23592136387916c907f19bc873482f8e1a20ba41bc07d21450cce38883328bb317242ec4103805a040a2f7c5cb0bdd06b601781ac835f00bc0d741ab805e06aa1e9c03107a50f4601883d087ab00c41ea40978056025a049c02b012502560158094813300ac04c411d807a0472083c02d020d02b601d80ac839f00fc0e741d1807e07420e6c03f039904260168108836300bc0d84105805a04121f8c04107e10fce02083f28e631c3439845f18b9617c23cfc87d0f3d1e0643e87808fdf21f43f7480390fa200a418c87d106d) (q (ReplayFast.packedGroup 6 0x4a4e055867b04d54a46875917f06954a3e09390cb01e20d32946c06f00d615fa7d6c0ab0cf63eb22bcc4d70af14a2e2db9286a513192412d528789b6136466e528582361bc48ae448b887602ac33d848aa5070ae419852818276049293fc5b7188a136c2b29200a4fb10ec0558587030e49ee3c58822a4bf1ee4356523b888216e260ac06717e701ac0c64bed8bf6178a422c6370c7a21125f0c6af0d6a1d24321834a95471a1410f8844847708ec602859917f5244e03483e48477497c5fd8bed0daa3f4c11d891312221c5c38d858d180a2f6c4f5818f0872053c6cd8eed1ea6161c0ad836506c6208489d8aa316c62224413821921ae0aec2e28373211a12ec0d98be12216305491d87310dd22fca885c73f0e76442c85d4e6180d2064a5f6cc0517da2fec7308c12a4f318cc2c5527789be146a93ac143064149ce1ec8516a4e30194269526f829a0cc2936c2bb05e949ae19e815aa26316d4898526984a2192a933c7750eb949960de92638cbe17a2930c0650afd497e7e9912ca4bb0dac394525b86b2084419952598d0e192a92bc8250f91495639890570b85494e10c834aa4a30aec361522f843e0e9a7e9d22f1fa51ffe402882510c213dc164870689931ffc264523d904222243984fd39fa6494291dcc0517b6305460986df24762fb426f8439122624440a78587104244ec444882722521cb42e181910cce157c2e786f708021b0c2fa85f9247a156291dcc1520c22084444912903221bdc200867f0bea17ec60986c90ace48ea928c7510475492e1c385851046208489d878b1112209c0c391292272171405481910cce12e420084b09fa730146098bfb0b22492c5ed8fd309762f842db8bf3249f15948ff884c9fa710e42e2882922223f4a925cc050476304c39c8bfb0b2219849258bed0b1a416c4f5924f09aa137c900856517e5493e5fd89eb031e053c6cc8eeb249b1b0c1a0815aa497304c60285911cc1492604280bca48f080c2f452458432435a921c22324830894156523f80fe42721fcc6df07f1481e20084ac9cc313642b3920684773014730823b225d44c61c39130a46f1bcc33e8746847708ec917c6d5180a304c5f685670b222fec26c920687f30e1c398423ba45e301411d83f90cfe16442e7891312222fec91b8c150b76100437b84df0bea17e42fd8c1323e61b0c91e85590abe48ec34d9206a47b07f40d081d701e2448c090806d00ca186c269865b096209f4325523b8dbe1c0c43a87570b8548e62b285c2a46f16dc5f984db0b22304c2b29206a46b0acc853522f97da301411d83f90cfe16445fd84d9245e30542dd84010dee17d42fd8c130dbe159c364870310da21ac8889233a0ba160c314872ca45f13642c885b717e615849035227829e414a901c5fb07da17d28fcc8210b0940de88a903703ad47560ce81bea06f06642f14f0b8782100a731c67d0de6109421985f49cb7218440e85829caf19f437985f90bea393e0fe861a9797137c28b4b1387ca145a37fc121003a02f21fccbe1047630142de85b90de619f437f806900da01bc1fc85f50bf210c42198c131796075c58980230d6604842ac4bcb84761bcc33e85f922f60a040c98f7b1ee2120c7244b1397c208ec2e78b130176075c0558e5b0342159c72b86c28dff16f42dc8c050b22304c37f86d523f22fb237fcbe117f630142de85b90476304c37985910dfe44645e591f91e162fb237fcbe10b7a16e411d8c130cfa1bcc2e78b13240602ac37f85f70bea15140d081d700ce07ec05d8e4f1cc61c0472d46ff97c22c4c055867b17f616f42dc823b22f619f4379843b0b22173c2fd92270bf20fb42a2848d0fee444437f91d518151bfe2c890370dfe2fb2913c1fd03ae186c013801f033e066432d864b0bd21c8422e844aa41307f40eb52038cfa1bcc29c85330bea17e40fe81d70c36068436990a6a3ab2c4c1cf833905761c8c5b186630f422a8a72bc4df17d91f468888582847730147308e57047601b4034818d1f19014e1e887d100a5439e32d86d30e41395e9048591181e301472b85b7182a2fec3739129110a220c40288252222304c87385670d9248bc9014e578476304c602806f00da01a448885bd0dea475472b8beca3ab1b2491350af90fa12c2406c80d10d5395e85783211cad42be26f857100de01b40348611215e10b436c91d4a44f159c60786e10b2208ec0378069244e1bfc186881d1cae2094917c5fb0e0548a642f8882a2bf196c8af50e1879e43828fac0830169475628e855901ce0482824c139024108ee914823b180a3984609922f182a47545f991f50aca051c82451d58dea4752918c1470afd475684a91d4a453164411d9229182a48be6079129110a2094373830d182648ac9168c0b2116196c36985e305ca0c6a916c6c70bfe1c12914d229241148ae1048618a453301411d830d181e16dc5f08c130dc2489c5f686d523e62f6c25d84cb031e3dea913c5910ace1b2437f8707244b209440e5223851a0a3c10e81daa44314bc90fc80f1039487609f8110a437087c1a547cf87261f3c40d5219852a0ec290bc6390d85485604180bca42717341f0851d242303b4088520f9f1e3e0c3808f48a41b17fc2d8c6550b6143868709060a41706f4179423b847648265f98bfb09b6301460985651cc2481e4f59201829e480211dcc051cc2) (ReplayFast.packedGroup 6 0x29a0b5c16b14a215e4697818f070e328c445906f0476421466e8f57076a0dac1878b9e92bb05c471f479f8dae0dac15d87230c7a0d422bcc16b031e08ec1bf895d1a12046c2bc871b0e824a3c75c457994a242142bc858d192633749738adf0cb202443cf839d1ec51e7e56f8b4705560a541078f27046a2ac43cf87d499bb0d541b287230cc62b7a2bcc6f11a4215e4672495d84760dfc0c78a5112ba256c37a8cdd0e361c4c3a0907d1e960aec1b18b9e99bb16dc65f86f504760dfc0c78d21210a3b742c68cdd19253b76528858f19ca198476e50858dae34b418d90849dbb1c8c76e835506d61f5c5cf87b30da249f618782b52497040416b4fad86fe3eb28a2c4bb19151fae1688e0a8af315843f585789947328c6974edda2321c8c5a38ab186aa0dac1b68b9f15be0c3c90c481b873a087c8a291188f9f15842e1476f8ede1de20c3c2b706ae0cc20b5c16b030e1f3c1c3837918cd1f3e1d192de830f061c0c7858d02d6056c950924b0e823b941bc8c5914021f3c93f8c648f9f316426592db1dcd19ee1ad83651561061e33d81870b1d19ee0b592a10cf649f42c385850c521a8c26c8c39146e0d6c3e7418782d64a840ad818f2276209c0c385bb1dba492a0c3c8211112208c8bb816b25424abc39585bd0882061c52d8c5906b6206a957d13b104e063c0b5815b2542492c38d8ee31dba319c1ad8a709dbb1d04772837918b230e476e8c64a49705ac96e521780ca0aba8cec21f06a50e5608084f882d70e543a8816a8eff44ec3bf4ca9a42e1c8a64fc6df0e61061e1c387310d46492a0b5c18f072a08ec1bf818706aa1c741b5836d193e16340b58ca9257a053c4ea830f1a8f417c96b416b8476063c410888925ae367c0b54c9f86d60dfc0c78c9f029e4af264fcc9f14e1061e11d837f031e0e542de85bb2116351c36a858d0e4618dc31c863b0c7a198c8ce92c719520c4c96b8f4911120c6c3c487570576061c945c14b06a14676410919d02d5351e845823b031e163c33087230d8a1b5c957831b1a8e42149624d47903a20846a3919d91124b5a274c0f709d200840ac4fad82361bc49704caf861e3cea551c39d15450e561ca867b029e052c11d837f031e3eb41ca867b029e296c0c78caf0b1a28544268a450b6e289c66ec4cb09763dea657c3950cf6053c52d823b195e28dc2db92e3148919ee33d858d251512362468cdd0ace3462246c5650ac234021cac395029e052c11d837f031e12347d6c71b0e8229bc1a68313057614c618d8f3a891b296c40e880f091a16dc52284db02361bc4298856514dd123652d882320de1e2c40e87b3103e1fe41bf85b9144e1bd488c89bb01563eb42468189142a0fb408c86610b1a28dc975872306aa0dac1b689d5133e0c3c36882b505aa0b5c14a919ca5d744ec41386b30ab24ba62af85c2872b0e54411507da3ba0d2a1cac78b0f0a08ec1bf818f030a046c1ca85b7148a41f438d87411e960d8c1b28b97248a2b6283eca450d06063c974907d1ec54ba636a858d1916415456c92e78cc60db4391507d9a1e163c66e8661088241f439186b10c9615d468c83490ace3ba283ec33d067635e43254395831e08ec1bf85b90dea0e5438d87130e823b946c7907d06363cec1878313177141f615d90d70d8608942738158872b1bd40c7823b06fe44641ca83131e923bc46cf92bd1ec60c6c1a386d70d861c8c26f907ca5cb03bc09152e38ac2046c378915d0fd7170c3f58826a5c30c3c15a8308a5270e0c1079292a5bf063c950815b1dc94b769509088a5b730b425d8c24a113063c0ad8ef09f67190c1a94d498cc61c8a36ec6dd0d850e4e411882122ee22241c94ca3a5ae08ea64fc70f146e42244ea41879f661a9c2c38439192e327c2e28187097202a42588401194617fc6a44fb38b0a160c0a78439142932a66548fb314e149f668184d924f9489e0d285da86cf19fc37b84010be905ae6548afb0cb216ec26f88230f0a207c3f98afb195229c421c814f244e02441b3845502d62eec1e680fb0576434c28e52d98866186a96bc399105d351e3878d031a8e2eec26c85c925ab0ad443052ab8c660cda657ccaf2556053c26c8a3687270e4c89c87310c561a9419b52d3873619e489c4be18dae1c8a422cbe1108a1c8a968c38f0426219a967c21504b54b3610a828ca597085432552c982a60cd2945ccaf25161612651ca691f66328a963ca6f1f66329a962ca6f1a024b0e0a7929b89b21612638c685073a1d3a5c0c1bd05f12dee5bd84bb170119ee94d85870b6e31c2246c43b0cf61232960c3130e0d32be2c2858709b210ec65752bf86821b0a95ecf63067a3bc295dc43922d5482e36d920aa573097423685e8a56f47741a85207888219fc90352b58db61782959c62d0b0549f62c2814f14e10e565a88cd514de0e540a7927ca56301ec01452af8dd61b946a652ad837a0bc2955c5830b0a10ec0a78a26a55304d4090508989b21bac15a86d1255242242c15229837a178a844c6290c5a48a484452a98dd6207441088611112189484452a78dde072c8ac9175a2ea0c1a952c5cb0dde2182951c2bb06994a860a9814f14014a7e112834ea53b17ec2fb529b8b0e161421c84db191531c621d843918e14a661c582b902a60cdc319916a9a871b646a15297837a17a293dc18524f6161294ac8250e0d)))) (q (q (ReplayFast.packedGroup 6 0x18242ec5355906221b2913d197244d4d4e0a28ed6a6a306949a3c29304bd4cc612f825b0366086c014524790721a328f1c6eb134d432682e872ca15b4404396509387c2147a791c65f24512d0e880868a8323064469c4b398996134c06884b6823f008c00e811f25e12c4607687988af3101c20190c90af12c2e09180f381e603c43614a8380f6032c84e80a1262a02d4262c4410d0e2cfa23ec4c50ea511d623e863b08e91f8e23884610c951eb6160822306a11e6609e81128f2f1e543f141cf8bda073a3c7c65f0bc513163cb81cd04c202d225ac63d0c9211e2257c6db0bd10a8e25784b4853f19f43a7420b8ebe1eb41514073831e01cc7c641ad807e00bc0cb878f039e1e5c3c687530c1606b20eed3310f1901ce0c784c5246e01cc14f81dd1ef642b42df8f8303bf478c30c41dd898a01cc0c78d9f053e0a740ee868503be019406881250f31077e26884d308822cfc2cc859d15a50776262807305360a7c0c7923716161a0c8cf874d0d5e1ae40ef857d00d6051c09d81dd0c323d247638f231f1e0c0c58a86031621077e14d8b0b1686134c2208d9f053a3e24234846708c6192c0ef8619150642ec1cf41df83be491c30841df9ed63e0c14e829b05263e3c54185e1042e077c1058f490636080412f8f1b05ce175c740851d09e62ce2105c293061a0ebc10582411ead2d0e0338065212618642be8f8f16863e0a585c40909a24d2403286190afa0c849a38b0aa127019c03283211e910a7e039818f053e3dec85685bf08663e0a14fc40b00de01b403982a1053e063c2178423085216841908f491f063dc47b59347026601041de803121254d1e7c185251ee101ce0c78073089a13049a3935100d201bc1578f36a68f063c262935300da049479b93470f331e64724535380e61304226818f26a33cdc7bd80bf81ba134a039c18f098a02fc039534f88d2134a0e8c0d709a102fe79b80d5017e3dec2df8f8303a20abc9a5c06f23c701ac2be41d1a68e39248f1857d02761e6205fc0d51b3e02fc72481d10d0a1d34136845b09a6478e03681250f3305fc76341d181aa0aac157933d047e01bc341845b09a502fe9a382ab267a093411f81d080e7063c262923700e602fc2638f371c3a3dec0608e49268e0abc99e806f00d6081c0fc8205092e15f47c78f231e923dc48f18f8280e7063c262934300e61e64724521780d6485a3ccc17902fe3bc48658ec680e7063c0398e1c83a3124c341864a80e7033c9a382af040a07e40ff820703c20aac113818f1f1e3c6c7918f4903a21db404b8073016907463c88799032e07429a3c68504ea1d325a1c7010b3a2d0a8f1c5250e0217b468b51c58d0647128c5c6af0d72146a825c1451cc22cc2541ca7b150a2a0c2b286032095460e31b864108f12cfe33292ca96172c2c59f91e316852cc60a2857c898b063c26248dba10623663e983b4898b460c84a91f7166213149a5478f805e18142fe918a898b01ac14e82a1053e0a6c7bd8f8d1f1242b425f84c50b7e08240fe820311b2236c7c18f491e463c6c0cb93470eba1d4c3c7879703560c3c0e6534b9662460c91b8f7b1f1a42b42df8f8308661862979c14706412cc68c1829d05420a6c84a91f7099611349a48f8d1662134406880d71c92387403a80970ed21dcc2d0931c96633e342188423085e3e3c7c1855525e63d243808b490b2a2cc29a4c06f00ce13428c1d09523ee4d2499e9182a69342549a19349098e4d2a9a6c4bf26974d147bd5349a12a4d0c9a493451f114d269a28f8d1ef64d141558227098a16fc7c19349055e033c724817902fe3bc476380ef22554d2603581e1040a081c0ff81f91e923e3c78d8f23005e065c01f93470eba1d4c3c7879703a306b40d585fd061e07429a3c12f02563a0476380e726354d1606c8bf3055d4d0e0c78f36a683034c8e3533f8a1215fa8c1d1831e6d4cf606e84d1267701bc157533990721f6299bc63b0c92095a235c6630dae1ca222dc45b08d6192a99ac1ed005e00f409587628a1713f428586c2a667125c05c53318f2e073a997c0f50d854ca607181048ee306740e1405185c60442027c1f703ad01362ef861a8017013c026805103561e543bd8771000b040c0028092800f013c026800700164ca2996c54102454cae0748112a653024c3b78104a64f03940b18104a64b01f4050532381120562990c303032e074298fc4010c314c7603a80aca6371424089531989a24c5e032857ca62b01ec06580b68e5f4174841872ea6271c4435088490f96221c39746a18d421aa4988d0f71a2a0cba987c1ff03854c368918578a61708040e05309856a0c3c16a530781b2426a982c4f5100621b2981c8250e094c0637185650b2614ba97fc76510d54bf609f82e706454bee09f82f8a5f3033c13a887ca5ef01b40378320a5df019c97752f580ce019419152f382720c82978d1d90aad4bbe0328320a5db01b4190510588424412890c6e7224248b4975c82511094b8e0cb81aaa5c3091c0e052df9aca0b4c6d352dd86ae0d841b1898ca58f1c4c36a86d307ce11ca962d1d3227144ce10f868722660d4295ec2bb245f0d44917834ca55f086484292e6a543050408b527f84320d3a842c6b506a13b7616183509a5f034c0534d09819a02ea2bcc67f0c9505ae0b585790ea1337603e81589947020c0ac4ab18196) (q (ReplayFast.packedGroup 6 0x1c0c1f6855f0aa54e964de93a51372180c3349065137e1bd49b38697134e4ea43a7874b0c6e0c4c38288731072441c4c3836d0f6d4ea64d389bd274a26e4301866920ca26fc37a93670d2e0dcc189870510e621ac42188390f7617bc88383ed130e154c2ae8219023244ac18482c301de0ad41a8836913494e9e01181d6835b07bc0d653a5937a269c1899065137e26cc4da818f0b323d1418d82bb0dae429a9d1d3950d154e867968f59075a3cfa9cfc11b1d854e6e09c8124a72301940905371831e3dda9b4c55f0aad419683289b4a3c7100437b8552a3571ba48d551858c121c0a832d1e3230a26f211cc35506da0dac4c389a5053a194c883868f0bf612e425f84c1135a26ac3308441272208cc11c8633011e11e42c689b320ca26ba8c2c66b26d21cb4445906f110a209444388390e561d448c2835506da0dac4c389a5053a0c541dd51858cd6422c4db8609220e46143318986a30b19ac36f89b50d2e46143818567135e1b549ba8723135619349b853758b1a416a326c64d0ca61edc4c3536f80fa0d3a9b5c31b1e8942e62e790b8a68f45dc44590f69a571b646955337a6aa176a94bc6ef062648b2914c219074e0d2a8c2c9b5109e41749b550eba6aa1c0a3dbc6970ea24e6c38987b7134a43ac8c281a5037a26dc32785db232e4dba8c2c7b7134a43ac9cd89b50d2e48a44db864f266e12e425f84c1135a26ac220858d135e26cc2b384d9230a11dc1e691fca30b11048758697111e224404e809b252e0fb48c289b90dc219a4381880d0bdd461634185cf0de60ff4325936d23094a5e3419296a66f48a44db864f0f6e2694875939b111e22449b788390d161a4c31486670cd219b41499347137226b499b825704be26ac2e786f3042e086c234809d26da00a41fe9297816a12c2914c7b7134a43ac9cd929726ea4dbc91488390c3a194434889ab052611b412f53758bc64a5c21685cd136a223c44884bf098226b44d5868308820f6c236864b04be085c10d91ad00521bcc9b6c2bf01da0be2914c7b7134a43ac9cd93a126dd43ae2fd860924511ede9cd89b5273e26dc3db85fb0c0617842f189b9079a069433e90eb1356130432893750fe64dba875c3cd136a1a5c2c6845d135e26cc875856709b226a427a835710161ee48d347b7a73e26dc18a939b136a1a5c9b787b70c4219444d5858d135e26cc2b384d90e1621b488888030b0613d42ca83cd135a17a434181a527491ede9cf89b7062a4e6c4da86970fe620e49d181a5274e1a2c34986290cce19b414989ad274a26ac229808f04b608644d48357234e1edc3ab936ca74b0c544da869727494e9e18a89b50d2e12fc26089ad13561a0c9d2c4410b1a43ac4d789a90ace0d5c38591a70f6221b29d1c9b50d2e17a41e693a1098226ac2c689af1366159c26c93050e154e861e688390fe61a2c34986290526114412f846d13554e7e9cd89b50d2e182432782cb135613049b791971072176c34581a50c524d1a9b7c9b50d2e4dba9a3c7f31072114c349808f268d0b2e2e48315136a1a5c2c689af1366159c38784d90e1621cc436886b232e200c2ed84f705964d9c3b2539d8b32170a9cdc9b50d2e1ca482d846b0da626bc4d289b70ace0c54304864f0e1621cc43a919710721d5c2ec85db079a0f3c0d289ab27360a4c34686930cda12e487d89aca7371ca436989b720b626bc1e789ab079a26d499b84730972171a9ccd0f70c560cba277c7b3104a218416b84ef0e0d4e5e3829395904a214a9c9c29d0465469e18a91a6a20f194c8835229a45226da196c62f065a217a9c8c1a50352178c4db47678ece465c2ed538f8e0213d29c6c8490ecd4e2e97590f6a71326941558315053a0c6c7e15387a6120ad492f5385a32e207a41ec4550fea20f29c1c203038d4e0621683eaa6ff0ad43b246978d2e26d29bec66b06f64c4a9bdc3cd08a14de6155829d1e6d1a5e34b865b136e1b1c4de4697937a1b1436589a50d2e1ca41aa836b06de26ec4d48987053a269c9bbc31306ea468c37dd19b07651a5e36489af0d96269436389b70d8a1bec38d836f0d2e261c2f485e3079a17ec4dd858d13561964260829d26ea1a4c9a8c7f510b11bee36489af0b1a26ac4d989bb0b32130432884390d96269434d86c51cb2207c89d883926a2209c4c385c1053a1bec349537588a210e44d953738cd619449b8c4c10d151a661c089a68d2f1b1c4db86c9135e1b2c4d286950d361b148f9908b13560dac4d9843913521a5c4df859706f648f42c146978d8e26dc36589a5037a261c845836b1352084436489af13661b148f989ab087219641aa869d0d321a5c34d937106e60cbc3e587cd10922084333884d0b0626c42c89152a6e31b2c4d286c7136e422c1b589a905ca269c18983751fe54dbe439937113621b8c2b2936f0e0d4dc637a936f26ce1c142fd86090c0626dc4dc85e30cfa17dc88a819903ad4dbe18989a6a6db17142cc89b2a6d719ac36f872d26d3165c4d953678dca269a9a8d1970fe620e42288453079a023c94b89b70c121b1c34993510bb5490636087ad24820d426a1c6651a854d9635d82f2a48f491c443536387c219742f482ef0a3d4d861778518a0e30e1c83890f6a6bf0aec83d82f3027e044a9aec1bd0cbe095a418c83110a14c0e9818884a6b718242ed93550e094d6626f857ca6af) (ReplayFast.packedGroup 6 0x191c0a18190813336346ce8d511ab636546c18d97005605a40638099007e07a40989192800b1dd400244818b9a173c6c68d9d1aa2356c6ca8d9102d2113c50b820b942617fc50841438286065406c80d304b5064633186b11ace1ca4323820b0322095c12e8205090204fc19048918a2211b41f444818d7e17342e886b105f2501419181470272120423683e489031af4358851d0d6e156435f82f91b1a356c6c98d811ad245446cb852905a62e120c8c6630d62359c39486bd279a0ba40c8848108d24f4c9a7842f112106469e682e91ace06441238480a823033ca05c275055d12066c68d9d1ab635440b493da8323080410586630d62359c39185cf0ba6076c2e784811b1a36746ca8d931b0636142f6868903221d041d58d8e890318fc32284ad0b9e36746ca8d931b06366c6c28689090137c600b80550141082e33186b11ace1ca43238df10416502c12b940f85d24f32a05c6631ace1ac43948df104164f3e09f90c5840a0c826f8c0490c8e173c2e88423080e4d3c12e825b006e080406e93cf1be201c2668c07b0171082e2e785d104164bdc202420b8cc6359c32385cf0ba6082c86281da8417359c668820a9b574e543464cd1840a1afc2e685d30d6236346ce8d5b27b605a46a892e105f20c6a105c6630d62359c3948647044e096c12b820119a2129c6d48dab1ee6365c6ce8d5b1b2a36146c18d59026200b40648689007e082a6d5cdab1b6a07946d64dab83e607a46d54da9884a36a2668c033009218fc32284b3019601ec88180a10b1a3344976940aa81b365c6cd85bf1b29502e02486b70b9e1744203811f00e133460a384250afd120624085ed19a150269ed8df8a80b01b4a0254079bc21a246d953db8b9a173c9ed540580de0c8aa01c13d0315500609b818a90f7017443d53ff827a045a9feccf90bfa33fa9f4c0e902294f6e9ed93e914c3180c3048a60a7f72edc5d885fd17714f762eb8bb0a76304d49d851b78b9a173c2e991b710f60654036806b027a070c30b93dd1b8e4fe61898b60a79b17342e993cca7ef4fdc69986091a714fde2ff86031a694fd623993f3803a02828dac5d71b2137c609c86b70d7a173c2e885590aae12542024d679ace0dbc2e685cf0cc64fbc8da91b710f6471c0ca806d00d6185c9f9871b1be14fce6fa93f19bd21c046e14df19bf237c43808dcaa7df4fac6cf53ed8866185a9f5c71b1b314fa62e685cf27cf29a42ff8a62a7cb173c2e981daa7c717342e78610a7bf1d043a84335866a4f2e3198588a3fb19541e791fca2a336442798d96a1d3164c26d85849b5f17342e8850507cd36a62e785d10a72101a105c2650415224628e858e911f223c44880709aeb118c21483e49acf43a438d836f0b9a173c2e986631b3e46d48db887b1b9606540358137027a070c6ba8d671b52076c16891511b5d2ff65d0830f17f943a6358866306de1af42e685cf0ba617443088d99236a46dc43d93cb032a01b4035813d0386146c1f393df176e2ec48748bb8a7bf173c2e6861127ba4f6c9ef8da4a7c3173c2e686111a0233e45c78cff0bfa4f729efcd630b9a04041688dbd19f14f766d38d6505a2371a9edc5cd0b9e4f665328a6f0bfa29aa98cc42f26314f5e09f8116a7ab17342e789d513a617f44e853d38852035c23284d29b7b36842eb8dbca79721ec8e351b5a796050c8da53d183b60a229a7c0d7269d4f3e0a38071040a080412c53cd8402070a6f5cd891b020b446ad4d719bba37ac2948d70a79721ec84d53c9829e31229e3c5cd0b9e01b4035861490f7019c06c80d310f54f1628492a0a787208c8bb8330a78310ec2c353bf81ba13429dec6d30e514eee8cd83b6a77319ac36f90f69e471b6c79153b78c6e18f414653b583420b129d9c65f0bc14cb609d932ca763039c08853af89c6048a9d6c3c107cd154607981208a9315242a886c2a75707ec0ed53a581ce04d40915389833206fa8f9c6d523e54de606a909ca603136c980536783860bec10185f6a6af0b04111834aa41317e490485f4a52b17a410185e0964b130425f8b24a46b19741ed85e8a193199412e5065828242ca4dfc6c726ad26e606c91c6936f136c2c549b18dd643da4d7d0c910d508e611c89ba935b173c37b86dc93571474236851a8fdb0dac5f046dd89be1b723dbc86b0e0d0b2e0328124847326cc11c8599136908e64de89b5047226c42b282ca8d2f20648e5464da10247ba11cc9b50472137c4d7856705971a5c9b389a70b860c4c94a882a847308e44d9864d136226d42c984db0d2e26f437185650f6e422c4db864f0c121c0c43691111cb226ac33087270e460b2c36b89a48f6f26f411c836d06d64e244c34239a0ca26fc4d9864d136226d42c984db0e1e1a5c4de86e30aca1edc38a836b134a0c54383887310da1e8c41c911104721894334885f246a26e23dbc9bd0f6e41944df864d1366063c4c3829d055626d44d8859321523ca41bf89a68c9b41944df86f5274a16442db93ab031e1fb44de93790c9a26b43dbc6630f6d26b64da89ad097e19b44c382ab053a1a3c796885909961d5c330937523de26ba9bcc18f137a0db41b589870556269414e831506363c923f6d065137e1d2431b86430fda0db49bc8986a75726d44d684bf20ca26fc3a08745031e367c7bd84cb267a3cdc14e898721fa11647c453a98bde))) (q (ReplayFast.packedGroup 6 0x252a0bc42500e14cfe0c78f26a313035c8c4519382c601dc0639193267d505624b80b684bf05142bf425584aa18f412f5413886615fa9fdc2c706351f7e00e909c87ab1f7c1ea531b82c64c6a9f2c42d07cd4f86219857ca7bb06fc9d981c2a7ab11b40505389878210841f1533f818e113c04a531b80ee0252987c6f50b6e353a976c07b01960282952c6830e9947de217857ca36f03a45f95181833a0b12175c0ed02250b6e17582db0d8500163b58004839b03cc0e6516d87860f927e9c43109a53ebe3098215242d3dce16d81c29ba719fc2fb4dbd81ee057a6d1c07f0102192a6d0c1f72711041601681049aff1b543924d6782764b926b0c0cb2139357e26f855c8927124c24e864a9abb10bc26947e9881a0ef41f883d10fbf1f7c3f44d4f8d061d3a08ec2a3088212b48c186870239218e1ab837710c5345e2db8c708e5f0dec108872e99ff16dc8fb44a98dd60e04187852121ed11ae1b7846a84f31284254864a820709bc13c864a81cb03941688102812f08b404b479580ca4602026c42d0099073609d853d024506ae0cb879b0f2a06ac14a81cc99eb128c8ad4ca5804202e25f9c14126352ebe00f80b4973b082410085e2965b129c4254b098062105c3b1486f85da144c9eb48578dae1b4c0e1479784ae097406a80a08f1b020c881477da5be374234bc4d90d2d1bf66ae8da11b760b4c6af414382862cb417a44f18d123652205c50910f50f4e3018cf4877f10bc05f43179072207a17ec5fd194904163b1877902090646065811d80f602d207ec0370066097204cc5cd0b9e102ca09911f0322198c3588d6701321ca4a0986470d7e102c24082f51422097406a91c71b12356c0978deb1b0217442e683171b22353c2e782271b3a21bc3cb93dd10ae10640a586fd0bae11342c693d503622ebc5c58b9d07a615d42bf878d01fa13c41df852302761df42c48d69023a207417e92a4942317342e9930e8f2f1afc35882f51b1236346ce8d791ab6059416793d48903050499f440b8ba2173433186b11ace1ca404c83170322191c35f85d300d201b403787970816096c12b80a10386007498d82f4881710bc2128433081601bc03680690b9a174c11391371b1236346c88d9d1b2a364c0fa804110ae4b842408d510a12031c227887b022635a4074812b1af2059c44048579b1a362432386bf0d6209741798d81264a4f141668d791ab605949ea4797813210bc2128433081601bc2e885cd0cc61ac46b38729062e064432286bf0ba6113423b885705ea070c89b8d911b2637ac6c083bd1b3a0f4e113886f0bae06c43cb83d290af17442e686630d62359c3948099062e191421784770e4616342ba8425086601bc036806903221afc2e993c510f6284417992e11afe1adc35e855d0c7e191c2e785d327be076c1448b09032a363c6c28d951b060bfc3448fd2862f10ac6b240998322198c3588d670e521adc35e85cd0b9e174c2e88227062e2fcc6b2806900da01bc2058429085a10846b088571b460fa4226846d032a36246cb8d9d1b06364c04c87010bda21ec67f8d3b0ab2158468b4da38ba217346b28421085a01bc03680690d7e173c2e986b10a22065417a8d891b2e36746c18d930386357438085ed176d35862e885cd0cc61ac46b38729062e35940368069032235846bfc1951b1135968b683e49ac3198c6b386b10e52064418b8bf30c8e1afc2e685d31aca09746b081ff05ea070a6b0c5cd0ba214441f380691ac135966b386630d621ca40c8831717e603542368faf1ac301b40ca8d8d0752363a5f9c6470d7e17342e985d10d62096c12b846d11223ebc17a806f03852c2635f8647069637446da8dd31b5a35fc13182ff064e2c2243dc13501ce044a18bc1910cc61ac46b3872310f60c5a596d417027a436412d487b8ea2063c6c48d8d25da173c2e686111b3a36446c48d970e024f749ed8d8d0d7a1ac428e80350ba607fc97081c31aa204340b38d7927ca21ec15780dd165921ee31f864710f60114881808305220e740ad487b9b06173c2e686111b3a36246b48303181a30442fe8c12862f06443318d672826063c6cb8d910d7e17342e986b10062105c43d82c705e60bd40dc803725c20c5c3e1c0d928050c5e2e785cd0c22174c6c48d8d1b3a354409981f50e024f6c0b38d7901d2044c02b8135220635a4041803d1ab203043b187c3062e0c0c0ed8d8290f717342e9887b031e36246c682cf059a356c6c09415038521ee6b28d6110f62fca6b0cd6527fe191c2e685d30386097406a93e51ac135962e785cd0c2236246de8d9c9ac3173c2e686111b4636f46ce8d65032a13cc09b8d6127c136f62e685cf0e024fea6d1c5cd1abe371c2798dbd1715358638091b70ace36b46b9830316b535766d18d61059a35726d1c2cf05a2368a596c5d30b9e076432285cd1b12365c6c88d9d1b2a3dcc6c18133006207d4380803f27ba4b840e18d5108ee0b1c063844f0ec6329459687c303960c5a9eecd8d1b121afc2e686b11b020bcc16693dca82706443318d670c8e096ca0992fb282f04f4850541580d606e408b54138cc6191c6b3825703221ac435f85cd0ba60bd40e1806700d6065497dcd891b1a4bb61d78d84832306442e785cd04124bb430b518988d202828a8c31b25f60c82509c1972311284607493250b1a044a0c8c6631ace) (q (ReplayFast.packedGroup 6 0x390aa8ece3d1d6e05fc7a9551b82d23d421e1c3c308952bee368810106c62beaa8cce451d8205fc7c255179e8a3ad40bf8e3aaa2b07248d055139dc23d140ba8eb4aa2354440b48e651cfa05fc71655119c3237ec0bf8e02a65704fc995550f82ca3b82a86c21905760da41a8550b86d24912a84c4d90b5a10ec2c5514f8cda453aa83c5ad20c1531e0e594c6aa0b180c3465275a136019c93a5503873a540610f834ea06f40dc2fb4ef586c20c547da4e219d1e3bd40b18e2088df117c237864aa33b0e748ce54fd89b253f2a7fc2c3022a0c6c749535b8c9e4d6aa7ec4390b1153ee18d8f38a9f3368c0504fdd9d263f7c2798fdca9ef1b9497f9492a9eb1e5c03e825ca9e7193c30494f3137d53be1b194eea9e720c434654af81aa029a9c2d4af06a11766366864f0c1213641e78439270a1762a78d06f10ed4e169c28588a9df04047495077a0ee0d42a76c66f0d1953ae43687b105ad4dee9bd85e0a99352cca6483e2a21b008488654e99dbe059c70454e78bc6179c21083c10cba0f8aa72c6e30ac61c1aa6ec5fb034a178a57dc2d7076a1ec43ea4a87a9ba2a1c57d4b6796ce2ef41878c1687ff01241ff80289f230d847c85171839245c2a71d2170f55538606b9422a3d713648f550af8c86191c32490aea9bf04ec09154dd853a0a545a954db9e820eb479754d990d637166e28dc10ec9535e99781589feb3ff474a84f31fe92d9e18a831316cd535612d92ed2599534e06e82b0950f0a6c54354d185121d5414854cfa1aa44ac2ae54cd858251e41a94973a2fe011c4b954cba52a18642f054c9a96601bc21681bf0bc5531e37086690c0617c44068704a98b194c11a54c3a20e4e54a3054c190da52fe38784d910bd52f62f18efd0bd152ee32f82450bc617a421691aca9734e5438154b786420bdaa5ac291019e0ac2a59c5e9252a06fa4d8c381136152c61c385af0e611f468d584db0b4e1f4444154afa8f24c2aa56c07d014952ae363949324ae4a0a889d113109d52a6304864f232e1e8c41c89bf046a113c34952278c121b1c327924727720a4c443922704ad529e1ac835b13254c2e15d94a701d241ec98582f4a94f0aec9af81c100d6080408982f4a94b022c0ac54a38d021bdc2fb85f904125286213861a8f830c1c13487a90f81527e0e48268a6cb1abc9b2549d843e435aa4dc29b248d04d69cd8125026a0bd2a4cc6eb20ba420c87b862b22dd525e51c8c7f01222b3aa4ac6df0dd62fbaa49c60928c15246332847aa8c31b94a30548f806e018401a805f06420bc2a46d15105e551b6014804928d9522e92386df075e521aa44d4790f59521e3049485a6064ee2923c66b0c9e4ee43049246a90719ac1b0829d0951195e1b08295041e195aa40c36306c2264aa3fc30f06fa3f6a8bac1cb22ea17fc8ac547d884e100aa3dc6cf0c12519aa3cc01f00460562a3bc70d0cf2084c1c888490f96207c19b86ab0b114e5e9cb868ca6df007c10b879680ff029403f936ea8eb16bc6725473856e0d7493743d38c120f4aa33c3110dca1c12a2bc35b28ad4c362e7930ca4271b6490952b98cba4ae2437c13f10dd06ae0f681aaa83f1084a0f52c78cc24b1a98fc427263d21fe21c887e8ffb1c443fe53478dd64d1a954c6db28cd107e032932a87a3107c1e8472f86b21cba08fc05f023d18c607392a8865b18c419653638db64d8a0efc43303bd1a8631286a0a1c31b34870546f857251baa36c67d28d926c633589b0821304bc08440e5825e039204bc0c5012d073e0f481ce82d716440b5522d8dc248b2a13c36b284d508622294209ee708047b9404d8406013268bc6f51a2d4b8e0f192e2937f193c4df52af86da4aba98ec0c126394b860ff92e0935308e44d454478196511a6b0c07b1ac151c609e932aa75b10849d64cd1819633426d7c42b1b5d0a7e379829ea4cb1b6c93253758cc24dd2785c4211e15436e21090daa18f00dc8635347871a4d1c871546f84220e34197546d8de64822a35d32f01160582a2ec35705365172a34d06f077150ce15f9432a5230864342839d2521519e0de926508da4322a32c75125cd518e4108588a8c30c4c38251a78d96469aa2fc72b0ea151761bb86fb10c5122e2d6848aa8b705442c34be186de2f82a2cc31317d1515e1bd8151268e0ccaa2ac58728a7133c39a415d840a0572a28c1ff037d513e42f87bd060d0bb609f811705da0baaa26c0d7014d512e36c85e6a89310bc2bd45038a061454361486f90de0baaa23c07b262a1a1c05a54458046048aa21c03d025a1d8295ac1bf256a0702a20c06f00d20ac2141c22105064792a1fc68709611f86102921706410f460fa81330ec1000e01887e10ec2000c1e8543d81aa508a005c0cf23e9001e003800a82130b44084543b9cae1842a1cc27f0c95006e00d83e4a86f022c044864aa86b036c2695433857a00a2a18c2070c35133606e84cc809f0664027537786b24ddaa17c2bd057e448aa16c103019e21f2a15c43708a14c5e34287470d6e192a147c069262d0a1e1478643050d50a6337826aa77b196c9de5427a1ae1b5c83b54258ba217341f3542380fa4272a10c09b043602327c8c1a91f2120461f785ff10214ca60949328a83f1514785538987c64e241e184aca83b100c6e98406a65f03dc997541980ea5062a0dc6111a57197469554198182) (ReplayFast.packedGroup 6 0x504c219955aa9831b245b68c55178e51ec15a85c90dca530230fd46110e621ac41c96010c3e4dfa37cd3f90bf6182430186f918022d2c5d28d33056a0a6c1be866f0cfa17dc0e4944f0c5e1f02affd37f10d5486e1ce921aaa2b4fe4a8a870b10e621ac41c96010c3e4dfc60095ff161d4dfe372937e8c3f172430f94ed169558065818ba52bff193ca7655158bf618243018c0116962e9469986e525820df433e886b0bee1eeca8a55fd8ace47aaafdc67d0be947ae2cc939d02a647ac41452cb8cc6026496554ed853653b2afcc70b28d351a443b518f8d92182432795f90e160c34179918f05e957e6439886d232e200c2ed84f7034a03ec17c503b9576550c5ec5013a0261c6c81d55f788560faaaedc5672bb557d641c882c90670de42e383b720de20caa5cc6690c061b84a5c55f38cb617a2af7c29b2bdd47c62b386c92aca18248f891970d4621cc38155f1862a51720d6d0d30ae903fe1ab81ad01fd539625d859529c9575e2b395db189d566e2b386c92a0f1b941898707104a575aa72c81920c10c2e62c829d178e539483094fd06261b94364837f2b36541c2d481750fae30ac62087bf104a1a0c37a830b28c256640e485fb0bee315aa72c3130ca21b2440f881d107220948a794612b32539461585fb18ae0d9c62055ef8cde1a3aaf6c039006e17a2af5c37f0771463e07d81a509ee463c2ed55e986c21ed2af3c39d293957962ba8f2ea6f71b248c6870b0fe24deaaf1c651153a2fe414e95650c121f944298692abc31b2438386e50475577e37a8552abbb5774a9d8ae506c22e92aeeca9f06c22d828f8c6c9079e47c4ab255db8b324e74aecd08120c14fe618a93f8a37716548dd55d78982575641585c6a6f717ec9bd518d8d922014412870b0e0e17ec351918d0bc1564e2b386c90982171c416882b232e2094ac992c18dca4b02870c4d921c1574e5e3953b18a948c6a029230aba33cec1d58f24ab9f545c1bf95cd8e823ceaae5c29b0cde36aaae4cd1d17ee54ec69055b980aa00a2ac7c1012b1d13e62b190bd2b7213d2257c1bd095e13e45c0400d801a1de290cc37d2431571e6d180a4ab8b18bc354832eab87054c0a68a54ab83197423b55bf82c6385aadec33d1ea156ee34384b2ab7317ec1e685e09cbb05c472e55b7861e492aadac6850e9d54260a89508ab6719a4ad944ed8e0613b44df556d82a255b2ad9c6032b320eb434655b1808e01242fc55af8c920962ad6c29b076d5416334950496c70c541898b62960b41bc1da4a91960a0a545484b4795be0a545a355ab870626a2ad3c6e52b4d56a621c8452ab4f0ad427746db8db64942ad2c14b0b1117c633486030dc217c2a95c29b2a55568e14e83baab430dfc1da559f875a3d72acec6f318e1566e0bd83b8ab33180c3708704ab2f3c8c4fe559585360df41dc5593977e55945e4559182a20d6c1bb956f0faa0edaac7cb670636563674a93ff1e85562e03293f2ab1303b408a5587a2fa061a8d2c025004e4692ac2c7110572468c3789086ab070544199558181f613da9c7d38f0bc10cce1bb8213066555fe2798f7caafb468c92b9460aacf0c54ab3505386b6414aabdc375250555e61ad831306ea0ecc3ea8bb5029a4a0aabbc3132aeb0dd446d91a290bb13d4404885ca34f06948d3557382a255848be8332aa6b084c1bb9534a17b1b2485e54b9a972441aab8c613022d55be8888bb52adb1624ab5c6330665539636494e4aaaf19b4aab4335866a1ebaab4d56122761ebaab3c2b7249555961e789bea9b35364382556386ae469aab0c15129f934be6978f30907b024441e4335a276420c19a44f9879a03ec27c555f875e3d5285ec6e321791a9635282d6a71f0f349c7555d80da556e035861a907b54bc31483cf107a26fa3dac653035218249ad85db0d4a1ed2aacc64f0c121a2aaabc4bd0d1555564df883190621a2a74dcfe127ae3a6aaa9c37902a20a741ac93bb24b508d611a84d902a210e43ce913b0b115546941954d2a9f1f242c4862d10c1389e0488e27295e3ef2a61c61321893be677c93e91d290f8e0de83e300421e5aa50c1512a9a53f294ec5f7294217e241fc66f0f5220e441f929d220d1e9e3348603298509a613487a70be103fe3e480ff22dd36ae32786091b5651eaaa4c7a9107209a4346929d83924a7237dc21305361bec197432d8cfa1bcc2fb41ad86ea0d5caa483b30542517415b86c9035903fe1ba83572a920ecc150954f0dca517415b87110d9218bc19686ad270e1ef443687b901fd553ea2e8357056e1b241ba954925060ecc3e482a1035b1ecc3df8825234e03fe16b80ff03595536388881d104621848bb862f066d552e1ab831506f20ed4aa4c6e506ae0adc18a87110fae1f542778bb50c5e45ba277c6c909dd06b63729461035a4682a54d4a90f95551e31d864904b955160d2935aaa870a749bb5541853a0edaa9fc8db250554f601b803304a954ee36483cf29264d544df5539853e1842a7bc5c90e220ae4a7b5535829a54d4a955537839217daa9ac7d5176a0cca1f1d2651e4610b41f15533888211e2a98d32f02c12e0636d8b80aa5f0f3ca79552d90a6209438547818f021f5296ac6e525a954ae1c183b6846b024432c8234aa5301ac03282a8aa4f035405155259e663b7c0ba8eb2aa471964424552183660972a8fcebf02fe))))) (q (q (q (ReplayFast.packedGroup 6 0xc9436483ff06b60544573871b031e056c7714b4b8e221b941ba82b92aa12c3e587829b2b212b9e36484d907fe05441ad846b2aa61c441928a9f0dca0ae4abd87c902b635ec43048c98e761cfc437d4372a610ffe45388a913ca550ca7b899914ae0dbc2359265037a4aa423683db042a086c12a9433242e4314905430b846a19841858a4b1a4231241b582bb24362a945a28adb05560a6c2f9430b846a19841858c5906d60aec90d8aa515d20aac15d921b169a0a542f98a5a861708d4330830b16ae0ffc1898bc70e360aec90d8aa505560c4c54f87e1853a17ce1b2933e89eb05a470243ff846a19841858b570e3613d41ff8bc70dca158c62086f51d4a136436b86c910de1f84556836507761f5c41294932b32518462a8c570bf6173433e83670bc2178cafd85f708ba507c2f9804f04f60a7a437c2b30e1e053c1bf818f02b60ee46bb87da8fc319841858b570e3613d41ff8bc70ac63104752855f09d6026436b86f50d86139c272871b029e0dfc0c7815b1dc23b7c77290c510de1f843a08271209201b45c084c52946580a1ffc71b0dae198415d921b154a0aac15d85630d92523c1ff829d06ca3ed493a8f2687ff486c54f88c915aa29fc37a907d256e0a6ca63873f031e36145739489286e4cbc1ff9208954b1b5c04c92452a1a1cec39f87f1a86e535a27ac6d70cc21b245a587f1178e207437292c110da13d45528ea58cc20a4c14e829b155a2c7404c85898d0a08543f1825a89eb1364364880309ea0f3427b870f06ca0594556858924ca18b462a885f0566463a5a5c4d90576486c0c78b4b044e0a741b28b7785563c9a5a5c2bb231e2d2c6008a9f04324aa25a5d18f0d924b041bf886d10ee200c83784f7077203ec14d82f9169606f453f4b578cc213ac9c2830b029e2ada552caa50fe31b24412918d0e16182462a430b8dae1b2445388a913f60dac15d921b136a0c2c2b18a3f0dea41f495b91dd0e7e51e44f28313298e29642e790a70792192a185c2bb243626d426c918f14ae2794364831325820df4a63887310da2964401867d0de612bc41f8998846b13ac2c782350616159c5ab8ea51df21fc45bb835b0ace1b2426085c710561ecc412956725822d7a3f8c3250ace13ac2c78a0d139a13048f88651062a51741ab8a4d13664064369865b0d0a0dc48c692cb0fe210d49bd845110da0f343d891a70bd13a962b384eb0b1e2e7c7528a509df3159c275858f1df23ff45bbcea516ed3ff62b386c909d613042e3882b104a4b047fe46a58d4a1c1a7fec31b16be0c540a24ef98ace1b244fc8a0d139a13048f88651062a2934369865b277a46341b6882b10a6265c2e095ef2972164411c959d149d2d5e2b384eb2bb62d5a752c315020205149eb92311d493a6e2cc920096af0c6c0a2831506262d5a0a2cffd1e86471c0a280690afd0c2e275858f06162bec74a8a0f16f2054418a810106363be257dca4b17360c5415b837915f53a563648e951752296c1b195692acd3a56275858f09b20c6c9fc8e9513ca550c7134e9589d60d6c0a895611df2208c08091772af62d82713d3f913ca03fc4e7430b89d6163c1858d2114b61c3c26c8c2597520d8c18a86c9063630146e086e5056a497c93e430b89d6163c1858a0f16f2308418a810106c63a6c1b68ab9053a2f6e5ea93d7108e3a3a5eacfbd2ae23a523dac36d24a50c2e275858f06364fe41858a4b17360404ac6430ba7f20c6c364870f09b2370455e830b0f6a176414e8e268bb31b2454f85d9151d1ed69fc831b1b8226644f289cf06c21ed437282b51fc2295c9c394d90e2a1c64a6e4bbf93ca57fc4e74abd8d922db45e389fb0bb34dfc15a83630f5e56da185c66327f20c6c1b682190e520c2c35a928b0bb10c2e9de8fe1174a0d8c52b423589d6163c2359385046a0c2a55bc18f02b63baa54ccc971a422ba462c8a5b152f0544ab088230f0a414a185c6c90616159c54b96052bb62af492b8bda952f575c612430b992e34846028ae90616296c1ba821106b255ca419d1ff253508d6275858f270a11ac36b82350ace2a6432d93bd06aa2a5c55b829d2a8657f45ea84c110652ade2b395fd153a2adc18984c1231a575254bc4eb0b1e11ac9c28a99277a0d5432d85670dae1b2454b829d177e576cacd8bc4977f159c5df8313231a2a963eb83ba952f2a94a838a969533528454c95432bfa2f5426095e29533564c54c8add153a54ec55b4a998ace1b2426c9081207653dc54c50818982558484085c6ab27263c8f8899aa943159c36494a1053a574c1b29593177e580618992c129e353c41dd55d393b627f4a9d89f0a9432a948f88aaea70b0dac9de9384846b13ac2c7846b107a4ef41aa836b061608d4b008bf6846b528414e95430422279411a8bd6a94313643648ab9153e2664372837505725282185cc2118920c2c556483d89d6163c23593852ba6582414e954313ca2f5c60086531079582655c8a9f2a762b92b03c35b06b22662ae9d5d318414e1623586d706d60aec394863d270958165fd8adf24af4b0492b91a2a89f2bc42ff8af6a03340649188fe096c72d8c3648d21175234d4602870f09b2172437282b52bfe4dfc2b1886b1a1e518491686f50bf634e433e85f703920dfca275603880a1552affd5ff25815806aa18ada8c9b12fc2ca864d237557a618a95e8aab7) (ReplayFast.packedGroup 6 0x443c8bf932f06a1002e00589d5062a159c57395e0801702642b3864d0016131444f889d013a47ac4f9409d8d0a4b2c1b68aa48017193426c870f0132089c2b386610d9213ac18d85d901fe02741b6800a81ff0c54a2e80ff134d002e18a870f013219844d4809d134a002ca3f8fdf1af6277204ec9a9062a27cc4ed86830882531caff864b13fe36fc10b86f3241210042ba400b85360c5404c8661043226941a7834b058602749a2921702b2002c09094370e7a545a04ed5d11f76096c04e91c6934b198410c80fd053602641b9873b0e7e57e485d818f291218243018443088a11045118a2528da02f44ee86d301e6573a2ecc9c1138e269418994c706fa4b043418441053619bcafc89d310e6192c2fd86f30bee1ea4106949e8b13050c275858914962e6c57d831502020d8c62488f50bb20e7410f8b0d0e36348456d829d14962e6c080831509d62f6a2eccd2109d62e6c18a8a4b02020d8c57d8c4911ea2b6c14e82ab0bb21c6c4b9c31b1f7916260a184eb0e1e13642c48ba914b60c540808363066a316447a8973073a087c586871b18492c36a7f834a92e72ba452d8ba906c62d3415582950bb21c6c4b98bd491eb0db410c94ff063623d22c4c4d9028608d43648589161a581c5ab8151066a2d2c5b04b5793322c3eaa189e4961b026453f89e8866b0d6c0a884d90d920adc19a956694ff1b2426c815106b62d2c5b08b0f2ace13143d78bdf227654224f4c22709b2389a2c4c1430b1208d24b9d3d71d1d229e14e829b14fd17667da93d729c63a322c4c4eb0d921c3c26c85890ac61f6c2af866106364fe44538bbf0bb20a4c15586130d0a045c4b9871b06e22f541ce81011fda0dfc5b04973a7f20c6c6dd8b0d1fc23f7410f845d0c9517665df93f90636136438785d8914f1b2438784d90b12158c3ed855f0cc202644f48b0d0432229c07e868525960e744b9921a961b4fe418d84d90e1e2db455e83631b71229e9fc831b0d9213ac10c88a702020d8ca7f88f59d264fa41a848a7843203f447a8b6116062e54a6386f5174e19f485d844522fe0d2c1a8874128f2056407792f08fb727ec51f86f5139e0c5445488a70cc20c6c4f286e5056a2d5c4cc829d06c257a452b85cd0da61f6c342839d043e192ca668b0c8fb726644da82ab243236c43ed4b579152229c1b68b57136a1a1455292ca96af08641b680990dea0c5445488a70cc2572ca638a5714b21b4c9de867d257242ec0da8b0d888a45fc8ed45898b120c2a0a2c14525ea48c484d8f7c8b132c3433084eb06364fe42c48b570e3605125abc68527f20c6c5df84d90e1e13ac5ab8fdf1b7236ec3098abd0afe486c10f805b00c6452a5dfc36506c62a3a2eccb570e3637042ec8fbc96af4fe418d84d90e1e36e47da85d9853a1762586c66109d60c6c9fc89e90b121a1410a92cb01fa2c3408083631d264a847ef4b0d91ea2db4552d17f243527a69fc831b09b21c3c38d836d1b822af22c4d3f906361b2427581450e3616244cec10106c63a4c9ff8f388b134fe45b08b03095f2674960430b89b21c3c36484eb13f60c2c4cc829d297229644e7831506362efc6df8db11cc6184c2bf430b939e0c5445488a70cc202641b6821906362efc2e485cb1b7e295c52c93bd252219f473187e30afe485c12d4143846a1984364830b0ace16240a18a51095e313c1ad8b0517f5242e6278a51031e056c3f0c14d1dc512be528836b0576486c5528b47055617cc56f41438b121f84364856713d20d6c5828143153a0de4108829d06b60edc3ec87d70faa1e8c4028bb5298a496c19781630d5613da0a1c6c90ace27a41ad8b051212242c36b866101320dbc23584af161a1a14262821525962f74221844508b212fca1981431e9912be3648b0506ee084c14d83b70fae1f544028bb5065e1aac159918f095e2fe2582c31306ea2c1496049e98ace1b244f186e50626550c960899710ee02641b7846b20de56544d98685042a4aa43f190c92a8a29323f0c5890ace1b243308b571df21f844038bc515560c4c960829d06ca53c23f0c2ab13d22f1454e836b0fc127a618992c110ee41bcaca8a7d053a27a277cc66101320dbc5528bc5258221cc43a87a90eae170c2e38591097212fc61486830882131432584b316360834054829b06fa50a25abc9f906d60aec90d8aa50472265ca5c8a4f0cfa1bcc4f192c106fa20fc43945898ace16245ab8ea589b23a6a582cb0510ed2d5e2b386c916ae27aa6bdd30f0ae91626afe858896230eec344870a8b1313642b38e9b0b1127a61b283ba933b0df414d94688b13159c3648589100e2d5c4ed480786d6579a2c4c64d09b2159c36b86610d9213ac4d4858905562674186831313b627744c5836b24da1a0ca5c80fb13d213dc2e786f3100e0bac588883f0282536a4cec9a9053619342b386d70cc21b24275899d297235dc4ed89dd112a225c4f482bb0de642e48ee818f2bc935de2b386c916af4b04573c8750eae4e724cec9a90536193426c85670dae1b244c6898b13220dac15d837d298e1a0c8c795f9133a266c2fd86f3206d162614d836f154a276c189837d2bf217ec3049596861708d41858ae7149616246904b45949616265fb835b0cc20c4caa18375057255e456d86fb052602641b7846b0b122d12573c6c909b22b9c52d835b02a22d2c6024ae789b2)) (q (ReplayFast.packedGroup 6 0x496ca2b87cd0c52518a53fc00b09de2de436b837b28be422c3918c950cc6325c55c883d853a491a1c9c1530b5e0e4c2c245b58b66341a19ac00b066a326c6928c5d107a16d41b78a5f152e2bb241ec00b193613ac3a8908b1a6e0f3c41e87230dae2eb418a835714fd20f68458d370cc634fc576860906b240749c0901087d7326c27593bd1fc234dca0283cf07d6403a19ac589066a312438784d9107a2db418a831b1b922af219ac83d15f60cd40058e94907b2d842c4800b09d60dbc5e38a990cb620f219ac00b16f20cd45074bc78dae41ca5b0c58921161be436b8b611892530462c4b618dae2d825d3cc0125aa2e925b0c589001613ac2c789a520352a96410906094ff3f9c808940507d51be62c4800b09d61a862c78724872b229c57482951699002e350800b0d920e541aa86f914fe0e0455283630ea2422c52d948b14ad2a9600586a1072a1be453f838106aa1b243a88ba92116522c5d24a7f96c20d8c4f246f9975a199e1b18a5e872b198435093f90636002c1ca8aa50e1a1b7c37c8381174e29fc5e38dcb1b923fccad3833b110a20bc87b86670c9611042574bc780161d4253fca7f17351be637c8aa4977f3fcc38d8fec974f1a849fc831b00162f1a552c00b1a4a1364387800b18121b943508bad056a4fe418d86c9154a297c93e87af26fe371438d8dc8954b002c60486a1175a4fe418d86c91b724dfc3d7927d14bd0e5635093f90d922a9436f8ba707022efc2778c4909b20e5462c4bc78ea23f9a5dfcb6d17360ae426c880a974f1a845b084ef178d1a86350800b172b19845ca46f997ee279436f86f8972b1d443f646a18dae198400586a115cf0d5421f48f590c2444495946a18d42312426c8aa5178e0e0436b866100161d4462c872311ea0dbc55646a1954a1a84573480b8e1a202a552c00b18ba302452f8d2506b61b2426c8aa496af0d6c1ba814d2a7d23ce3888bb511e52d2e2d3923d10a92d1633c90f69623220c87b4b0d93f613bc4e74b059d121c6c7434a7f8df2273a438c36110e10e5636f86610d924ee4a439485110a31542fd88050da617841e6839513f523d614e866b0d924ee49238887110a222c62a8839100a41bc88383b30bf64e3a350c37b09de4ee4441888b22222ed483786a1173613644e789a52ad91a865da911100161d4433086d70e460d541b7908f2a822b6a317c4cf239513be1bd86df0e1a0c5415b83570c5e13bc3e486a0901718bc356886122ee1a8644293988c5f18bc35047db989227ec37cc5af2962053c267929a8c3f1c6c77145b5975a0cd452f44af895e16d42d78cbc895f34942d68cca88bb10ac2bf43ff8d0a4532185c6d30bd106b6034933a80171b2400583ff101612bc47a870f09b21984185831b27f237248028abd035a11741b692e721163f9c35795150df20d8c30f8b6088bb0aac4538fc2835b372c2758685222e44641ce821f0d5e1aec1a9864b035a4fa422e90011d3213cc7fb430b87fe202c25788f509b21c3c36487db0ac60c2a4f4c101200a4f5c75348f5895e002c2758b9b1892292c18a810106c623d456d829d06363a64ab88fc2895f002c2758ba91a42316452d831502020d8c26c88f515d2296c5d48101062a13ac25785631a1e1bd488c8b4d05560a547e193d71d21202e1ff800b064a26944058afb06364fe46e58fe713d229fc1b849e987fe202c57d89e916ad202e5d48d21066a296a1ffc00b07fe202c33087ed13f6063c0ad8b01829e3bc254fc18f1f11202e62486610fd90ffe573800b0d922c0426c86610dae0ffc391815106b60dbc5a58a9f0ca6202c3e9884f10d655041b995b322f6300a405d08310152c065a28ae78d9234846028a5b09b205441ad8b4a934b0d5c4d24aa582a22d2a4d2c35b139d261e18d93f92009242e1a1864a91e7571442f48a586f20cba405c21122c520268be929a8d4b0d64abb45d98d924c149604145888211da0a1c15329f9002e3648235028616242b3800b028a22942ec8b9f062a04041b18987095d17662b386c90bb22a3414e83652c022d7a257c6c9062a04041b184f7101620243dc88750d490516005856709d622942578b9f062a04041b1814511ea1c6c48544af8ace1b242ec88f311e212bc04e8b6b06b62c145af45d98ace1b2418a810106c617644c3c6a30d5653ac38344af96022d7c18984ae914b159c75245d98ace1b2418a810106c613dc4058805101241bc41588751622171a005c5670d92002c2ec89e314a2265c4e6829d062a4b0444fc877113b41bcaf545d98016159c364870f09b217644ea899f06c2275418a831b13d657fc6e0871b1b71176600586610bb22274afe864d062a136438785670d920c6c44f92dd13b60dc46dc95fe913f1a1418a84d90e1e159c33086c9043e227c38d8dc31b82192caff844113b9227e10f839d0d0a198490d834f0d7e0b0ca1b8158913b0c5426c870f0ace1b24155889f28ba261c14e889c913f136438785670d9226a414d889d862a0c6c7de8db10e3657fc7da83611315176632685670d92271c4c4829d2972274c85c85d9043e270c9bb89c08bb32624a5c89d30b9e176207fc38321523ca2005c6c90016273452888a5114603fc4d9809d13f2552c4f140ff862a228c45280990cc257c44fc836d0432278cae594c7149a293c36993bd257219f437981b52176) (q (ReplayFast.packedGroup 6 0x2c6498d0f10ea1d5c3b2835b0ace287c52884bf0b8d2db633684bf2ab11d9618986c9046e1b9415c87110016159c687886d10d62ed48d18b6d19260d541ab8c970ec934d64d18ea713b11d962758d3519fe15d48008def06361d9436b84d70e46198c5694d3595c63a9c5d14c978ea20c4c0058d0f10da2ed48d18b6d19260d6c43b906f046a265c5288099098a56544d94c938626343c5bcc87720de56825b6cd0f10da2ed488892988d370dd436486e509b22db211bc2370d921b945bc8313071a1a6c9dc8dc495d31bdc6dd4237871a1a6c8bc93b928ea1cac6e586d526ea0e3434d93b90ea2422c39186631926325c6908a5b1a6a08dc5744c938d3645e41c693b90b2e37346498a511fba349a34dc885104a40644418bb523460c4c7fe888b20de44446e5838d20361a6c7fb899313324dd4743898ea037220c5da91a306263ff4445906f110a20946e5838d0e561d448458ff71336524c4cf4ffd9b96198c7fe86c528be1c8a7fec885104a3ff480ccd0f00153ff67fe8883176a2214412838d28c217ec80c8f232036389c5199493146d406e671949319c92f86331945f17c140661c683131ffa222c83783b520230d6c1ab89c8a01f1d44845500599c2159466b4ffd8cc6372c395843f8daa10fa7fbc35b0769389e1ad8e269fdb085c0eb4fe787820f92317cbb5222218ba7efc6d9276534e63bb93289a1f1b242b392c0998f1a9c72c4c03897e1a3a405c4c10ca21a3a3e3c59f20fd18be955858a86bf1b2ca33433783664dba11bc6550d8e0ae4372838d066e05441088c0306be18bc11b93471d1e1f1c4058cc70abe19c4687859109aa478c69c4fdd8caa0844601835f012208dc9a387cb22ee18a43f9888b08a616fc8bc433782a2165c3e383369f8726fc63783cd0abe145a637c6c7230908de36386e50422300c1af8091268e1f2c3e486290fe61e8c4128455046e175c3814ba7897e13046374b7389822dca319c42b0a3d18be33b8db90c5e2e9c443462f9b7216ac3174337866e18ac3199454974f1a9c5d34fbd842a53527ddc3cd0a3d3be688885869d4f198c5f04e99801633ba74ac68725993a4e2b285c09d230c4c1844e8fa2ee222c3e6882109b6169c39a86290b15003600693289d1b436c28e4e89a4ce041a743c99703bb165c72c41af832e07740d74e2782a24a0a6e6c38d277245e42cb8ade9b970d541c68313293223626e2cb5714a1370e2b3800a9b83167c83a4dbf864a0dc26ddc4010ab936e633b85ab0e6936c667a864a9af7059c70e485d8b920f3c42e4d3f8cba443c01483db08e513e636484f89a6f163c9c24d338d0e4b2a5edc1bd24ca11b412a4b6d85721c3c0a98b6d2a9e2f6a683c0f1024d332e3049554997b19f43799536993718dc8c1847b0852134262ac2bb05f203a49af4c2587f60f2a602c57f0ab1300e1af946e89db13b49dc4bfb84224d1a244c4370d16480c2444bdf81e6049a5eed09905112f6e9e5833697af182487589be97ab0dac86b863d0fd92ea608d85a9029e457490f8584974f1c4410884372a452e96364920c96f316bc5bc4b7f839617c25bcc38b05721c4426c815316da162c319862d210e219a5b6c38b0572054caa64b638c0617ba5b0c6df22a92d1626791aa962350dc0af48f58e1e1cb444288f5110513e626b84f8961b4eb42394861872219e4109931089ef13dc851858289db18242e486df0e1a1b244438885232e2094276886096071d243a586830b712bee321825a95db417484193988ac71824699452f8dc6158c26b880f104a14bc90190bc95732ae45bc4abd833a1b0a55ccba9097a2dfa54cc6f50d852a5e1d18f6290e30c5436f887094ff0de41c38c5c93d300e401a8ff4930f0b7c361483d86262d5a3edc66f29e50cd63df882506124b0408c936886531d44957400b866a1cac00584eb0652163c3a889868d43100437b867f241116261c28b4486530cd43958329001613ac1b586d70fb50cd6194800b09d60cd42c4836b0b1e297cac78bac8b130cd4194800b09d60dac2c4858f130d199e14a92928bbb0a5479843eb831e3d0a19ac6a1066a002c275858f175a0c54005866707d50cd6350833506521b242c4908b06364fe46e48dcd1fce572426c8439107a086433192af029653f440f881d232e1fcc2ee8ba6907b57745b146a1801613ac36b86a10fb7163c37cc7510e491a8636b86f8866b0cd40058c9b09d61a845bc83150b12163c4f48a0e8d430dac19443358016326c194833516f21624551908b165632545eb95cb192d0cd60058c9b09d6162436b86a086530ca419a86df0fb50ca619a86df06f613bc53f832906aa20f45cd84d9152e2c3241ec32906aa0cd453f837b0dbe0dbc41e8adb1332136454bc1512ae655bc3158b10907b0dec108883d0d4a55cc4f2483d952e2fda194c33514fe13bc1bd86df0d9220f426c843915722a648458abd0e461b5c5478ba50b9219541948b03042a489c5d443298e1a084c33c947726260ca49c64abd8cc62ba457293b9237e559255cc335107a29fc21c821106b21964352937d18092a66a2f8334907b13bc1bd8b9b0dae517c84587231a3a198c690883d15b52a5e15c837b0dbe1b2410883592afa4d1c40585fb0ce219dc26b8d1f197a0d9c6834a7f89de0dec36f800b16f2324426c8a7f06de283c55c81510422) (ReplayFast.packedGroup 6 0xd341a786b50d760b0c31e8643044a52cc90483c10051027e6d1809e98ab4ae4657908d253a540c62a8fb715d54ae662a8aeb06ca2972846d08d253b4a741b58baaa53b301c163831b061e063c6578a5d1dc2053c691508d980e32bc62a8aeb245e0aec5d5831b06c20c3c8464caf995e348a7e2c30f175532be94e8d4118aa2bac52e8365195e0cf41ce8fb7831e2d3c14a8b76995f301c62a8aeb14ba0d949498d3d053a32bc7e2836b17560c6c1878fb6995f4a746a08c072526315415586132986201c86c8caf17554a762d7929ca5671d44393529da5264a7444191110e56052c2c3929b087233c464c92ab8ea247ca94ec82f180d4a6689d905d0b0e161431486a30e691dfe2c3877f20a94a4e1bf8c0697db1c645f6868c98ab0db462a4edd822a4fa476e529184c202ac05e8e3aa517198c941c75124171c8c39386d50b1d31566038c5517560c6c1878a5d06c642360c78f3898ab25a44b386d705765434a858369211a3264332937501323a9c9418c549a870da4a8682bb1702482c6a1932aa11b198c36b8369089a5434a8582bb12d2259c04c8ea7211a4a0e0d9910b0ea149f603e8028a47b48f42c352678dd6301a930d29b0b0e33c421c858d1931497e1088359065d496636b8061006e00d402f94b6a2a71b5c17982ed05f106de0db90c70bf2454c2fb48058de619f44029048a4af4ce41db4805900a17da92ac3ed2601204608d8ebe8ce719cc40852338626193c3049232a497063c7c1524589b6054c2c55233853619bc9cb521f86b255d2848c153087642443c39111176a162c35585e4a433166491c520d9f121d047c251fd8b323e128e8c6e323a116c62d8919710e6159c81c86a323f9480e37093a8998716846614835879e1b7c3358609137e54bc41a919720ba21cc87b83ad0e09393e72785f8a403182463151ffa27648ca8edc3fb095946ae18995a0a34f1b7c5b092eb18dd463e0ad93250432096a8c6cb15071a2c828c2c64909420a428bec5990b523442871c5991dd9421e38682b9210e438a8bcc3811825458e33591389f6316a47d8515d87fa48223fed13b21061ff28a9c4270406186a0dcc04f03724a7261bc5a3186d453e29e8574a2973d6c7e4952921b133f633b85ab0e5921562d3945310a933de1ad953498c71b7c9818b6098af33dc68085ff19f90f4e1e993fc989b27e42e389e2986f0e1c92a49ffa296308c61b8c5718c6159c62684d9240227fa8a5cc570b32313289ac599258543ae34184aca1ab1094203507f8b4241fa611cc231899431689b94349a6b0c5480c4c619052209c888905d03ba1a8c3984c23a18a308c21c8c570b3234d489d8827226a318269acd350b0d43164ff814f02b6063c838c58d1dd540661c3905f193d1dbe3b79328a00719ac14e836520e13e760a78eec9f3310e43e84e27862a1b2c382469b853a1a6a6e4c43b0cee1f4242fc6df0e591b4615a86d110bd133e2cb8587099e20ba69ac14f13fd284e1c38a0483c7078c5094d2f849250f25ddc0cf055d2ece21580390086033c0ae4ba39ed63e0c2798e8096f31b2c3d98825261253741af499d86da41ca3dcd4af1a5d1ec606a82b08bb30c4c364899d06aa17642fd8b7928c117663d8899d06360c4c2ec90090bc31c6c80145d98f72196c36985e1079a002c2b385d909b22e8a43bcf9d0e363e623dccbb30c122eea3d8c99d06aa1b2418d8313001a0ad43d885fb10ee0db43dc8d352612268c0d281a921e6299a43bc2b50d920c4c502924b0f731ee443b90188f631b24a30886d0f620c4c15a8d350dca372269ac3632495267618d899d1a6a002c687886d056a0c4c37286c91b932954a5f87511b91267618d899d1a6b002c2b38d0f10ea1d5c9ce8ba2933b13ac189899c95cf0294a56822506a123ce00e88bb80ca044245bc21f24b11ab626d85a523950c260a88595278101e669583e126c1003635682370612003436588bb116e0c4c1ba87511d4e01e45d148bb844e1d4469a48b78cc623ca2c0cf4902ab3ce438d8f42801b20f4006407991b6389a006c2372146276418d8a5f117622dc573866306121b54189837505721c4419286e50ea229c48f98ff31b92055450c8a55074255ec260800d1ff6299c26580791a6612442c09006a1471d447534ae78cc60c24479c6d515cd055618988da801b0c4c1ba82b90dca524ca55886d02aa23cc26e800c8f7720e43e546ad907a08dc538954313450c262e38237107a28ea082c0e302090b5621c8848834f43cc6d085f680f31b2c356885f0f7221b416a400da8f621ac3dd886d0f622ed437286c726b6069c15c85c706ea0d5ca55832f05ae0c2403c800c85ab0b54a6e8704835f078c0d75081870a526a08fc057023d1b6e2e686da8b631b342d84f73833a3dca23ec03f08f91ffe36587fea0fb019c269507580ce186a839c66320b541860ce93669fbb19547ee50538c6e454a824c6f32bf540ee37a903690cb1b5c43250378e8e42c43a54805809e539a27cc805104a13e280ec65b2bd9406e3048dee9fbb0f3c7ee4ffd8f8a0cba5d2c5ff174a4d5481c4ff780d249827eec4bb28553a1e3048c6f272a37ba649c6690c06324a6f7c66d097e1a2a6e6c6690d15372e37a86c30aba43546ddc13b0aa1325e1e685fb22bd324e9d190388ecb172497f8c6e8d3719448a745c78d36)))) (q (q (ReplayFast.packedGroup 6 0x44c6c886bd0d6218042148d75284a146c9a98d988c03063c6c886011b5e366249ac61109e118060898d5b0152364431f86450d7a17342e785d10d6218042588421220a4eb41f2854d135635a40ad8d5102d2363419e817d1b1d18066ca8d97022624d46c886b70d7a17342e790db1b26120c300927d01de15646b48529196a32dc6678d9d197717fc65d4ccf8d7a17342e886b1085a42349f246018226356c6a8816927de3632264c5cd0b9e334c66785fd0c02132209ec71b1b3d044e6c880e9022614449a3813d1b3124d66ca8d97015218fc322804500924cec6b484b1126a364a09ec0e90226144432285cd0c72174409e8e6107ca428423c4e61827a39829aac6310ab14d1e07481130a224c146cc4113a84a01b40894dd9890a121c6ec533f884a150299dc6b70d7a4ce602280490ab14ac602192b0a3ef05048fb532d8b9a173c9fb532b81ce440a105c5cd0b9e082a989c47325da12c2988c2c727614c26234944ca60b04f476b52618086498256acad5012232126c8c18f1b2149f62e985d1006649f2981c1f91f9f09cc7e753018a7a15f297fc27523e94b3601f81e90eb94b0e35f86b11a7a0bd450852c184920aaa94fc5ff0bfa05b2949c5cf0ba607e40ed40cd819a500a933cd6902e23562930c0350ba6174404180e90051495e4f7800d140917b62f68d929aeb17342e88d748bdb360c2f68d9ca373173c2e993aa97e330f45f8800d1a0946d60c78d9ea3430814a69518785ce4f5a6eacdd51b3945f60748ca2a2f310cc8b9c207257134ee2e685d31a7542466c2822b1b1942162e685cf04124212846c9ab07c9421621686169f8b35446c2822d1b013ede02e95b89dbb46e46ad4db380c201741544da59b6636941168d549d1f0f3428e4969887625a26ebc46507c915062e785d10a82101a6a6c50d1a9937568da8d809aa737646ea844f1aa536e69d885568197032c0384db783fa3f3a30ac5cd0b9e01a430a4d4d885650926a0c6891b6d34f62e685d3048a34ee0ff81c09a5b501c6fa44f19b3a13c46c24d239b4a175c6eb4d198c8a1af42e686390ba21ac4214842b08f2146c1f4478d81de1e3230ac0670c2934467fb8d01885e1342678c42f230d335678d8e1d045a3cda664c00b0285329e14a829d11c5326621693888f6f1b7c2cb86c91b8647fc3db4c659b861c1a62ac4df224d304e7ae871b1e9530163418441096d217e8f9857e8cef19dc42f405b80ae016c2be4bb98cfa1bccad84bab884a10bc2564ba58536495caf74b51884a4cb42a0802508052be6107917295d71b845d24a6f8cbe06d49b74981808a01242ae493d927a24ec014497f8c62155a4bec6bb299d25ee2df8f5890bb040c43e483b8092505a3c2c12118091e0e2208465078212c23bfc5990b4634c2199d1f326ea1b5439c92be8613198c39442998d9a21720b7c7510e4105b6696814314de05b46a687510b2e20ec441888b222241bc64c814b02a23194957879f15f22ee48bc8365175505b60a1859902de2d445758a6f02da31944038bb906121f54888814f05310c265378363175505b65758a6f02a20d6c14c88230f0a45dc837816d0662061c92d83b501f60acc5dc8af9061a1b5c1b782f48533063c609416f95d629bc0a1897f12f61dfc632815106b60ccc3e6908310421d5c3c187d30612161c2e185c502da05bc1db8439083604c4063829909911dfe3bf8aeb031e29bc0a78a6f130225f4609882320de416457c836d18aa1d04a858f4b06c62ee262ac0990cc63d7c7768f85068e51e4389910a98274a6c2c285871a02136c21c843b1a32329c66a858d0b6e3e123bfccc918ca304c1308a6f18aa2be415582950efe329c33091f30fda34045dc831b02020c3c74593ff1e491dfe5378439029e1dfa62acc550daa4b9a664ca6f02a20d6c19987cd104232662c3929b087234048f98ca69077050c2cb9179107506de0d981b68f0f0de42d69090830b046c31787870309316e1b5949c98ab29bc6808c131d4e0db410c8bb906363b7418794ee980f198c1b68219210a1ca25d5c3b5061e304a5a7cec30e823b1a575c37f1825297605a91f5253d20ee4178c128dcf1104add46718dd216cc39a41439a461b9c3388c5518b629740a881431f6e208493086f90daa4a6c67846e7828616bc6a0467198aa316c52e8151028635041bd8b4f1a2219c469d86f70dce2eac0c387c922ee1efc4458c991b723324200867f0bf207248d08c068dcf050c6a0836f15d6499c62a8c5b028635041bd8a5d02a2496c8bb888b21f234f2338cc5518b629740a18d410ce21b9c41d836f15d60844a2b483b9756050c6a08c5518b60dec52e81511076061a64cc14324ce35025a7c1431a823edc4108c5518b629741bd85a70dd2136c1ad81510b163a3cab541438286332421d8fb71042315462d815312d316b42c341439a7a2d3c846917d0dea1a0c9498aeb01323edc4108c5518b625a44b392cb098a3264603814319e21b5426f8a5d0d862d5ca178fc4a11b34f49498aeb086a34cc5a7cb4f211a0a6c62a8c5b2a6a29728becd1109b63edc4108c5518b6054c8be858aa527315462d8359042234f414e92932776418a7fec6531ffa4e4a95cc5cf0b9a185a94ec37928e5423662a8c5b06b629727dbc7cd14ba348c62a8c5b06b60544abd8c06995f080c0e047ad8f5a) (q (ReplayFast.packedGroup 6 0x102620489570b3e24da208c9290b2e249a204c5970b5624e21f9c6d320390fc60808e6881fb085433180fc87d3011c02186490c820a421efc4211fcd0b96042864a855303442118497194a1012105c38706f22c8a0f1d19f246e10220e7d2a10dae0baa0d5c4ff0a1e1b0a0cbccc9146104de11f923e826317ec09841139402044c501413186ce27fa089c11313e61b544fa81311b861b5c4e1831513f61b14358864f0c1257a42d8870b131a27c443984c5107253b44d4411382261b544fa41138dae270c18a89fb0d8a370c08981318da627f2096c59100e5044e32786092a5a406a082c0330ba6174495840e7886245ca065c3bd07e1025e1058a1680f70114995407799da17fc675403b80162e22017c9e1046e27da002c18f007636446ac8005085a45cc8428cd31b2200ec6ac802f000a10b495c8d891b0a07c46ca80c91ab604bc01685d10b9a4f94275842d07ca010c01c86450c72174c0fe82031b0636046f5803f00ee365c6d7847900f600a407081070ef21dec3b181ab21860c0c2a08d6880ef00fc6c280c91ab600b42af841b199e04140f1402f8ba21734002813127c900166698d9d000a36040f7802f008600e42e785d31b2a10740898d4d1b2e04b46c280cb019201dc3c894431ad2039c881807b1f8a4eac6c1931125c501de9308d790eda36642e685d10a2222441f48d51089a01dc04b412d822636542e685d1025a031c6a888911b3104b60028d812606360c0cb80cf022635346cb8d9d1b2a10740f7802f008600e42e985d1026e354403d802901ce35a4096847d06064f3c6c441379b0600fc6ce8d95083a36040f7802f0b9a17441ef875f0f36073c6c48137011e360c6ce81ef0c8a173431c84790a224eb443d85ed264235a20e7cd9d083a36040f78d83007e00bc1ef875f0f36023c0cb8647040a43342108d93039e0b9413092fd21920aa21efcd4d1b2e04cc0968d891ad2081486682e507be21ea172c5cd0ba204de1f481318a223662089cd9d1b2a10746ad81131aa2031c1728137025e04c46c48bb31b2d04de0028d812606360c0cb803f1b3a07bc01780390b9a17443ae876b0eea0fcc6bc931b026e4c9a1f9d3031b06033c02180830f1a35a423e830525fe363a172c1131b3a001432385cd0c72173c2788fc504b22bc494f8af6826f13ac22683e8822713249764005800a3662065cd891b3a1c0406540059b3a00146c481f519a6365420e85cd0ba617446d78d9702661c0406592c325c234f469d851124c235446c6822707d24eb46bc80c7089a364c0b380411101032e278816c800b36746698d950b9a174c10093cd281e070416382e51ab6032c6cb81311b32001423692ec800b00b46c68227083a191c31c8d5104b6031c0b48005259a3f3c6c140cb808600e432285cd0c7217442158daf028e0f940658478820b17342e98227195e3f1206dd32d028500ee6c885cd0b9e1744089803b08fe436c09b80db284a4f94214810487a3193c66540db9b22036c2e7847f21b617343088105a7b637942418dde81b736449828d7501b61af43588104826f173c23f90db0d6e1af42e685d11b26120c2438d951b3610a46ba8137284a0f946a884eb089a00ac06094190eda1ddc40a83d11a9a365c20886311ad215642949443025a290c0f0856f0c0e4ae46ce43d189d61af43588d5b0a364ca46b4813b260100ee0898d910076063c6c983d10b9a174421083e5275a173c88290db015218fc32284b30a9a35a41f984c988da36621f9c44d09d6191431c8d5108f25064288876d1a72356a1e8c5cd1b2610849d685cf21b61af43588d75092a366c0bf8d690a8218c428d403b822602a46c8863f0c8a17342e783ed0c0200ec9f183d10962379451284c914450f4635e86b1085235d406d9425260a04168e3851a815b04a4082403b8b9a173c2e88d95085235d409b942507ca3544226802b00ea030404a876d0ed21dcc0568261007636dc6c18265223e361201dc7770fba13ac01d8d9d08260f446cb8d4d1ab64ca46b483f31b1204bc0fa876087e746e46ce841307da17b41f9852327350f46209803b0d7a1ac42af83d10a363624a078d8103de510c3188d688c030fb408980a90c7e191425c84b1031e36446cc85cd0ba235942e78a250b9a288c6ce84c98bfe28a2242c7410b79044e6c88113031e35e42428d990b9a17444488d5b1b3e059438d8d8c890b35e401d80a90c7e19142e685d11aa200ac76e80c102ce35346cc8d8d1b2e35d42428511230e433c6ca84b11b260fa49f28d89090611346ce81330e021322292cdf91a82379a242cd75007218fc32286bd0d7e17342e7804921b644149d691d7096614442a680f8826f17342e884291bad044e0898601090a04dc7308d91122637cc0bf8d6e826f364432286bd0b9a18e42e886b1026e3464a1283e50a364d4c23c41378152364431f86450b9e35d425990db026e37646f184831bb904de6c88daf0b9e436c35e86b70aa604dc29285cd196a32dc6598cbb1b2236bc2e68d750ba235ac6b2c42d1ac935ae6fb8de50b7e37b2292cd711ada14942938d6a9adb376c2968d6c826f04dc97244858c0202a46c886b70c7e191435e85cf1b36334c2598d9521b612146c98d991b5e365ca0685530a4a32ca489c5cd0ba201f4236891327a9398602280ef24f9334e6ba8d988c03) (ReplayFast.packedGroup 6 0x77635181dd05a6240c14c8237123210244768311102a1b1c20892011259077635188150baa077420d88150baa0b4c14c872b00ba0184031861b09a61d4401980391c5640cc227904688130aec92c41dd902a1a8c14c81dd0cee157c3818409234e2592381c05f00c6205435181dd0cee15f42af86c705321b7c2ea80610f561c0c435905d10ea258c30d836690eb0a642d791288f5717ec2ff836712c519de14c8035007210e436f86d50a3a135426f89510b4e160c41088890e620e0448641dd8d460a642cb81dd0f56157c2b288750cee224644487570f8d21d601a803912661b548e447ab83ba0a6440a86a30b2e224449d8dc120ae19da0eec2990b2e1a8c36f803500721eac1b9873118c2220c888890703b91eae40a86a30d8e0a6436f8035007222543d585fb118221d4381855f12120a6426f88f090eb0a642cb86a30dbe00d401c886b10ea47fc3ab890789aa1b54974851c9183213491291d08f571eac14c86a30b2e1b7c48981dd23fe208441388892252230491c890692270a6435186df102a135426d8907122e244c89488c09227221441289129183230414c49178d46205414c85ff11830dec61147ab8f560a6440a86a30b2e1b7c3988885110620948888bb503ba213426a86ab122617ec2ff89071181244e363803500721c0c2af89098daa1472483c29906ce23c648e8237120d230692f8c22912b0a642cb86a30dbe230444a87309183087c14c85970872205435186c70dbe00d401c88851106209488881dd0b0e13540a583530d6a0aec28e855f0ed21c1a44ac7ab05320e0402f805d00661b5418f8195112a02441b28e1d0e3638323d5c299102a1a8c2cb88910f55228611b88c08f571eac46648918caa19ac30484c116862d823d5c2150d46017c02e8033006e1b5407e8663063e0dbc12c81950e361eac47c8881862a3d223e8c09111651a8e169892f0532050c36a895f0b2e10e40b6866b09821f444aa84df233220a4413911120ba07743519154902b20541f9896e902b20541f98960902b0fcc40a82d3053224ac4b6866b0ca21304345884f20ba25642cb8b60902b0b4c14c872b00ba00dc01c80630bf6512c495896112da134c260890f12de017c030875106420c4c7fd45ed8b3e19da2f0c60312d5106e4ad860912b10c7e02f80350072018c40a42d380be00d401c80630daa163440a4299853217b44c1806100c60fcc30d89851102106c163898500be00d401b8061122e0c7c1888f9b1d2e402416985e11fc9106e14c85ed0835220602f805d006e00e403080630bf61824a258970902b14649ac851e8837106c47f4421884211ea3eec37f1a95180602f80350072018c30046738022003c009801512ca05b449e895312da25d42b286728f371d6c42645ed80be01740c585ec8f1b05e40b88ec28ef7391c0ba8e2e8bdb1deca4786d70eba17b4342805f00ba00d4008800f0072018c0b0871b0242496435d86c10e8e1d2428e85910afa16dc05b8e49169e05c4778477b80c2017c19185ed0eea1e344808011001e05843bd89088f1b17b43ba806100be0c8c008800f0f1a23ac0b0877b11e11e362f6877500260044162805f02420184191878c8f233c441698f388f1b0dfc01a80330022003c01b86d502c2544c75a8deb1dc2382c7378f3b0e86046c361816309be22823bdc1531dc11dd63b488fb061e24523aec05f006a00e4031875d0a311dae2cc8f528ed30c4c18a88e88ebf1b0428f475d8afa137c36a851e8c0f1abc35c851e8bdb017c01a803900c617b463886018d5e1ae437a857d0a3917b61ce8035007217b435a86010d821472300c39d043e1a1402f800f00c2018c2be85b70a725344834904907e6186a2f6c21f0022003c0ac83528b631d04776456f9dca257475c45418b3a4e7a294d3c30b09135e01a80390851125e73d95bf1dd510a67b3957f1cf5108622084d0853310a414c842088fb0c547fa429988520a64008800f02bd0a66214829908fa246c02f805d1286054c0c98ef088fb017c031857f00be017401a803903262e8a14cc42908fa125c491891512ce14a44b3816d0d0a017c02e806100c60fcc30d896f0532255498783670326257c4bc85990bfa42aa14cc3f312de1b342e482b90e22135c37885610532561449788cf08824b2a294c93f00be0174031857f09a205b425f805f00ba0dd42948741032616847bb4529806a00e480f902309e63a7a24bc42908fa125c49085c71221125e214847d001610a402f80630afe11f424b8609099313242e384f187e6247a264c3f3121d125e2b3805f00ba018403183f30c36064c7c044838dc2180c81c447d929a017c008806108fa1d04482832102420c4c02f805d0326544a23ec91b120a253402f806106260dd4190894d00c2018c1f9894b128e186c3048ff0885310a4342839d043e0174019800f002a00e4031847d069e0d4c8a3881b0d7e1c6c38c848307fe0a3425184d108ea112a23ec4290d0a0e7410f805f00ba0184031847d227e0a7c84b828909070174030836d056111f610f8429073a11f439c8483090f0db407e447d8d0a017c02e806100c645ec84b847d0521120e342805d0026018403183f30562186c1468289165a17d40ed447d8022328a214c94f122e261420d85d88843245c4a789850b8e249220dc985122e496400682bb1249))) (q (ReplayFast.packedGroup 6 0xc7e1088359114909967b183ad1e9103f6068933281cb1b5c15f82f880c70884059808c80c3130425e8c2a80bf198c12a825b0336070a02ece3b1e3e09947924039a276420c847403782c60392019c031089e105402940138c6e1d22008c17d1d65003e00783f301fa017c02e8033006e0184031948f0c360abc19182550022233c1e788bd117e233418a829b0c123f02008c3f3001e523c01b80fd00ba01841578ca7002225bc7c888fa8023003c030806307e6186c07e805d055e523c653801100be0c8c77a8410802300cc01b8f931c4608c47e3400f80be017403180130dae0dbc0ca800f00721c6c18f857f01fa36cc26b88dd0bba2312007c05f00ba004c0ca80fd06de36cc1b58011001e235c4618899052a057c254403980260dac008800f02be017402f81951de2054c0a688a2806b1c8400ac66306e1004e1ae83f301fa004c030806303ae13b401c806100be0c8c23e801508361dd401a441b924205b448885c7129500d603183f300c2185c01a841b201100d607e88e51246517447d4015806a1c7438f847d01fa017403082af00c60fcc30b80130072004416281d700be0c8c1ae8033002a00dc8f9860109a60dc404c82590d86190c32484d509be1d1ca0e887d0b2212c433987752012106c4b7929f12f1106e20d85e0806b1d7423e80fd00ba0184157803900be0d741f98033006e018c2bf80350cc6096439086430d5e0e7c3a4447d81fa018401c805f0646018c38d8715063e15fc23e877513d223744a688ef2be2252a01ac06100be0c8c01a403980c2017c191835d07e603f4009806306da00e438d87150c360c7c2bf81d7065a00d63ba803513d20f4c4a5403980be01740ca80fd06da36cc030832307e600cc01b803900c613c430b877520123c947888e0b1e7a08b42eb83ce89e3018407e801303ae0d741f9806309db19f4379861b0bed00d601a80390a3203f43ba89e911ba251c47787a1118912a601a803323650d76254835d1172017c02e819509da03f447388d11b660a541b28f2709df1c6c79844a986ba13bc25488fe89df0d7445c8363058e017c02e819509da01844c28323062a0552276c35d00be0174030898509da23fc1918315032a3d22276c35d1d4e234407e805f00ba00cc01b8db3032a3352243cfdd21be46ea20dc6090bfe25d2204c64f0bae53b21aec41b09da1b7c277888b20de0e14243840906ba12a4a4788cd06aa4592204c48709da03f402e8061055e106c01b9109119a21c420488f8890f13b407e805d00c20abc1f9841b006e420424384f12212232c438840911ed121e20d84ed21020e1436f84ef111641bc1f995f111ee12a4a478487119513be2c4841a89db106c2769125122913b61f9896f01fa017403082af083600dc44387a309da248c88488cf0cae102447d44ed82da106c445906f11062ed41c2886311f612a4a4788cf090f0d54aa0435d8dbe106c49088f9090e0d7445744c98dae41ea243c2b710c111f6030805f064600d401c892311d611f448d441b8836121c07e88e30cd612a445e84ed06d61322276c0fd083612a445e88e30cd6121c36b8035006e41ec264c8d517f6235a254c0fd00ba01841b782af2a79121e36b80fd006a00dc1aa907b11aa235c11b88e4883703f447180fd11a603f402e8061055e03f446f841b0cd6017c02e8033006e01840318487117a198c884888f04b2235c1069456890f03f41f988e10d9e57a4472441b81fa1b7c47243cf87e6232a14cc381053a14844d841dd8cd61a320d4c66b220d02b601e80ac81fb077414c8033006e03f40d483cf129a24bc467821521920264243895f06aa0dbc26288b31246136447d893f02a20dec15b85ab0a510f3e07e81a908360f3c1f984a9090e232c26481a91199132618a86cb05321b7c8de9486895307741f980fd0352106c1e784a9062a018402f8323006a018c48f891b1242186c44c860902023a5a254c299046e13bc48243cf87e60a64019803711ee22fc47682150cca096424388f905260f3c475441b83520a64a47836b06de228446143cf86f6491a0d4c41b079e018402f84a9058e0c8c0d4803709920c541b08f94899300dc18a8876879f12a40d481dd006a00dc4a68361079e22cc0808b04895317240ee82990952253447d86cd291e0dac1aa89230422257c26c89150dd6421a254c4a9291e13b2254c4a9099213b614c86c70dbe23a43b48381290e23e2264c6c705321b7c1b5890106260e04a4389208953089c0ee8299046e36fc482829924b208dc159837b09da244220dc3f303ba251c4b7841b11ee523c1b584c888370fcc4b781dd128e017c03082c7062a0c8c1f9822700ba00d4019803700c222ac0808dff1d0608b41588e8a879f253401a803708363a1207ec67707e6017c030832101fa25bc48784c90626102447b8487119622ac01a8033012204046ff40fd853200cc01b86a3122a0f3c467821502da03f4331825906de19ac1aa8293095223ea1e7c6a30cee0f3c113805d006600e4030816d05620a743e88e1e8d4719dc1e7806100be0c8414c805d0e061a8c11382b1062600cc01b80391f2e38941168fb88e071b3441a89108d47171ca9d8921090e233233bc3f303ba0a64a4a894d128e241436382371236102447783110702521c4a5441b820222ca208c8f70c1223e2169c66b1f31) (q (ReplayFast.packedGroup 6 0x325c3454abb918643f2557c215154b173432f864a86bb1afc1ae49878dae261a550c68125952a060748cdc863b1c3c26084390d1e21448888cc7063923be02188ee944707fc12282b093d3066c0df49bf8d6a1b0428b49ad8c8a18fc258408981060224146499b86f245ac0a99586930b1b5c92e431184760c440b64967803e259a4c1c1a103b525f631c872092f301b4088863292eb058c739497192da3c3a4b7c0cf00e125b64b693c913f525b60a68153149516d64a985b51a2616a4692496b888219fc2584967803a0b12404c59902a620249644965808e07f4038419d833a07124b1c1691cf916d62d785b492c3383c7a581691ce5257e5a684bd165d257626084bb144d256e52d8a0f097a28824acc2310bae146a4abc06125b63162030c061184212fc60c49559556053c4c649538b4616742cc8d0c92a3136c294494f93920244545494d804a009c162457780d615da4a5c27f2042192a28dc51b15c9251e15d836b245d17be36b82bb06d641da28dcadd133617bc28d8af492870af40e0493f82963be249ed0cb1da524ee3a88bd48bdf2b9456e8af30bde24ec54045ef8bde2abc550837f073a201c579831b0626063c79d48378b1a15d22f7c83715e62b742cc815310662b2c49e8ad709be17bc5788aef0daa173c6e58401158610ec25f90fe927b136c8f69238906f2b741bc88370e820c940a9815b126f063c772490591b6061a41bc8370b2224dc37a8cff15862b9456e8905150244645578aa1127a20a44a1893f1595250e83f91f3157524f621d911128b6266a49bcad715ba2b944828a8115420dfc49b814b02a6206c557490595e62b7449d8ae4906f2b940398af08c5f18bc3de432f856e0d5c197451b8b2e24f444487570b8a12e42e1855f110644444a1818f029e44d448285871596135421a84390daa2aec330858d26ea11e428d8f5d1dd603a441b494387022a8249ec597127917be5798af115ca17bc3eb894306b6266a4a1d1ab154117be30186e10cd2210441285ef09060fb456584df2bbe157c3848313154124fe2e38af2927b4b5c550493b8706166449e84d9159624fc55d84391276250c2c3493f84c247cc2c682ab15e20a6c7e587411fa924f62cc893d157624fc2c28943829e266a49fc383104644ec8378827273a370c565937506aa56b4578493d8b32396449dd13b104e17142608af092731b0c28b83cd000924de08d84db0b3a49ea499d1530dae01ac10082eb05e924bea44888e925b03a40ac492b8d923192494c439124f130449049258d8e1f9441285db0e0a069418682f29067370c4194923abb247ba490c599029e247e3ad8586923b3a741688f9e923705a470549198ca2130434947678b924a7c3778766899f10e4267491780da49c248ac20304120bda489c65109823732488c65921e918ce319851a921f08547f6490d840a080412a4909818e4c6a483c3811a8d1cb636f85970e59189631486251cb524162d7858492071aac2cb91f88e6b1aac2cb8aa48da307fc179462d8dd61aac41085970e1a13642c186290c5a1cd436888828d57165c4449163193e05b2198c6ab06611d1e31b8746920306943ba48ff86b6187e30f8eea8217042c17a48fb812256a216ac70f05a923e622183ca91ef044401181be8c4318842c146fb86ee1bea3cec72f0f3a1eaa2efc5df1e3523c618d8bbe86d3197c10c83692a1a06f46a194f480f71ce4ac4400f801e01ea477c00f19e11eb600787ac9077003c41d48ed801e34fa04ec00f013923ae007946c91d3003ca1748e7801e50ca0aec00f02b92396007933091c7003c92148e1801e490246fc00f2619237600792b691af003c97848d5801e4762469c00f2215234600791dc919f003c8ef48cd801e475a1e4c00f0791232e007917e918b003c89148c3801e443a156c00f05592306007910290ab003c85a4029801e00a2038c00f00e10e5e33c8854872346341cb8391179922fe35e8fbb000922f61478d5c83b31a1433e81d89173215c39148b39c9205f476344cf8702133a0e7c141039d22be360897c90ab1ba442a486b8dca3a42378c6f110d522ae3439184914b16a494240958d8e0252451c0d12829032e20680ca80c7112403148a189ca309244cc6d724d9225636b925085e71b5c17942f98dae0be217ac6d705e9223e36b930a90ef0dd4a5548758dc2324a438c641193521ae26d8ba890c318f485743e38cbe0f8a41ac6ef22e904d636b8134902b370c80247f98d8e2f5a3e8c6cb2bd11eae32993928f431b2c96a47758d8e4d6a3b4d59f1e61025636f948680671b1ca4940098c8a51aa001c6d726d9000622780030eda0254000800900651d767b18f8d03063922381c36d27791b3e00783e109c60ab4887809b08f51a8e33090b88cef1bdcad8467396c246fc4df465780ae01540218045031a47048e146179c2e3dd42278f668327015c02a81928c03040c5dd4251848209442f0c4ab0946192a2eec251048209e217bc6d705ed04e609c8121024a153c07941ab828206ac0e744f1805603043a944ed857626b226bc06900ce1862254c5a323a6458a244c415083a40ba23ec02d005637f220dc64f0dc6159474344118dc6159463743f38cda20e43fc84bd09110d7e41287bf0dca0c441af83070bf632f21e7c4c1109a164c89d88271d250d76007917f2299) (ReplayFast.packedGroup 6 0x24e73b85091ee901d603a802b0ec207bc3b682970125175e7048f2b1d6642fc5fd8f2c883b26f42078f6e818f12e4063841c89e306740e284198ba61b0a150ce6d0d1239fa0d8cf250d123d1a084cf2d21a23af473b8f791e2e0b44084877905420a743c981b1266907be27887732639010685f80ad1d7900fe020803f1d95012e02581ed1e8e07bc788404b897242fc20c804b0bae2af220cc4b9217e26f45eb8129083202b40008eba957b381c78a80c70001175e06384c70986386c70885d7192907b60f681f51e311fae50881ff157a4f723c8c7eb1c0d0b3e3c882cf05a23c4a459c8b31ec5306631e821d042a4ad20f4ce6d1e3a3cd40f4841c8d27031c70e45638d2604be2b18142825304bc0948eb497f704ac00047119c92387403a871092df010c4b74bd79cee42fc7378e651bfa39fc73a812b17ad006e28f8633003601c25f0d0b128720e7a5ebc1f500012efe0ff820505e1030e70480c71e59030606080c7018637ea060ce130182390257bc2ad0a3e03e457b4bbb9de239240b88ec6883b3cb479a8eb3083a02b25d9cebd02fe3dda0cdc6d705ee1b0c156819903360a2a2b1c6030ac51a4e44b8609174d1a4671c8eb302fe3cca30ec6930c3a1a425d4c37d06ee2f325a7c29d053629f2388ce1d1d021c4476344218842134a5a6c29b1509245636b8915214e1862597c04d05ee2d343088b2f1df92d363408b2a96873d5c1d78f48836f1ae45dc81b705592cbe02c83dd11cd2cae35d842d2b62239c1e083dd1c9d23ae33e943711d52c9611091e50515257e592895f1655104e091873b01e508b60648f7883d709ec1cf40079c36031478c8ec51c3607ac11680070159100e20980ac878f3c2c20183c70a3d2cb627e89868833380c7088419015906c630581b09647035c2694b058a9a049a550c51f0782239a4dece7f015a3b12029c03100a526ee2cc8cc2882b10548c949a78c72191423b42479c2a059c77441f38dae0b8c36141e7848e549a0f2c1e7134e07cc0f28fa6934f079c7d081e91f81079e0f381f503e23e8a481c13b107524062338916913f33242d78ce08f6f13643db43118622275244ec2c3115d226e26c8902912f05b426084bf18e5219e37b8558903319fc1a588df0d7656c2404d2dd13860d644c447cb82ca059c6fe47c5a35239c23cec14d0f1b053c61f477b8ade05dc0b98e2e8eeb09fc92447678ece1dbe3c6877a8ecf38cc755817f1dd91c463b780928d9b0bdc1b844bb857a0afc366866308d627ac4588a5b0e2228dc2c68a51142a12ec51388c51a6626ec0b682bf11620af4462813115de1afc15986e5001a0c4c341864b043600a43b385990b8a12e43ba923914891dd634185b723b51d9e41588290f7e4444183884d0392072c522911d14d112ee366846b0e2228dc2c68131142a296c25d8a510b2a1714414911125751ab62ca856510321ab2388c13113d6171c0b646cd826227ac4cf86a502d908be098822f0d9a27ac11b816c8d9b0cac11781a502621b34098822f046e0cac0d2877513411b36335898b04220d643ce432b97c208be0d2822f112e27ac19581bd13ce27b44f286c70c12193c2ed87e510a62db4a7689dd134e23a4699432b845e27ac0d2813115de0acc4c5821106b23ff216dc71104260caa117c1a502620b6c539816d0eea26840de8131034a05b43ba89a108d622d438882bd057e1aec1598a650c9e08bc50b88c30b1a28e452984d90d9a1d9c535867d154206e2117c131034a05b43ba89a1101208bc57782b30f8a1f2c4338a52865719bc88995ee845f198c1178143116a1afc0988aef057a0afc15d8213065626f434292cb1186231450b84cb12ba28a45298b111dfe16543a08f06901304c40d2816d045e1dd44d08143116a0b7c57782bd057e202410989bd0d0a4b2c46188c5142e132c4ae8a2914a6402c2ca8741202920260b68131034a1dd44d0846b02860acc8b787cb0f8a285c2c68a391012294a3e2c83902da193c2e48663028622d415e82bf0d7e1304af789bd042a1a14529864b05aa23143368a288eeb08441ac91a30f8a1eaa117c2df057a1ad475391fb2116268465790c70382285c532832d00de019c0ff8a6b014e4a7c0b684d3028613047149017045e3f4216dc6e50d761afc36082db034a04c415d818f02b6226c0de83131dc2054c52887751499226e0c78313243e3b840a989968feb003453943e389b2165c31288f482630aec50082bb13f6276c501889b06262c144f883e313f210e41e789f7113e00cc4fe87f5131a0a74098885b913a216a098c29d0ca21a6c48c9505026227ca3fac4c10ca20dbc79192650bf60f341ee845111ce1fd410d885926ba0a4c48c489f8872130432883130dca21cc44f87f310722634ad484512bde0dbc331808f079a26a4932821513fa240412e43e393e21304328831313ea343c8f88873113e27f441c898d2bde0dbc1f182151351227e14e889e960b0aec4ed8a03062627ec57786c10d6a1984582846b0e5226341aa829d07661f5c4128d0f006627d49b189fc960b27ec2c689f51aee27e214cc31305312bde1ec802895eb0dd44f64af38c22109c86d94ca95e30e3c1c589a695df0de415d837f13b52b9626d92210d592b760a9913b210649e48314ad78c06480a448c8910bd92b2e14e8a789587194441c87f308a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6410d821700d6015c30d8029274e0cb4882887d1809024e83988bd0bc601d4825846b01261abc35c873b0de6181c31981df06364414875916d29761dea049c8bd17f6178c03a904b0d06353c36a88c90826024c21993e100d6186c20c8cc717f6198c1478c931a660a4643e84b28127178c03a8d4f0daa2324331846b117a412c0498291196e09c413a8dd308390a463418291192609645d58b390436085c6ac429185f6374c5308d128127178c03a8d4f17f61b5420988c908d6197c45e904b09d63f7c87981bb0a160a4404985dd0ecd024e061904913060794530809296731a0c59c90ea94c33cc453086891ee9178e03a86830bc635a435886390c8a00146d488bf079a47dc9894d69851e1a0c6b2c6d50cc61ca46d18243216e02826a6cec11eba05cc77545e380ea1ce43a0904b0daa267404c846b02b6073465e85e308821c2424d82a08cbf051ca02857c8bc701d436a8739013207344ce815b0cc61ca43a0904b0d06178c21981df194a183c20c8d4d01321b540e6899d02b6197c2fc84a70541106636a86630e520264341804d196a112420c45e380ea1b5439c8099039a26740ad86630e521d0482585e31a9b08f42f082a08bc722f403a86d50e7202640e686630e52267414787412096178c6a68c9304b234cc10d821710c2356602483df055a147a6a6c15b1a99178e03a904b0daa1ce404c81cd0cc61ca44ce815b0e82178c6a6c251054126b66d489ac9a971104a484d47999615ba6a2cf3f1eb20ea47a644d188ea112c6a2808709a135166658f310d1229826a1c1f91305350631c864704b9331670981671dcd038e0718e88992b132c6fa8de11a462e9a588d32f067a2c4203ac07520e52e9e5d38cc5174e12f464a4d3f8c72191c12d4051828203b402881aa9a73332c8214d199996243c7bc4d13921e3e1a686d281054133c679386891e9933ae31d928895f718dc57d4cd59cf6546c70b4c9d8c12180c64e4cd384e60a8203ac5b900e9332e4ad895d097e281a530ce7f1c36058c777470b8ac61c2c487ca6127b11c2e3858e768cbf197c4878258997710ac55e4cb5848249a2659c50b08e91c2e77381631c2501d62358cb500ea05049d890b3262a32ca03accb504860a3c3318099133a1b5403a873f1b46192c98a80a108be147c385841319670a3c66544138276104a03ac28f238e056c03a8cb2996b11ac04c86d519761cec65a8cbd8282484265accbb0e7e32d414791c70daa32f466992cb22b61d9a669ccbb133a0e7a667c28f0176332e8e38766998f32dc661c2750ecd32ee65a828f238e11ac65d814102224ec400e80b7054132ee65a828f238e1b5465d8cbd198609045ee80bb0541330e3318259042a49241504cbd827615f49d78632997732d414791c7250232dc34292cb22b60a8265bd217035a15f2464c6630132267436a88c897bb0a7c3428bdc996b26740ad4be3861e2f8a03ac28f027615f403a842b0c0e1d3c32093f5024532ce98a82a0995f0854924470b80fa36f2384c66508f11a5638486950e151dee3bd93a0994f3ccc1d68f5e98df193c63746818b9e019c0fe80b701761a045924c6f8d8e4cdc6374b4d853a2d32652c5d72a711e3e36c878e993723142584c97803e02149e84a75853a0a6c53a43059d9a3f6c1828fa4992718ecad7495f8536257a55ec4fd157a0f92639c8970285319601482ad07953186afa868e859f04ec9f0857d00de10aca2293dd0db2070a166c2cf1cd639bc1668e7098b30e0c7944bd78dfa24d46ca4b738ef63dd23b8c1ff296a0aaa302c43322c100c68af802d88661d82015c02d006200ac70044198db2532c0da851f17720ab2207d3dd0ee21062172c0c301250a461e68005144609140ff80cf1b4206fc15591d5043a1a14285873b052107b667a82e5016d012e302840f206a1034818404189d6512c0258bd71e7e07b4020412b917a16dc2654129825239940958e6e926b2ae425f8b728baf10cc30d943b00d6182a168c61318b10426067896f054a02d405d8021010e032620390ea818f173c49a40c584ea0e7a061c0c3019203147094007818e001c34481091e7d001e78c8f471e6a39fc1688006845b3ca479981811d65000627590bf045a175c3448f651c263af40628000982317f43048c1098b30a3c8b3857c98570d1c36145d7a1a2030c2eb8f24984b05d475e422da17e3cd47b48e1b1d8a08b40004c23885e108220ec2a3084a10720b0cdd51f8a146a004c1610012308604184b2950b3d843448f58818f43440f78f2d018e382253bc8a7169e0a6c14e8a7714f60f3c542460da7f2050a305c42523cd12262e686d92896434c9f0440f881e1222302c60b0c1a18146a24bfb8d6222fa5d9c301060a3c7a3afc6b50ebd13465d98e4080eb10bc06b807509a12af62e891a4864f18442b180611eaa3bbc1938f60937b05cc77147939d661a24762477b9e621a247c347738d12557c0d847618c32184410195f28adf3cb479f83af1e99107634184b30546111c203403f807a00fa201c29f0d0a488a150c56f0ef638cc0be8eaa83df0a8473b41e985fe3ac2049c09303d102b639d83390d85024e0498f6d1d7a39dc2018f7881271a2420e4075a61e15f2000d0d109d602b4000812b1cde14247a1400189d602b401e80010126357426580d108fe01d471685091c89) (ReplayFast.packedGroup 6 0x1345fd928100ea0b4414787390e821a0c0cd85d703be196c1468047094e178413e85f8851b063c16742878882450a0cdc07505a21222023cbfb0daa0a3414393b721de1924110821d008e416c1b8943f055a2a840cd44898e82063c3bd44038b1a22f21e4cf271c1205a473643c79ac21a0c25991c508920292148c4410cc211e20dbc51f036e17a2051c07d014506c627a8689117e06c41d48f28811b1114046404d809a15d20f7c6052835075615d8ae6809b16e40268075051e508c6b0828f238e1f2a026d319009a163402684b5045a075439d80750d761ae40f786d70c6624543798737031e0a44a618b7285230bdc84c87710ef508b62868bc883ab01342dc81ef00ea2fec36b828f269621c4680874f08ea12d440c842b07b20af415d82d1045a076c1cf8661239e2c94473404d83aa2cc4026427b92ca0a0406f41d583aa013427f81ef0dae177417793a50a12143403a828f2696077c16885e706d6056c6678685192a106439d84d10805075602684ff03de1b5c2ee82ef05c20504284850d0e72077c2448c95083101360ea870b0cfa1bcc73185cf117a063c0f786d700ea013427d857d05a222540a382911305013633e86f31cc61b5c1e390490bf20134977885483ab1c6c38586f30cfa398c0f786d7078e17e4824818f0b720a7c9408bb90e320dac2e7839f03aa0a0413d864b14460f243b34a238b9e1b5c28f86c3165650dc3b3470ba6964bcc3858bd7269607bc36b807500621faa385c71b17ae4d2c0f7875f0e164bcc17a470ba6964bcc5eb81ef0ebe077c14788bd031e0bdc51186d700620dac0ad870a97af01d416881df117a063c2828b72979347dc23a40518a1a1734028944a96630504147934b10764f8482481ef0a12143445e86d700ea412c168803125e615bc2b18f8684130824979404d85e20bd4026875e8e171c2c5308d38965b4bcc3f54a778dae00c459690f283df07bc9d881410222007414780b7031e42cc2dc876689fb056c0af44d1992e02da116cf0b07c2395a0f7c22d00ea412c36a858d26ea198414782d10cbe2fec1b881ef1a0213f42158f0b07c202b4a1d877a845b197c116873b0e7e412c268934b117a01d416889831a8e1b5466a8a7709f652241a381bf17ae1b0a53bc6d519aa0a442e680c6845b4d2c18c904b09a222f403a82d11306359c2dc84d120964d2c03a82d1051e22f44c1884b080629dc11644d18e362fec14791c70b724d2c45e807505a2197c1b886d50e324a04598873f0e760cec19c833d015a192c28584e10896134400f94b325b12cc603a82d1051e471c45e829f03be1dea4c1c15f1a8d250e31c864508e50eb61d68f26919318e4322847a8fd71fac17a48bf99e23d5240cc8bf19651fae4a182f08f974a043b347c582760a823cec1651dd51dce47382f48aef3b147c581751ddd13d69d087731e69104e21985770c310cae43e8766864f06b490b857a80eb01d42ba41d9833207620f7cc2308e9038e12591b080eb01d4071828f03de163499241ef80ea163404c80e300ea0a3c050808104364bb438b864b238e1cfc68640e380ea13ec28380e30b9e1bcc33e90a7064e0a7c0f7834705231c5c43741ef80ea16340f780750a12038c7318b3102be0c9c14f857d0276051c14788bd0e2e0a446619216852319f42e78ceb0ade4b2c1488cca864f07bc03a80e31cc615f40a38b310cfa1bcc2e785070e820c9c195858d117a104c997871710de3ebc9ab881919963512209c741064e038c731857d02762cc433e86f3242e4b2c8608cd30bf10cae03a858d00ea07bc28480e31cc62cc40af86f30a0e173c9978741064e15f40a3867d117a1c5c4378faf21ae4d5c40c832b1e9a103e73b81691c250cae6398935062a0d8c79c43278e8207bc03a80e31cc615f409d8b31051e19f437985cf0a0e33ac38b92cb217621bc167c87d0541057e3e287cb09ea39a2071c32700ea07bc2838509051e4d2c8e380990e2e057c979889905ea1aec0718cb70d0a1d3c437928125f21d9a071c15f03de01d4284934b01324bcc17882f506561aec44c82c70b1a22f438b828f238e0c9c0ef85050a0e13ac57d874f10de104c071415f80ea07bc38b828f238e4d2c193850503be3f7c27d85070a12197c02f8cb7042a44fc12e87eb27ba0b3c39d801f0046057ca89840f12c2243c7b0440f86fe0de41d487c513b50c9e0ef80750b1a01d42828fdf081e26e439e87390e8207bc27d85070a120efc3ce950b196e026438b821525960fa4361886f04ba23a419587c50f960c9c773479d80ea1cf439c850509f6141c3f59547259632da207c73d0e721d040f780750a0a13ec28385091a7e33ac12a86c30c0a3f7c7b9828f238e1c5c2c690bb10de04ac9a5840f045e1f14a7487cb27421a2477741ef8e3601d2071c129018600ac86881ef217e478401e80e28bc723a465e4419883206aa2eec5cf0de6429c20cc2e11979024e882860680eb01d434185e3012610640a091f70afa10945d582a308824bb220cc0750d060a3c0498bfb1ac9024e03a86830bc6024c0a0857d175619143248e630a1a4f847ef850f209611ac8598cbd0e76451c7c3890f025f3e1c09784191ebe3b942ce879c88330dfc1bc8c1117910bee7a88e1702ce3baa049c5e300ea1a0c5fd828f0126110433284c5175611ec325857d07c2)) (q (ReplayFast.packedGroup 6 0xa3c91b84f5085e071c8cf86830d6e2a0c60288790141071e000805b01824c540e344f589ea13369a080c08127024c2ba41c79cbe3b6c0bf904c81834a04060904b0002016c65b9117205a056c13a8bba818303040e3904b0002016c91b8489051e47a46808467077e367c95286830a510efe7638f8d02fe3922060d28100b6000428780c102134a9491b83bf021110768e087668213107413a82ab035a485c0844327885e1332060c00100b6143c060822d83ca40b48ca40c180b6412c060815b0ecd030645e904b0182000402d91170ece1d7419e822d064e08e2294c94b10f9143e45e850e89eb000402d923709e9143e000805b246e412c27a450d8e961d3435d8fb285a31364294422daa2254720a0c141045a15eca2482d08633081418c450b93d2192a27fc8e705f1016e02d800123e615d2168c42b08e9016e02d82d102b513ee7c785631ef50c9e000829b1e6e0aac193822709d61c42268c74318550b462ba81c70a0e13ec02d800105a21d0c19e84d085a3000445e8575038e141c97382d1209645ec27ac1df23d113c6160802889a3056c1a38ca8891310cc20986190406506a1f3c4750cc2439c23c844307cd0cae4878f8e80b7016c2ba42e5833e075a061c6650486192a02dc05b085e16e424d904b0afa04ec244405ba6960b94000832b00b62a0c0c882750185016e9a5828f00b616e422086830962240c825848980022eea195d04b26960a3c02d85b90882000419582b123d2175c1f095c08807499c6bc432b8cca1c24282847685cb0004940904b01110a4610b8258851b4b741b28a8885071d14325405b8aea071c283904b117a016c000908b1a92175c16891e883cb09d48ca419b96863cda02dc05b0ae904ae284819a81133bc476381731ec5016e09581e5028215f489b860b00b64e9428788bd000232dc34285b9050602243a182a083d7143c20c412b800222f40f2814127c215d4284812a83cb00040f585b903ca0a0e341934b051e0b44a05824b16061adc0db41eb838e15d428284fb26960a3c45e800101861c7c94085b90d06079402185e119ea129c43e8085043a0f2c13f802916061aec07c41e580024a048258bba838f412c0cd41b7894621720cdc0011f1104be65a91d4825741147eb8689209d02ee12494ae816f1a149654075817601d405b40c38b9e17349f6852480eb1a141418b2480a309fc1cf404d9d7a39040b88ee680630b7c8ea400784fa21f2000c575000e47dc0038001009a13fc28781410d0603a4859815b238251e488681590576231404190a721aa12c2000c04d00a21a0c00381410afa2eac322850f0a1218ec82d84190e760a3c9a5883b05464bf49f080311cc614348af807505a20f1c23a818f274a04bc0004051800e05049f08509031e143c03a87410e72014416880c320b618e40d58cbd05ba066a061c0c7083102264d684b10bc606aa023c8951979001e2ba80070806011a003c00702b615d40238007009a1a0c5fd88bd08824dd4330890a808f15d40038047009a01d436a815b221a51e4147934b05a24bcc04485050e361c5c89f889923ea075ca5982a3083a4b6421286f32839022614786d501121bcc39d841d03be04aa044c68317f64cbca3c91c1008305644628c20806345243418089016a1cec010801f010e075c5d5941d0959001e2ba8047009a1a0c03a86d5051e4d2c003842f117a15f422093750cc2163402b813b17f6192c91f847b07c20f6496c803106e2010460290d5053e07ac196404197f621f4042821d11ce2bda018c33f044a088c57b400780ea4d2c14786d5031e011c02683c700624a04003843303be4f8495c861b028e196c02084fb0a0a1c6c85385e902be0a32020c65b078e1b5434193bd00820dc41cf8063165e06da020c65b0d064524195400780621cec03a804d008e0f1c168934b0daa063c275804109f6141438d915f02be2cb432f84f1000d010603a804d008e0f1c14880c30062011c0c78041065a0e7c140876680832fec0188075009a011c1e382d126960a3c0c784eb083a010413f828125e629840f293bd0fd6071a0f2c1e517f613ac38c827905c9030e03a804d008e0f1c168934b031e13ac97980c30a0a1c6c8af815f1132071e0e38006818701d40268047078e0a445fd934b009a011c8a4818f051e010419681d7003e02d43b340418d06107443e80b50c7600845d590d5167100c603a804d008e0f1c168818f01864d2c14786d50d060a7c3a7841d03be4a0497986bb0256141438d858d0062057c17a81c7008104ae341874f0d6e1ae414f86d50c0e18cc88284ad023a18ec324916d10fa2f7487940898e9e1adc8a491470c7a21f2023c575008e1ce4026807502b60224248828f0256508c9ba86610b1a11ec1a08bfb0a150226023804d02b61ce43a0868300ea1b5416880890e361c5c244815901ea4cbc323834a8913020c4d6943681134d2c36a91c128f244343418bfb265e056465188c5011250dc25881d70cb610942eb941c836306c4167cf591d7a05cc77341b18f2606c43448a8502e63bba0d8cf2902e63b7a023c575008e10bc026849b031e1d043e2857c808f063c03a828f26961b5402384fb0a0a1c6c38b858d014e057c0d885d703be17a4853828d845e47520d8c07505a2063c9a5874122be2cb432f819b83623512023d34b25e6) (q (ReplayFast.packedGroup 6 0x11f47bd8f371d023d2470e8ef11d8e24240f8803d0eda10543bb8f6b006e177a042c3e726a602142b984df001e141c1c883e702c23574068825f043a07ba12fd24d0a76150c1df421d8a8615420b0c00f0b1a021600783e7085e3fdc2bf813b028e015c0358d110722097c240808502c249ac459416187ce10bc007934f04be12041c88ff71a2215fc0358057028e04ec0428cff0e3a1d9c15085330a7618cc1d14085885e134c23184670882058404282a723ea1aec24984c5116e30643664085893a118c3a684670882124c43e8085098a22dc10e88d500520dc415f80f887cf0e440c791e887231c6c00743278a0a1172153c4670af21274041849311460d0c2ae86b310dd07be08e81611775065e2fa890e82c3126c2bc410581de337207ed1f307ce11d2007c18f001e3e22057d2d9015e1842063c61125b24d24057c1fd2239003e0c781970d6e18fc3a8809903de2fec007874f0a7a02bc3039064815f2fec00283cd0b9e173430886470d7e0d4c1b8810d05de0a840828160801f065c0f78bfb0ae202643a8818f0b9a1d04935800f018e023635b86bd0e8226045fd85730ae2023408688c101fa357459180af119903f600283cd11920414201933f1809023635b8371276204441ce8d5f0806007407e400f8d6e1af42e785cd0c8e1744202855d001e031c2bc81d1011a132a0f7c1970ea2173c2e6861103de4c3c15341ef832e1d440c7874124d607ba153cd111a5907be31f864503de2eac2bf813b025507be2e785cd0c2234445b941bb998208d465541b18dea36ea0cbc7510dea06c426f81970e2a49320cbc751032e06c40f786f503d615cc0c781bb16e6125c6528a830db21dea0f7c6f503d615cc0c785630e2a125c2a88191238506c60cb87510dea063c0dd8ff7039e06c498781ef28f2056c4258b730866504c035813b0c32546433e8539095107be5b9849728262a0c3e241b1839e3fdc39f87150e322c445b9849703de556a0cbc7510dea063c0dd819709be07ac0d882a7261e32941c88ccb08e24e82153c1b10ea21bd40cb81eb0ae6137c0c787410e7e158c38a80ad0aa21c646af82a70ece12845f042a78a3e0f0457987670eea1a0432592d9010e0e442254241891e28842d68a4a83631d440dd818f032e09042b984df0dea1c549268551036109062b986f50e82158c38a85512a4a15dc15383270d1230920cbc7510dea065c219941300d61864120930f053e14cc0f644a9a1de48220f6c18f0e2a493438c81ec84831d440cb8433282601ac30c867d02761bd40c787410e2a1c64588812a832f065c7fb87510dea063c0dd87150e320904987848f064e14cc92681ec891f16642d08a1e83db3fdc8a7873d03da0a82120c719032e1d0439f83270b3216845298a1f145e08d422080c32a6508b61168a5f0b5e292a116c5990b4629520f7cda329f2030c852845f0bd106ee0dd822d03de137c3a887150dea106412085b70802372a0f7c42f09ae07bc2694241a692132c1c892d8837708b42b984df031e1d4438a86f508322a64926871909521d9498785b70d0602b42a883671abe15dc247890f0c9643cc53b81bb048247523b2c7510dea15cc2bc87650ef7154415047658dea1d042a88766845b3444217857f02763fdc0c787510e2a1bd498785b70d061c6458885290ecd06ae11681aa8953147c9e9849688570e1c254422d8d6a10aa069c6d50459024e069809283b307dc0ec474d888e22823a3c66f2a911c461a388d28e171b4c5f641b9837a06e2347c47f2521197e363876480233ca40088e388c67233c19c82a08c170a8c29a84b3009223a2257c4af0b4626ea105c3830415030e6d180c28c0f0dac0ad460586f2284a2f3cf710fd23daa2f1c36f1ac11776358897c8baf26844c68237131506ee0dd8a7706e116ae1328f368af303446804535854615e429a457b8dea1d422bcc6450c7e12ca2b1c7510dea1cfc38a8719162114b63328c9308f5143e287852d1456165c50f452d8b2a167c52a450f94be28842d58a4a833f15e40cf941c89f73a847518ea91cce14b406540c381864272215c6bf08310f9e873842b07ce57da27ac8310bb50e4636c909287130e4427a8c690712305a27ac39116a913367a283af1ea512266538f4488e31b540a3865b173a0c82051cc9d0145064698a819125da3584232c4411a65104e87c910103b90c9e7c58f330d123dda153cedf1dde1a2477341bb83761e3a152c29b053a29ea038c2a7054a01c217ece7b0f3a3d42116d37506122ac20f3c2f1045e0bd20e3d0ad0d1d0006000857482573bac76081751f0904767788ec702ea3e32060c0d123e90006825812b0001028e17e8ca081274fcc3cc405b8e4a1c9c357874680034a04060800100b6047404980a308e211840f18cb6821310cc8d640938182047406a800100b648dc05181c70126467a051c0c1023a1334000805b02120354000805b246e08b4193857503be028c3b341e3a05a09b498b40a380fa028c0f3878f09f5047626680c103c6143c000805b246e047498a94470322467c952827f0d6e1f8c55891e909ea1414209411d8002016c91b8bbb23d201f424484d70141024e04984650ac5024e049811c8a1f11a445e44f588261814308850724c5078e000805b246e13d4217850f0126078a2b1c6070ae9143e000805b0182) (ReplayFast.packedGroup 6 0x5d40bd8eb887cf15942b08c7e875b3bc472481771ec5097e12f8f4b075a3ce21f2c2ad24e600a21dfc561148d0e461c88a38875f159c1c8c56514590cae06b832b28990e3e4d0856513290cae91f845a864f3bb40b98ec285ef1ae428b41cf9996073a0cbc5fb032d0b7e57895aa805f00bc52342d18dd20b1637589e0806301a483a402b806200aa148c6df135e1c12142c66b168a162a13dc3631a6909e64c989df1392520c51b4273a9022722137c7511afd09b61bc8bce84cf3df47c285bf1ee909962668f3284c7085c014425f84be0eac1d48f2484bf3cec1d78f28849706cc8a94129825229ca122cd61014a513404084b2843b0c4c48341ef989200345fb41ed97fe003462941eb98ba003460441e183d64a820e7c95d142906c61c2905f0b11065673e8e1902c63bb20aec7691e8504a651d8a050b8e27ba084ced91cba3c32083c2c503de0a42081cc9304b2086c63240fd86260c545ac40e189b213da06ec3871ebd031646284b2816716642d08cbe815b0adc0b040a3829a3bb2046d05d10d10216500815314a1013618789068097170c3ab86aa80630dec1cd8b1e8057319c1c78b52800f001c01585cf0b9a00141e680311372042401f8099041215c4025871b128602ec6ce86170145012e04c82ab1a7a1adc35f85dd223212041b894c305ed00fe3a88d9e806300ac00283cd0c72001c21780dd277e4d4c0188cff261e026438d8209084234bc0464031800e10bc9df80bf00561914063875110bd00ae00389b900563e240268007137203f436a84df0ea24c3c2b180ad018a06c2015c007137203f436a84df0ae2013438f871b0b1a142428280bb0062457c1b3802b0a7649340ca402b800e26e407e858d01761c6c042857109be1b5438f8505006201341b3850922be3dec349802b0ae613ac23f8523039e1a1c0818043019e09d4137827312de02cc13c815d00e21dc40f0804b032a05647ec80e1025200fc3b187530ef21f9c27d81070f223dac22785e682070a8c29f8102839f013400380fd0ae2137c36a871f0a0a00c41b3915f0b1a02ec38d850913720aac1b6815b032b46bc19540fd809a001c07e86f519fe1a0c98787150e3226e40ca839d04ea21bc0d840fd800e26e407e81e482071a1c29a82a30c1612cc024840100e2350c1b88339115503f6026800704120654262858e809b021400381030a6614f429d824504be03f42b886d503d6147c92689b9039e02ec24b8ccb03da1c6439e804d019e456ca1641ed9996439c1f280210eaa01320e7c66123e608743a0809f08f211143aa82a081fb097c08182450a7614f40428007039e26e407e80bb1fee08240ca824b047a0db4342864b02b633d424b8ccb009903f600381030a76091412f8533010a198410e809f01fa1d040f6425f8206091429c853b0a66021400389b90e3a1c7c38d924d0832097c2b8858d0a0a02ec018915f209246bc68c425f820614ec38e82450a66493438d8007137214f47fb8209032a1a140718cf5177509162de810384be09b400382670206099437a81eb04c61b5426f8a990ebe15c41b7836d048a1e3c55e425f84ca1bd400382ab04be56d2136c265000e042414f825f800e098c081826513721b5412f90530e41099e08182650dea07ac13186d509be2a643af8981000e15cc2b8808507b2198410e809f0e9e11e419c844511ce0dc4038839e84cb001c4dc81e504c7040c28280070ae2137c36a871f0062457c2c6871b137202147bd8c73174e18247c74031840e0424a1886f70bd21b0c12280308207001c4dc8103032a079437a90950d0a1d3c38a825e83cb1d447c44103800e08240ca836d1fee1c6c38f871d1372056c0f2875d22b6040a0f2c1e50ece150c6dd40b9888a02e212fc1e524d606c210ec6852582460a0d8c74103621d9a104c6131fee459c2bf4195a42e06b42bf412f8dea1d2a042c007085e4efc05f84410cc2021498780c70ea210bc42f4085810a037e13682770c95031e3098d33242d02be36a857e810b0aac1b683a119fe1cfc071400f82f238fa003c00f0e36001c042852526a6367a042c007278e18540ca8d9e800f063c003402d9ca6098c1338e4a800f003c38d800f000e0214057850709be141401686f7249902be003800f010a10cca09806b0c321bdc09d871d29ae49340418533077d001e007871b001e001c06385070ae6037c97680ae81bf003c2c680c7810a504c003813b03222eea057c21d177500de200896a800f0214104800f010a001c21985050a0e1d8401b800f010a001c06384330b1a15cc26f825f015e447433f8ae90c1e259406f84a3025d097e37b857308663dec08e8f37177614e44af8265050a09ec2fc40c7800e137c0428433001e031c01b825f09a6132c03384d70cfe2ba4248812f8a0a141c38f90d3025e17a212fc00f0ae6097c5dd4037800e003c28385730439001e042800f000e00dc2c742a78286002c63c40378866504c09d81472ab612042268036800f0214219941300d61864aad8ff71a22357488e867f0cba0a9c00390b8854f34440078ff71aba118c042955b0cba10cca09806b0c3219fc98f84410dee12dc299871d0bd21b0c097c2df025d08de5158a2913e608dc4ee425fa826141c19380c708ce4a5447741a3834600a20f7c987230105860a982d0807b165434b40378252)))) (q (q (ReplayFast.packedGroup 6 0x16e406385e1042a21f2063c18f054102d601187510e7a1d0438a871b0cc602640ad818f092e22046d1802b261e117c45f402b8132008c39e818f02b61c6c24b81910e721d0438a8253004b019458582a0804702640c78a9f0e3a00ac24d80232b12045c08a93d70b1e009400e80b50b7a1bd42dc40b580ca01b404c8441098a031c05a89090d0616dc37984070961008e24d8a9f0b1a008c18d818f1e921e6c7bd402380562a7c2c6871d0132063c1c486830636035c47b80231be2220446283a501d9035e04c8a9f0e3a00ac1c4831b0a22198c0c788d304a2129c2f08217047a035c1d2c7430b550e2601593b10cc602640ad818f071208542f08bba87132a7c01593c50a024ec42dd852d0a22126c3318099031e0e944698251094e178418588610c224bd41c448d3820600aa24dc02b11a6126c081d3b102b6063c5dd40d7a42203b402b810280572a7c331809902b6063c48e8249049e090c0c880d7127211b43f1830b00561d141d6402b831e16f426290b9074a18447b191e9005524e654f89390b1d035e23480d6927324740c88249153e198c04c815b031e163406b89390c8253e403292f512be3dec7a4879b0b6e04945dd495f831e252e1d185aa9273247454f80990cc6163406b818f110224e434187451ef63d8c1bc89569273063c2de8d33074a082e1058f628f371e6c639491d82b6063c8d7491b8e721cf44374909874a16aa3aac5650ea923ce8f9890889333d5c4798e8081af035c486849929f1243623484ca891b05b42468e989097212c79341498ae60522484c6d521ce2c4a45dc0652421008e00f802311760282483c007000123be30888ee91ef09244674247848e3d3a46cc8f71ead219e15688d88e13053c0a68c4e84a7094c440923b29f114b6200886684ff09fc2f0450388f2140c9a487950222484c90880230a2a070c29645038e1211d464983e121b6418428149038dbe4e2c383405fa116017a451c8a31e711e6e18a879a91f3031c0cd44a98aa212a49f448f79af63bc2464c371051a3d5a182c8c9060a3b3c1818faa91df23bc907816c91e7059477848ef97460f4c7c748d987c21b6428e48d7882a4c247c448d389961e548f9811687133d8c9078388919f1bec8f987de91830264455c0d511812036455880c919b15641ef851691930c1418082ff1d91230609b94f88d2f0bec82d8696917f137c28f47df822e045403287de88bf117c1e148bd8c662d9c2cb860c9157137c08f48a19142382a1d0d2cb21760e82451d50f1cdd215642a8f389143059c77041a3808a151c2a7854d11f2068c36147ff9e9e1ffc7a9485f9e5e16fc799440f90be103a440c24304a6192a3e2cb4d02d901262aa804911ad1e4e3c987c5171d1e663318661295903f63cc80fd17c521e60b38e1890e316fc797484b90963b7a434c8311e9902e686d80b908ee01a48c84145804e008c202806d022102e60a280b908ed217e27b87910b7e38540b48e7890bb2a54547859715191e3e0f48eb4881f103c3c74855923639ba425c1651cd920ee662878e8f9702643e548319dce059473b481989be3a34aef403b8076050a406d3b1278a155a08fc117022a4a8408f47ff8b7e3d323f5ca7515211e6e3cd8ab8851b0d6c14647e78aea3e0a3e5c2190cc62bec675864a8f8b0c4c5ad47bb96ba0c4c5cc479d973e164c5cb479b926a2dea3ccc0fd170504de06a81370fc5142e440816c84074e0c101865d0a151e4e187831517dd1e463c784b904ce1c6c7a985bf1e9d1e3e7ba871b1e991de6187831517e91a0637786750d011dde36f8315056e0dec57688d88eeb164c260879a8ee30a7432987688edb13043b4408d897e17144148827222202323b4cc610b891d961ba830f2a7d1d8e8ff92048ec3114c31489108ebb404c82047558eaa31b42608cb88eab12fc8a247538b3612fc749474d897e1ab23a5c7ff11091c161f08d2b049e352a27ac64f09e90a1626d82848df7029447980a68d9f0a5456c46cd863616aa34bd3e919a91776301831306fa1772349c3130d2518ce3198b5f06262e82349c37d07651a060e5837d056a0c3c3e04633862a2ff230bc31b1fb518563048c6e8c1f2034acc460b8f7657ba2a8ce810aa23d5a2fac35b2b0507b60f68d308bcf199436745df91ee14622eed2a70d3a531a2e8c85329d9170e15c83130df50d7e15a835e8b1719742c544e189c249ca2c5c3e10db252ca2bcc75123f50fce32883f28aef49942888b8088f31adc23c45638a7646ba2a8c1691c3914ee24b871b02bd14d61b6927e8a670db418441959f0a14240ca4525923a3f8a283cee512ea383a0b1ce6f1c16058c77044fb9f0a1c6c27bcf5312c63862266c6d51a9112a636a872288073b8c0ba8eb6864f0c9c7af418188063b940c08eaa89432da40a98b92893b395497c44938dae2f7a248c6b10d7a3a3c002448f800a0f344d3447d855a449a0f9cd3f03e6095223cc6b10d7e1af449c44678d7e34ec17c43e787ce119a238cc3b0aca30ba233cc750ace3232231c4630ace15845cc4463970a15945c7445daa022972219cf4f1eb60ea47a043239dd23d6c0b98ebe82fb05f41918ed102e23942191c17302ee38c2174c90d04aa0ba41914415882a3e0a217d2cb10f905f671a8f0102fa3ab2210c4ab28591066a6d8f5a882b3e342df8f7a8807) (q (ReplayFast.packedGroup 6 0x1b401586d7092e368c012909c8187014403d87190e3601b42dd873d0e721d0406186310541030e24b832b2b8e368c84e923b228601a402a828f006216e4239847d0f06067c258406d80a200ac36b836b0e32246c3a84051828e00ac03685e300a201d631891ae80a300ac03685e306d6040c0a3807b0dae030c33091f3235e01442db86f505d60194309807480a316e42f080510111030e015806d0bc6040c0a386d7235e3e2417382e10e3e163c2808a990d8616e43a184a3084216aa036c02b02061b5c18088650cc247cc11e846d08c207343188139229e030c37a85470a9a03cc4c38121061601b472b88ee818716e434182cb01850c06081814700f600ac18086f506420294053801d00ca04845dd4321a35e3e2417086dd0b1d0c060a3807b047a0294053801d00ca048c5dd423d828e46bc0f0c631177507360a38bba8207051c015836b03c219842de844102060b9c3188bbb0842252a081c02b03c216f48f9866110ca16ec0a3807b0dae46bc6b0930908da00dc08181390a9e07342a38987061623ba081c07b028e040a0f0c14700560dac0f081e58c620e8c04441e180560dac0a3807b235e0294053801d00ca0e8c09080888207040c8d741a3a6964bcc11e41478c0e00aa081cd61177501fe284857480f70dbc015403f828e4d2c190402b804601ec35f864700560d2c9ef807e805701ec32386bf0056008c04c807f0e36040c1a98741007d040e00283cd295a53844a1407f831e367c03d403f80f6063c01f407b8056008c541810303c201ec0c7828305620bf40f2873d0e821c5c389834d00fe0d3c1508da3058611b40d1928e850749fc3a092ae80f70784081802b05061d4403d42b18df64dd43ef407b919e01ea141c02302060ca20f0c1e10046063c1b6810300562a0c0f287150e321cf439c87411b464274032877a83cb063c081831b03ca3d220f0c7510046040c0158a83153e1c7c0f084610b7a22dc1d3828283c300ac011836d153e4c240c78f7b0e3e37c405d80a7014a01a403392f5003e00741128f490f36237c30c81e08507063c1d641038056008c0818cdd05620c0414187130e724cba141c799108a482c23082828603008c0158103056233741618799031e1d442de928308c222dc914943d28464bd40cd42b199ba03bc0c78a83067a1c6c459410380561e640c7802302061ca439386b527be1ed4a1e82b08207063c19e8d2f06da52b4a11866125ea0c047c487150e7a1ce408143018ea216aa158cf511e620eac7ae428386920a0a0f4c18f0d9900ae01582b1031e1afc011864706a24fac8da82b08343068418081e88343068475c433ba9d23c9a158c02b00460e249d8818f05620a8419d834d08ba1ad435d88ba867700ac1c493b1031e0ac419d871b1a990cee01583892762063c04482b1831e00ac9ef88d90712008c19d8a9f0e3a0ac219dc0230676063c1c493b100563e245dd871f0bc216f21c4c02b060b063c2b142b18e860ce436185012b1107960c781e484a7228479c41739d6a05cc77041e5960218ca015c023031e00ac35f86470c7e1adc6cc803f03ca0d2c3a08d9e83cb0cf438d8748822f35446c681691ab500ae08b802b0e261c5c3a887390e7a1fc2015c1e5031e008c01588450b7a154425490b30a9618ec47c402b83ca045c0c78023068e094c3a1802b031e1b5436185010aa1094e011834703ca045ca3c91c1031e16f42dd8551095203a485993e90a2618dc4808ca30a8a326a128c2ab0335079608b818f00460cf438d836d03ca16f42dc86f5223209420f2c023022e0db438d833d031e0794343825185561b320f2c1170e3e008c1a185e10e360cf448594a501de079211ed34b051e0ac42d541e5831e22ca0f0d1e902d5045e0c78023022e33549d890b30a964fa4832806d00d61a5c9de8d7f26ea267431e955d0ea21d0448b861306963e1c9ab8f751e6226fc34483df02da08ec72b944f03b60d9418241178046031c54f87390e321c5439e8103a65e529448540c7831e0792015d3e90aa1008e0c78023051a0dc46c6802306e2056c0c780c702064dd433087df05fa12643a887410e7a368c09b802b2139040e063802306e2056c0c786fb05fa23243a887170e7a571a063c18f02b6008c1b8815f27620a3406387510e8202d2063c02306e2045a05acf4b137a3ada011c099016a4ec40ad818f0046064406387510e820a8206bc1a11e75031e01180b50322040a011c15b0046063c17d80d70e2602d49d887510e821cf439c921100ca031c3318cf5085d06861818f20822f063c0ad88d8822b063c7ab40b58132008c0ad818f05fa057c33180b5022a1d0439e88ab0636063c12f41158ea202d206bc15b0046063c46c40b58046056c03dc18f093100ae97a825e804702640118715016a00acac487390ea100ae01580b500461c5438d86630132056c0c7849703221d443a0873d261e045c03d80c702723d0c214879280f7063c0ad84970322453c150402b816a008c38a80990b7601ec01540b580461c5438d86630132056c3a887410e721cf405a93b103c20c6c90880ed00ca035c26f930f15322f2c2ac8117022a32bc6d841179102368c22f41158f2a015c08a850328420f9425a92170342534208ac18f1e861e6c7ba40d78132008c3a887390e2a02d4908806527621cf43a0866302b6) (ReplayFast.packedGroup 6 0x21e04383a4801b275c00689c08c0305b44d089ed2906275a2f1c9d713820e0464f45e185362b2a2ecd10d28f253222e9c35b0fc1173e1c38a968a4314849dc45cd86da16aa229d35108a516aea44866304324abca7a88b90b4f019c0ff918e82ab0c6c0aa45a5948e278451685c713ed157626f95de84ff0c6c3198f48828f051c08e4005800a09fa1d0c0050741080e0028202826f001409b4559800a22aa2a9c0052421011e0028046893b001424e4493800a124a125c00504950cae002832a835700140d540df800a037a083c005020d1546002924c8a9b001495f4549800a53e2294c0050a51038e00280e2836f00140db4547800a571a2a2c005161514b600294d68a27001465e4503800a23aa279c0051575134600289328273001409c44c5800a1802237c00508dd12c600285e08953001445b449b800a2a6204fc005013d1246002942c86670014199448f800a21ba23ec0051b9511e6002911a88e70014ac44467800a50da1ffc00507fd0bb600282ec88bf001444a445b800a368a227c005265d0bae00282ea885f00142a44429800a1b72079c00501e5000e0028002884f001459f4425800a1f8a210c00508b5102e002871081db00140764407800a43f21ecc00521a50eb600290ba874b00143254389800a1b0a194c14f0b5e0e1c781432786c654aa190c2bb125e48ba18ec3850d310c6636f86eb13d90c2e165815a86070a7c9878818818b1a0c06242cb800a1cec615413da5da04f2036c06d12c1048e00284d0814b52b497680a5014e1d9c00e806502450106a3c8040827b04f415042c5a5ee48aa142c37f10d50a0e08d90cb1d850966307824d8dc208aa0a3d3a5028d08f60028895242108c688c8238845719a45b141cdaa3e3dfa0e2ca3b0bb227ba036c06d09ed060e1bd89da830343e433882c48177126405d91ae82f751844ef417783020c9a036c18300da38f2007c00f02ee05ec0c18e3282ef003c77681771c8d003e7af800f1dc9051e8d792ed028d067e12694ae82d340444fa415da5da05720b3ca6f0051057609e8766828f2eec09ec1252b16049a09ac0051102571a08bc7790f75040e1ab877681cf169c14240dd86ae1d9206dc5a301b90366683813481870db41414099851a2022005c66f0015025ea8087ac8127194418e407791ea189c312403b8b4a2b92005c37721b90016002800b27c637d406189b9018617342e98099182a4d040e08076800b002c0618005079a024c4a193050075024e0058479018600149f18df50076024c6aa8097089e4c146f04097801611e406194711afa4ffc00283cd0b9a025c0b38dcf230e0bbc9f88d231941030e0058d9880ef002c00283cd1a46073201dc5cf0b9a18440058479000a37a46fa8d6309e60962005c03b00161f0c01d80991a7608ac9f1800b0d7e0c0c01d93cf001500ee0c7803a80df01bc83e403b9b3e1c6c04c8077261200ea03bc07727c60364a0680db1b3901de00580d90d6e1af403f8481084a102c2ae403ba7c6002c0a381028017063c06c815d0186002c09e8117013234ec23382310132119c69d85cd0b9e0b2c18c8491281a01dc3be803a801700141e686b70c7e191435e85cf22f2039c8b98491281a123c2138143001633b41538553095a354c66c83ef1959030e0ae85cd0ba64b8409e86bf05f20264a1e80c30c8e1afc1a888091b19057609e93e302d202640ae4169827a4f8c0cf40d9838a05a406c9401260e4a4c11593e30b9a173c185802b14220c844eb89d113a627042ff8dc7047a35ca190d3070f861bf2185c1c50d7e08ac0b493070f860bd2165c099234105a60b4822b038a0b2c04c8d3b27c61afc181c2f30562040a180c99906b227ea165c1690456071435f86b1281e0b2a118c6fd27b626246e88da70462355a0b4c1c504564f8c04c8d3b0206026469d8301287a05a2180c6bf0b9a174c015811725c20be2115c18f027907160c781c527c60c040a3819f8c8e18e412b8005079a17340cf41c5860602642e685cf0c2208ac0aec6bf0b9a174c0ae81c48457191c35f863905f2095c01593db1b6a37446d392df04562622181d3e30603009438d940884b317342e783d304b105760ae82f4859708148a842598b9a173c62b423d860636b20e6c6470b9a18e412c8da50a35067e6c08dd52122146a081cd41000a173408141699b1a191c35f835105f20264404415d800a0f3431c85d304024ad20a3d40f25f5040e6c08d8d1aa225646ce40c39b1a35e40b28d5a80ef050c005807680f7050c005945880db38b40b48dfa80a3056c99190d6804b063c012813d1b3200960c7807b0056014403680251ac2051c06187390e8214ec17086dd0205051e028871b00560144061806d00f600946b0849705ce1d0438c85b9094610840ae4025828e0094036805100f600ac38d871901861cf439c819f0d820af415f82e1092e0cacae38da3213a01a402a806511da230c5868784833f0144061874100da00ac01286d71532151c15041038e361b5c081853a828f00ac012805100f61c6c38c81470ea2137c36b873d1532571c6d182bd057e0b843af83d91f6e42720a3c0510056009426f806d0dae14ec1708a990ea1030e3a88050804b014403d871b00561b5c06185bb0e721d04012810385ce0bac309815c804b014403d85bb0e821ce439e87190e36))) (q (ReplayFast.packedGroup 6 0x115427f89b51442023c03141eb80662792087c9fb277a0c2452b89990602496c108829d2951034ea3c815b0296292c0a1821d0daa1d4452d810f01a60d541b5836d0e320d044e7899907361f4451f8a570b16283c21c89b7103a2de44f2410f949605dc2d482cb09be28fa069c21d26ea283c3a88a5b031e1b540a1947902b622a406989990cc6094c205831b0c1a27941bf8f3a81a7292c21c814b0b0e0a7432894791152207c40e8839104a1a6ca828a2114b21bcc227932311be196c4f2803314ad014602883152a25014610e86310daa014439193750286043c94180110e76296c0f380f3139e0c5479c89a513f644fc11c81210536485c792405180a2050c32d86630e2e034c318849903d5034e0288717023901460878143043a416c839863703de03ec318805101a60bec52d899902ba0a74a9241efa77a0bf40f5c1e714ae296c4cc87d1139d057613a849c821f0574087896d0a6a07ac0bb9149055612220f5c10f001e05744b6814314be08b41c384891fde033c18a845d06d6273a0aec10f02ba3bb40bbca4b048216a49878a3e82bb297c1c3822d1e05043e007819102ee18c42b140b5816a00440a1815d03d60c6c08741eb8b5e183418d8efa82bb050c5cd83150e21043e5d683151dc102d60088143128e0e8c0f5832903dd01463b386310c710106318815c8023004410e86d5031e01040ad80510cc611ac1b78ea70b1a03649ef87390e7a043c1c482bf067a16dc05a81910a924e4415040b58996063c0af883b0c62191c05a433d8b72124c09e82a102be010c25884a7094614441e58262821f192c280813902be064415040d988d616341b78663021e03620aec1910ecd03660ae80d902ee1d9c1cf8275259d043e2c686f50736137c15f80a502be06443b3800f024242c40328548814b18c45f9855680a301044b6815b031e043c028833d0a1a1c6c81d8eed014a381456a85a91922024456d450d808225b455b433d808225b40ad818f20e20872028c18f00a1043e01280519dc60d942e98aac8083063c008821d0daa0dac403937504a60aac1ca81d506760f247988631021a043c280804100a21d0c11e425386d609442d54041831e0aac1ca81d52a4a1a441e491c1242a03040868683008109461b594890cc6542ca868163a382102a008c21d0daa00ac393818f0022058c89f93750c1a0c6c128907304320cf41a788a304a61cec406815c867b198ca44913f221a470420587b50d760b0c6a78029242a01f4a8b93b110a9094615583951e49058e008871b0e150046393818f0056087436a91f325ce445c306831b04a2058c952812f0a1a0aac1ca90cb242a00420b1c18f067a0ce41cd815d02c618c4a8943b18762150c940472782b625b40c7860d0e230c6c770470b831e183418d8f428d5f0dec35e42f78d5e0bda37fca0d02a627c237ec19111b11bee33f911d074a445417246c386e61b0a370d5bd23851a060a989fe8ceb1a143a4426988ce05620e5c675039609a233cc6d70ae6043c40c4559826e23621d8c0f3225504de2ac8137033d049e07981268737137c36a849a872f0d6c937421d999201ee3708c33043a2cdc03d8ac9052a28c40c7836516ee0e5c1b58b88872f2fa41938cf3146201ec5648365043a2cdc14a820f07060c3c34083b119da050c35f87d680f71b84619836d0cc608641938cf3128a28c40c7807b0dae435ca868ea72912102a03dc6e1186601ec1b686ff17110c9e5188ce10b5e053c10e8b3707364a643e9839717120c9c6774397843a2cdc1cd8ce1029e0e5c66c85af0cf21b84619836b291244e44438883108644444b48cad17d21a84676814316fe33ba10ec6fb17d21bf467983550286227c10e46fb8df628c45c48be9031e0c3c37fc36329f51bf60c786e118660e7437d8b8917d20c3c1bf85308df71b8461988070af31b5c1b586f90af2163a370cbe900f62d5c5184331a106054c1bc833115b918fe329829d0f4620e431f4009889e002236ec39d127a206a0c2c5a909b60dfc15c8153030918be0a9862f05091b361b1830f2b4118862e0882d105220e488886212bdd1b0e0a5889a8d7f0dfc1af46bd86b2550205ecc8d017a063c6428c8f0b4616ec2e1c7511f1902f635e8a0b031e02f42e18b2917a60c4c1bf8b571ec60e7460e40bd8b861c6c59480bd073a307441e8bd28d7b063c5058c851906053c2cc8eeb1f0a48340ad942700551ade6098f628c2f13642cb87628b87322c14d8c8d07062f4c18985dd0b8657ac6448b7506be1f5a2e1c6b7183a185c2e146b78bba322433e86f306260df414d83b90fb21f5c41f8825156a00cc1b48c868c2f0d6c50540bd817a185c505836506b62ad4a858c1c8c2f323430b8f4b17a60c4c93a8fda817b185c5ba8a0b06c602f230bc37f17a502f66468b75062a185a043d249010e02f231ac5c90c1218d2358c379126d00f625f803c8d3306b405f469789be1bd49ba858d06de241c6dc91268ce326a45788239073e063c4d9815b02a63b9207cc0ed01f1192e360850105e9191e1ad8956805b00b47e643b7853a0e1c1db4645ab86281231fc7ab034a1c2a131c21b04c518e673e8e2d02f239a2313c1770dfe003a1f7d5c3140a053c629403b87de00ea312c6d7291918661bc837f1789135626a95a48c1f2d3c5a34607946e28e44ef85dd1469) (q (ReplayFast.packedGroup 6 0xdbc965879701020972051c089002a028c5b5831501bb063c9b540a3811200540c78eed06363d140a683151399022600a808918a2294c0c780a28113005403086f509be452422f8b490c660c6c14d8fbf268a3d12042c94703d9018600a8059831e170a023c1f103ea1a3201ac60114e5008621c8920802b004c0c7858d000a005401085b70746011c01a86b11dca0dfc026c387179d011e1d1818f12da29fc77240218026163426585bd002a063c00280210e12132c7738957004a174a010c0211de23b9c38d85d300c100860a6814f00c2186400dcf590e823dea00ac013012e063c2c68005002a16dc01040158026025c00d818f0b1a00142de84cb073612ec5778ccb1eb21d0400a8f088037004c0c7858d0daa006c38d875127be00ac2db80970996073c16781391a8900d60a6814f18a6307c0168c4e80430e8c3028ee50c8a1bfc016808480370c6c009802b012e00140c7858d003600842db8ef10c8a1bfc016c4c1085500860c784cb002a3bc200dc50b13a9005637f895d1ef5004e00d80210e321b5400a9277002600140c781e480431b54009816e802b004c36a816f00361b541ec8007004a12ec002801480371b5437c80138daa1bd40099375277a006c36a85b700261c9424293bd07361bd400284df0a7215c42b9943b0daa1ca431b93bd06124dd40108cbb0aa6147a010c4cb277a00b401084ba805b063c17d82fd295e0b7412f402195de065c665902480271b541cd86f5000a004c3a091f321ce006c483802509761b5401a401ba4ee18c401040138daa1bd400980250e7a1c642db80050daa0e6c26f801b05c212ec48391268037006c016890714a227ac4ea8a0102a60372016c9670dea137c5e5927726720f84075935502220f949da81452aba0cb200dc96706e225340c786f509be01642258907026a038c93b80eb020d001636a80050dea0e6c00d802d0672011c009c0130e41011e00286d5003600b40c7839b06720cfc16184df0dea117c06185b70e321cf4015831b074a011c026805986360c447a1404d8996241c66592772742184c08840478582162c46588ad116a223444987d1116100b683c87410e49006e00284df0dea117c06185b70b1a063c00d950309960aac015831b1a8e05aa00dc4df000a1bd422f80c307361c6c19c881b05561c6c0f440058b7a006c00282c30582011c38d836d06721c7c01684a907d22312016c2bb00560cfc258833905821a8487882df0ce20aac0164047800a0b0416182bb0d76006c2c685bd009a011c33f8401223a0d9c350867703a6540494588c50502016430d8431287d013618d818f16ce1d447a440478036001415d802b05820b0c35d858d0b7a16441c38319008e19c494580590e62013444289d313ae27044e88825252d01362c88059011226844f68361009902261c383190b221cc4442882502d6243c713405989be1b5432d94b32266141499c88c4808f163413083a7069e18f49414005803616f426f86d50712153c917871b0e3e063c04483a7000a2eea00dc4df0daa006c1c4854f20ee0d540c7804706a6016438c8f8880b3063c2de84b10dc1011e31e816e8037006c137402189be233200dc01b044a16f42248021058617bc26f86d5008e25e42528539074a1c64479401ba5560b0416186bb180e17bc2de84df01f6006c01483fb04de011e35d84df0daa0ce40c78751008e449c29e8088808f011c9aa401b8daa016402a8057047a006a07dc2c105861b5432d94b307ba195c01440d383c2126205ac097031e02d204bc0d313f603ec4e782b7134a025c1bc8a3f149625b42d4895081f7034c0288ea71332025c4fd8a3f13ca046c15c91a30f921efc142814281a7034c52f8097147e01444f2837f02361b7407d80510b9a26643388295021f0aac9a140fb80a247cc10e40d3812e292c39585bb00a2025c0c78a3f0b523e3204bc051031e025c52f8387043a47cc5078a4b045a10e40a186df247a052c4b6879f06364fe47a44097843a014467f91f307360acc36a86f5149628840288a5b12b6132c33680970462056c4b68f08812f01441c180ab09161fdc3fd8bb50eb24b4457c89fb25ce2662028ca4b043a1b543a88a5b00a21c6c48380970b2205dc2d4873b147e137c4bf9276812f050c3a8821d14b6014438d8097139e0c54365890706aa063c36a80d31496043c15986bb228203ec31880ed05ae48743d787b302e60cc43eb89fb07660db414e8998821f050c3a88a5b00a2025c4e7831506aa034c525810f12da0db48ce89990ce2229c10787d1070619bc1d98a570c7e1f62087c21d073628fc52d8143021e0db48ce82ab0ce2229c77b838327be3bca087c4db0dc6273c36589fb06e20de415b95f12a9a26d44db8685086a4b2a04bc36f06d6266458789fa80a31d4452d821d0daa050c0698a4b11524dd4507809712da27ec0f583790b2209040bb85a9021e1a0c39d8a3f0e2e0e6c26f8051045e0afc474839f115e02941d283fb044213fa028c18f0286273c18d8050812f1d4452d818f043a050c06988a911c2540c4f28671053619bc2ee8a590de6117c4e7831b1b56014452b80c327be025a0f5d375141e194421c86d5115227ec1bc810f0b0e207c40e88230fe620e44129177030e496c4e7899903d6295c2bb81bd1e46499415985fb079a14441ee85e52aae) (ReplayFast.packedGroup 6 0x6c46188ce505360ec20d8ca2f19ce06c467486df06822cd42c4888b20de0e141b49059158d0da667381b119d20d0459a83c306d2338c8408ce48363063c1e181b10682094456382ab0c1e0d9479343c383622e1c1b18ce7062a063ca7d41b186822cd41aa83c319d20dac5c38ce70dbe0c540d843c380f60d541a08b3506da28bc5638025052a063c1c18ce50556241c329885f17490f060c7831b1e810ece307810e868328bc1a08ce907660efc342839d00f6063c012874f22921bd45f38cd7219615021dfc02b227d0ece1a0880719d10d065f38a2f19ca1bac80189b1158e2214445882520de0d041b48ce30066339a1d8ccf7145d0d76aa18be686a7130425f8c7708ca32aa128c6d704a23a9a1a0c6cd170d04ee200813a867f0e9c29a433d8cc64b3c0c8828a866b0dcc3da43298326109a0abc31b25de11ac1b7858d0a92096a00bc01702ad079600b81e480c7005c0314263802e098a062c01701890c4600b886680e3005c038430f802e1dca184c01709fd0c0e00b84f28603005c2f3409d802e027216fc01711cd0b7600b88e485b7005c47142d9802e237a16bc01711b90b3e00b88d4855b005c4684297802e23120c9c0171185063600b82ac8053005c014411d884a108413340d7823a2ecc06b411d8f1e3ae2035ca470626278202bc4e704d101568748587087202f2022c4410d064144695870500f2080a021cf3310e23cb200cc6d70c220b1400c9265037a144477e936500d60baa00cc611058a4ab200bc0172382015c02a818d008601143a88bba802f064c00b801902b2010c0228297023a0a8214bc1930086011420e428586da0d420e3c66b038d09f600a85ba84df1ba45a542598dbe30da0d4c72f109e06a2129c21504ae097413b8136823b1d045dd407580ea047211ec66d18050666379852e82af03d4278815682770664574813b06ce504c88e81fd25b21b641d8419986ce137ca0984df09ce1acc1b3911d0dee19fcad8823d095a481c64c863b118a06642f4955c847b1acc1b3911d0cfe557448b84410cba12dc1d2827d0df508e61558a87268508861be8375164107d6189830f007107c614a899e83df1b3c5a041ed853619c20f5c995148e550c4fb416f82de18ca0dcc1b906de000a0f4c4df0a0a155a0e5c4410395079636b88e70711078633282170749074e260843905b5072e33283a483571f1408741978dde0a6c8ac81cb1082188c2e84177826210a20b9c593189d05be2c9811682cf370c1df41458c16218a09ac6511c4e4e54aab41119efe431481e41078b464b1207dc5990ff9034e25f866d0ee1024e328866f05361db201cc03913ae050c015818f1f1a16645d0408b8b4644ba044c9d70e662ef401c8143005601cc0b64039974200e45b780891526022c4eb85af029e41b444191111f522df41b6937525362e3a045cbbd02862e842cc803916de02245498b6506fe0db42ad88fd13ae063ca44802b029e3d7c7768f850e26102a044c16d0ea20224329822700722dbc5d0855b11fa024c34283ff073a486ca81913f086a022c9ab86b50d760b0c1ae814b0b2223145be89350786161c5c194b3103e19b45d8883907e61a2c2fe8bb68127024c40f87a901a5024e58382971742050c107866f0b32024c5be808926ea2e3c89a89d681a72c1c14b8ba10286083c337859901262df40448653044e0e0c333942917061da49ba80a90d06110425c84b30b6e1d040008463229502260a18ba113ae166438d80888073050c0b68ba100722df426080d32276209c2cc85c481a700e45be92bb174100e65d0859902da0de406980390fa6209caa0952b0b8a2a4c58384bf08ca2e0a069c35b13ad0226015912c810b0214030808909be1bd41cd816d04760c4c1bf80fb189e1b6c18d818f01a60ce479d40fb86263712044c089002a137c36a847d010b063c0698355010a0dac06cc633016b0c6c2c04085802a0e8c0f6838701b202144b680b481b3034c31988f081130224069c06114a2063c03080d30ba60362042c015128e029404240d9831e005426f86d50ea2313c37a845f01c618cc18d88a281a729440c786fd01a50226044871b01f61e7c06c40fb8e360d5400a903b0746063c30c86b68113022436a88bf179614fc0d5408987be47cc00a806106aa02243a840a58746036a044c4df0dea0e6c159816d1a4e08ec36386e506260dfcad083350fad018600a84df0daa063c04486f5130203ec0398061014a038c29d8191020e03cc08895df24ee147418189ab0e361c5c1ef83c10e7e151c22d816682231b541d84107802a1d9a071c6310a26155a052c01500e60e6c37a818f09be0afc071853b014a0b8417d40e3802a0e6c26f86f51302117c36a847d00c601cc0c793150ece038c0c786d516a218c43c889ab0c8e20c2071c42303a1018e37a8d4f0d0623a41fd839f11ce34cc031832b078d018600a806101120e6c37a818f09be1b5452982411a9e1a0c083845f01c60e7a083ca53139a0c6c36583152a2603cc45783ed0802096452740fb8022292a044c751011203660c7827e8113063c042879f0b9d018600a84df00c21bd4044845f014718cc06e40898112018405180150dea063c81b839b0c323bb47af873f073e038c0a680d9178a2aac18983651e8a0b647a940e38736278c4fc822f2a86265c3318697042a))))) (q (q (q (ReplayFast.packedGroup 6 0x27d2141c2c7004609c41e789f884e300c40efc01100a1062e2cc85a11851051e29185651f064a04763403187f60fa4291844d028e063c1388011084200c491b81df09ae3f4c20a403182b60094015908b1d4e00c20a3c18f07f60fa4291844d04e200440c5923713fe180c11d81730506051a138c523140227ec00085651f05062e012802b21163a9c0ad83fb07d2148c2268031084210744ff923722f6412419685b9092a09c40c7801123d2159420540318a4655740188611014e48dc012818b00224f842b282468843063c7c7441d8bfe180c62f440b989e1bc411d43fb87d231447d888230f1631442d48bcd1406053c3ee43e987d242540c783f3089a163c7c443e993ee30fc21c8c41124e31121f3cb1b0ce20f9c58c8b1d09b62c842b28e9a87cf2c741f48b1707e62c6c0ad859907cd0fce0ad801487d32c8433885671d4a2c6a087c29d021d0f9e338818f1f390f96260887487bf12bc7c64243848612d21eec9cd062a294a1c8ceed1cfa05947a94167843a059c1c843d99dca059473943c38072218c5014217842e548216cc3c304c60b621e1c67f22b906ee2cc85a103750ec610d844907490da614b8d3286bb13048ab4317887213042298918861f46ec18b823c84e7473442c41b38cd6165c26092c4835f3d0479f85bf1e89042e36f8c9f25d624aa001c08b0156000c07dc0fb0f260c6c03d802b031e0f0c7a240ff8bc2043a07dca3b00f600664e48a39003219c4337829b2be227d44ef860706fa36ac33e835f14661f5c42986d3100a1a4c2fd82730c3a11e425f8a1a803328e44e48019013a05a44fa89df062a0dd407d87d72b4103ee365882506be566451a401994722724330899304e6194c14e87d114661b4c00c89f507fe110450d823d10a62de44ef4019947203ec4c94003811602ac00c8a391476000c4c9810b100e03fa085c003132628e4330810b130a03fa085c6710366000c4c9829d05564d0c51c871b02160e0c0d741b38de6181a0d7c671053a28e44ef860706260df441f87d92bd5042e4c980ff93ea03eeaa189de80071b5c03d8a3908d60dbc197825113ea03fc33880fb14663c8c5ed9265037a48d4954842d04c646b4379800281f7193c30494ed01f6213a07fc68508ca085450d8425255219b425f90c914660694363860909e90066330835d01fe11ac1b7807b0ea2094400c8685042a4b2c21292a90886111467590c905be06cc194830f0dea1bcc000861107a606bc983810b21b10c3e36b848f01da14ec983830e803311ac3a8825106de1b5c00c83b106d206f491a92a90006098a1b4c32f06d20f641ad8377277617d21eccc3b186a193c30494ed10a620940198bc086d30da419743b18ea20944197829b06d32c5c1ad836880331d4403d836f08d61bd4379800100323c8c1e9818f035f3e047aa835b08e103fe1ae81af06d61d44197880701fd0e0e321873f21ad03fe15585e100f6063c5bb836514f2166407f41af858e19841d88c3d18762a9c329829d06ca01ec1ec87d90fae1e8c41c87bf104a08f4a828c2713fe1a0c37990b9041a08cc0d2838317821b941898033186a06bc87985fb28c20dfc34e830687070e0c3a343d9954e0d9414e8c3b07760c4c5e043b186ba529c197836982a2063c0ad861e86bb1b5c33087ed0e4601ec012807317e1022e05586610e5619ac03d875101160d7436b8ea70fda1c8c19785970e5a222c8378369004a44ba1b4c9930d5e27d21aec08b06ba0cbc36f872b0ea201ec33585970e5a22143d9882506d20dec4e48e270bf6182451986d321e64b9c0d2956313e90dee015912e86d32a2c13d899286bb022c36f872b0ea201ec1138653053a4d0c3098209108e43641978597038e12e47a48415062a00ac4e4408b8e561d441ae8acf1d4e01ec51c802b01150d76335835d18760dec39783590fa655021aec6610fda0d7204ac09514650d7604480d1a9062fba055cc7d015632041ae8885104a2f4437580d106d22acc8018a0886d30db40558c7d18fe1d44019908b18f50d7663e80ab06ba3202055c3b1015601ec1f3836918fe31d463e80010b3a2f44189837f1ffe4f7c7f543b1815601ec1f38c7518fa00045e892ef2736426c408436998fa02ac000807b07ce492a0aec39d06fe3fca055c07b18fa02ac63584bf065e10ec4908a08815702ac5938d1701a3306c5e88c7f06262d5c50440ab81a202ac63585b7065e16640c7858f1f0903461b48c7d053609841d88c6b261e16dc341815d07b2245c76b86991e6238e438b80d10a5105760ae818f07863cca0aed217035a43640ae857f1c8616fc72343d987b2485c86c815d1c810f660c78f2c8787166419743b188fe12fc26583b11e5a342472643b1a42e43648ca8e4086d331f414d826119fe4d0c63584cb26990d764d88bd0835319ac0d4435388721304561432f99ce06c6517832f03622e1c1b7835d158d06c61978355036230c41a0c31506f2236c94e432f86820da45638ce708d62e1c18a81b118620d5c9de8ce300f6339432786092be22cd41a98379076a1f643ea8839176a1a2c315832e86d3339c1aecce503620d74618434199ce01ec0d88c3106822b1c3528be686830d0459a8ce506a60ec42e28829176a2f9c0d88c3106f20ae41b443b186822cd42d08cab08ca163a1cbc3790d790da61cb8a2e8683) (ReplayFast.packedGroup 6 0x27dc4f081eb022202dc1ba86e50b4a01ac0008a1d097e006c048858d23e611ac17b873b0636115c7f44091948a1bcc5218603143a28fc05e84cb01ce04d439c8ea71395006e51f8a45143a12fc0178a4913ee27840f58111016e169404884cb0036039a048c6850cc61b542c691f308d6123c04841738aa6146200dc379031e48ec265801a8293119405e835d147904ce3418478822319c4523813313960dbc1288111017a4dd42d241118ce204cc4e5825113ee0ddc32881111486172c0e98a3c82670a6c18a89e10bba0df4521835f0fae57aa088c67d0de619c414d866f064a57c410989cb0e8e21cc1b7866313c201ac2d281b90dca0ae401987c126ea29040e48a6f24ca17e416c8f0a81ff063c62c40fb82a61ac2078c3a701b5039e52284bf0b424dc2068c7d3072d02c62d492448123063c18d8091016207d4a8940b18e823532048c127250218c48c5407b83ea27b40fa8315138100660a589468007000c00c836b00f6340c1288807159a2cec15582950be628da03dc0190e5615e200cc003065e006403d8a370b320dea00cc01900060cbc38d8a3700f60094030c18f23f90066001832f171a28dc03d83630056063c3b5400380320db4001806106361e4c0588091277a2e2c51983631fc102c6001801900c20db439586630baa02c460380fb00e102c6001806101231cac07d858e80e30864a7a94890b4e070a030c0190cc60db495980910b1d00de12890a280330064001c003089a34da00cc07100c2022c05882ab0bc2006438d8a3913920c544b9401980c201c401b807b14664ef400c858e81630184038807b065e264c51c8003079e28b437a8d1718e2286c055c59101a5022e03d80ff073a2a8c33a890706361e4c37a8a39075e4002038c793006e0cbc038851b029e0a74045800280e301c4048c44d000501c632d86d300c2176404882ab0bc2163c038409180564522045c36501210186197806101162b446828b911476000c14e8365062a053c048c3bb0f024152045c061065e09e418d87930ea216bc015900680e317643dc8f3127fe3882031c71b2685018601b832f008e146c67d808b19f21b7c14e8653064e165c26081c6808f0dac807403780f600dc2ea80471a0a2b443e88b9106d60c82023c003065e011c56786090d8e113426083cf158a01842f0891910a62094a308a9a80c31bd45678d17223206ec55f85c52bea2db2023c64f053a011c1ce8807000611340308063062e525c3e8894e80c7175430483d31472009414f40618872130489f95030b22052c48f4047853a011c337820f0006193c2e4870f0872444c4054047853a2cf430487d115fe1b5c1b582bb000610e41e789191666214437a849b05ae444426a4037865e00dc0234053888212a201bc66b00a61cb4304888710724dcc0558661006d011e19780530d8e022c2d7804680a72b3c045805306d616bc21c829d0cd6193c2e4870f00c22cf4107906b25a5018615d84390c9e175410f949d06a20dcca4a814b0826071c07385fb07a612f466f83671961014e0688b8e808f0b4c304864f0b9219ac5b091a70ce6318c44384170266465c41c82d50ada176c34581dd008e205c2618229118e2c2201bc44d0b2e193c2e4866b0e1a1b7c39686c70c12469c33988871106318c2b2856b0ad20f348cb88431072444402385db0d162db40ee84b9098e1fa41158061086a10f423b80531ac224c44a08037129101864248583045213744638052804716bc01140318b5e168c69040238b463472010c345055900261388061004601c426080090b3a311a004c06104e2008c03880010042113403180090b3a245c09290c509962f0c18981cd1e8202c497b84d2801301841388031004601c4000865100c60024379873b13fe408c3348603207e1a2c16288531ff221042f882ff0b3a2f0a038c17318890026010868504e200c4030802300c6062c04880710daa049c0048ed502ea3c12048c44d046901c62ce8c2e80c715942cc8c3e804701841388023189e09c4010806100461134260800118a230fc2b281108047008c0318775188d018e01184c108720f3c49089f68047008c0b64061806200841388685089a1bd43a7809100c21a1437a874f00e21c4c0314071831e4832031c18f0d0a1bd40ad874f0a461c6c38b858f09d60e6c26f847d00c60fd4200831b01c605dc8c0909901e207a40a494cb033a0854038833c82ef094c122809902be14940bb4061889a16646278c51046a0cbc36a84df06160182048c27103161134265895726e200861388031089a1644010816d012216dc6168c4f046a10dc61c907f002a24fc4144091804205b42c88271004731149278c4e8043008c13884c118a20084501402380460a0c01882710e72113411a83e9098219442c8832d07e6171441687f310720fec1e78aab01221d821fdc4c10ca22aa447d8c3e87d311340188235004616441388aa7065e0f3c61785b701a6309a196c9f9079e05da011c28300621d0439c82710d0a1134331832d0a4615941e7800100461b5c1b7846b091e3ef409b89f9031e091a011c02313850cb601880b70cc60a0c13884c10e821ce42c88685089a08d40bb802500563ef423585c5052604dc2c7882d2a8e0fcc41c81bd0c3a18246214177938627dc0bb89f4850700c422682c700460a0c4fb83f3046a)) (q (ReplayFast.packedGroup 6 0x72488e85f9139600041fe841123a242f413189d10d8a2724076831082fb0a6c220861d29da12e432789d102fa07744e4417d8b1a450a058c4410d06109c338840713861bcc0288377053619bc0e5820d0cca1ea441c826b0c3a02c405484b907ee0ff420084b3258e098c4e580010e82123c079856502f905763648669090652e443989890f52210c41c824d12260fb44e280b1138e19344e640b18d0611e423281cb0882270c338820d06ee0a6c13590ed0c39013e4ec80390bf6182430189d113a619f437985f72092072402786711382057437281f51386171caa182b906ea27244c4830720a22abc3de89c5086a44440168401003602c44e6404f8bf6276401c860313a61bcc33e85f70c12013c4e8415d8bf6276401c860313a61bcc33e818113a2069c4ec80390c06274c3798c71043e17ec824867d03022744552849f005a02744e2404f84c2013c8794091807227640ae860313a645ec379839d04620c6c03d809082bb27644e0815d13a645ec379839d04620c6c0fa809185364d0c90b809082bb27644e0831b03ea065c0ae86708303276401c85d50c1207a40c082310de60c6c03d8611201107a60f480390ce206060f58853104a06020f5c64f00721824a7641e98c9e276401c839d043e1a144e0803310e6210c41c81e913a617c48b8950483d300e44ec89c1006621b488888731072087c1ce805116da271c351930f138a272c42689cc83bb171c4e041d785361f6a0e9c5f928fa17da06fc0df0555073615581c7268501ae50b8a15131e01ac50c41c78ce207b40f841c386ae0d020ddc2a503dd065e1be8196820f0e1c08341b98cc623020dbc3d91e9502e615480b880bf3a9c02f40cf8956033a0cec807077d04ee09d91e282f70d9c88e81fd080204ec33f84b70502075c37b86ed00ca2eba05cccd1017105de3c88414827f04fc17441578e1e0f8a067c0cf036d04d60a7814d18a104ae16f81e50852092c16740cd8322033409a863105f6009409540cd819a04d20a4c14d12a904d60c7849682231c6c62a410f844e043a073c58d0cba1b641f0929520a2427c87d40d390f64ec428a82e1085e4e92045c011012d01e69ba858d120e01e2016c13502921134016808b02ae132c04b81110d8e18248f88b6d10a620940bd8157026a0524016808b012e11342658111083618240bb819d01ce1644069419d812e0444304866d0d8e13d40d28b6d10a6209442c875707a20f340ce86d50dea137c8e481a912fd06762af85090d2a1704186859505e20f720bbc6d502ae04d40a4802d0116025c22684cb02222db442988250fca19b41e883cd086e194483981770dea0e6c26f8bcb117e3f0c289869f0dca04c44c582110c6905de016808b0292055c09a8097089a132c088841b0b72039a088c097089a067408883cf02ee163c9de8a3282ef025c2ca817714824dc40d4c4df07361bd41f9818f002a117c1a3831b1a8905de04b866d06a605da088c097086e19b40888a4c833b025c275864d0b1e4ef45264157811600b409a84370cda052422684cb012e055c5328111958604420abc0970cda19442ea81770fe620e47ee823d0d1657bc4888a390526243c33889a1031e19f4331821502ae15ba0bbc097022320b483f408b805a04d40a4808b14e6025c0888177147206745328fdd0fe620b43e3419d886e19b45618887063245520bbca73006a1d4426689a0811b00d44d0408b805a403c09a8097011604d404b8b6d109e41742f68853104a00cc4f7408b9122299a016c149089a00b438a871d09964112016c08b02ee1c6c2268097005a01cc2c785b903520fca016c02d14e5022e0bb871b026a052422684cb012e022c04692e7005a495a055c0351325023604680968117025c38d8355089a241c039875d0aca370c0ce92e706d6022c0d480ab132906a637a801509be15320cec01b03070fcc2c74177889a132c0a48176830300cc4e040d38ca209cc6f7408d826a143c0c0808d01a6268a0c0c997006a295209aca29030208dc0c08a2b026a0604226836d251506060a48651089a06044ee818304a2271c18d819d06e60e7433895ef0bba214c1af8a24833b0db4265818f1a89060e4ee8313030605244c88911053a216a0c1c66b145619bc3388149089a27741898181100e0e7418d84cb06fe3fa20c0c9f314420d7450f4177831e3dd20a4c44d199504d603589908223050c2cf8a28806b00d4335838702221f4c82e8180822301ac1c3866b006a0b4487b86af1406291c2d988890f12089c39583b706c200e415d811104c21d44087411186aa19c410f835113da052c3ee4035829204d42fd806b006a28a41b38a6a806b0444445906f026a01ac113872b0bd61abc501890f008e00d20bac38113d905260358653053a44c44438839047a050a09ac653053a0774427905d022326c44f6806b8ca60a7436f81110352104c1c0838500d619c2088c60902220a6430489e7053217ec36f8653053a19ac87981a5026a060c87b88870f4608cc10889da826b182414e872b026a0a644f3804700f60e1c29041358c12044614e822706aa517c845934313ce184c18994c3012343647a4406b93b6194c14e86df08260dcc62d8653053a1b7c0ee8853104a389c4e0402f8cd24e5a00dca47005e292452289f7147e27840f58111029228fc522802f1492) (q (ReplayFast.packedGroup 6 0x168c13d402381461cac011836d01d60c543318115012e08b41c383f902162214001882526ea419c0388085147904561b683630ea20452075c14314a600ac1b1818f0efe3d4a011c0a30e56008c0a18a530056063c3bf81548047028c0758023062a1cac69a85910b6a12bc1c385a32242087409d8d1e804734a418a80232031028e051808b1a49028e051802b14aa036601589e30c660c6c0c7837f2b9a09fa051c0a30b2218cc2d0859d01b2070c1b68a4d14a6278c52a8a3d048252241bf82b5227e1a843388835149d070e0e18ae315a6146c5708a9d1582345c56f81f714f9070e5268a530fa2294206cc18f06c603620aac31b0c663d12081c325020504060aa807281330dc404c811481d703345468363132d03361b28361001902ae0198a54811302ac51b402f8c0600ba016c02d142d0186066808909d608749c2802b00c1033627593850056063c73d887b27ae4fa47a180cd01d5022608084eb270a13ac10e8089031e159c7be92310c663d0a081c211058e040c0a1815b031e294c0a6802b1dda16743bf8d0b0dea021408f83f1065d040e18a835706f2070c08183b514aa1f5c412922d149e1afc4f14211989634a40e18a4c841f3e34039877e830f00e41bc8153030e1f344108968841b0e041898902840700241f341fd8192329a0fdc0d7047507de36386e5246507d67758f8502f207c60668e4483df542c298418987523d12028c7ff10d206240b28ee90b7e3bb2025c05103de42c402541ef84ce105438d805102b6075c0c88373001d01463218267082a1c6c3ff81ef069e012c86b834b07520b0c0d7815900a201f420741ef83da10520ebc415048e20ec2df81d683db1cfc3a841eb91ae46ba0f4cdc30d921b7c2cb815709b21edc15991ff061a0bd4400958080ef1b2c36f870d0b2e136439680770e950116022899280ef1a9c354807683c313e4415413b89be04ea0cbc5c7032d077687484f91039069630486c72072197c30a886d05660694401958105f1075e3ff88791dd9074e0af846910d1073e0e7809683a328340168a508383422c26681c083931b7c6e18616832f279c6068c0b1802063c5fc814f0b3220cc5f5892917b24dd42c680251f09062673e85bf1cf106061d58f4e82ff0704312417d81d2039410082f482bb07ec0fb82f2829308143684095812a28da08cc671063a0df44f741098cc6301c1b6870300e103f692a904881e3052414e870881d718cc084814f1c6e05fc75740c981fa16b431940c1921e4f9c0b640a9a3ea48540608069019101e689e925280a3152c90e80eb0699013e97982f080973d6c4bd8f5e808b267c04b8045132219b425f804f0a36012c1e683d11341012e4c880970096268c2c686d526ea241c4d08bcb08362652027c0450096268c2c683e11a56013c222937500a201943ca90a508e901461f086d90cba4a54695937500f2241c2ef404fa0a20f8432e914308f610c40e840458096268c2c684410d06011432e83e1009e0a1a022c51b0096268c341844100a201142c686d50cc247cc9ba818f074a241c4d080a9131a056c0a985b10d6102a616d84a90a2e19c41e681d6812344640e64051808a166404b404b8e564aaa022c58d132e2944529803314aa19848f98051009628f43718565008a01e4526841b0ff2287c1e684410d0643ec027c32b08f501168f9803314aa0144529858d132e29440258a3d0aca1b549ba890709c2003436587d1297229345278d2b008a1bcc33e8da103a5012e9ba890723e61b541cd811117960b841f0800d0fa22932019ca51006a265a009c66b14a10036009800d1385004e01c89cd0026276436f804b138e33f4442882513aa00d44c4946513821b4c01989d08097273400989d9012e165c02589cb0dd2136c8ff8827009e1f3c4e4404f939a012c4e584db012e004c4ec8597009e16344e28e592222220c2f1404b8122012c1f9804b0122025c02789cd002627642c68005138a052c26789c08097025c00989d9139a165c4e483870096159c01c4091812e004c4ec89cd009e02444e4858f09b211043308393138612a40c780f08123004c4ec89cd012e165c26f813b13a644a4444875700724ba400989d913820e644e680970b2e137c09d89d3225222243c487570b8a12e404883ed0aaa0a8c08c80a90311024600989d9139a025c2cb9129110e210c12689d4809f004c4ec89d5001a270c01a89890cc61c0c10c836d0a66274401c86b5066a489a006c00d002700e4005c9d5012e004c048800b13961594395804f0002063c7bf92391efa1d04415871b0866209418686948123002c4e585931399004e4e08039139a004c4e1838b0572002c4e5811b09b616a4317401393aa1cac048400b812e002c4ea802d138a27344e386f5007219344e486d509be16349ba80070aa2315400980e281971664049400b93aa002c4e28651139a10e467f85b708fe1bd4291872b00a200e402784c1046a272426f813b13a619a4489885310a2210441287ef049a2b5c228840d077a1b1c1ea80ca801727544e68cff261e110402886610016262406f829d01cf063c2cc90a8801733fc39589d5009e00e402885b70d2e002c4e489d31b860572058c44120a234ac38282030cfe039a005c6830cca0ec422084071386109c33881cb03c21bcc02880b110e605f442787a50016) (ReplayFast.packedGroup 6 0x28a200ac027001e00340108097031e001c35a82c305824b9c299807b13da05b4042837f0b1e07bc39f8302801f001c36086bb0d6a198c007815b221a51e407a83470a9a0864973801704d201f412d813b033a140c987873d035a101444e400f800e009c35a86bb0d820054024800f0052063c1d1804d036d00a635a8d49031e086416182c1069e0cfc1b48485095e0e42007c18f004e001c35a86bb0d820054024815f1a92198c015800f04320b0c160834f113a07b41d6845b078a00a2007c027000e1ad4024802b031e1aec360801502be064433180070d6a1ca46a4818f0d76009c00787670e7e0e7c07981b9042a4ed419e4049800e009c35a86bb0d820054024805b01160db402f8709005601ca02fc18f1de1016e1b6818f00b60924040805b0322063c1d18e950415016e0c783a3009a141a00ac0e3002a11ca024c0270e36063c01581f4800f009c04e818f0056001c024871b06da056c0fa4049800e04441cd80270dea0274015811f031e01249468ff700b614ec17e81910e260e2429b876680b7198c0ad9479033a086492982af02c6215c12b4049800e04441cd80270dea0274015811f031e022c33180ad0972017c34183b10092016c2c782fc809351e40ac80ef009102b60c786630096099c028874f0e26056ca3c816280bf063c25c84cb00b6056c0ce821924a64cf439f811d0f95016e0e982fc800f027408880270056063c1cd86f50116467c84a800700b602b420a9349121a4cf402f40ada51a48c47fb82af0335001e04e80270056044409786f5233e0e6c08f818f01160db493580ad000e1c2477840ad80563e248d7890d08290276013800d004204441cd86f50116294c51c809d0712139c2cc81571406040c1ab80ac82af198c1b69253010e4b9c39f8268813b0274013800d00421b4c53281110736022c51c8a53031e16640ab85b7145210ec243899b142e044c1b6925329121d14181409d804e003401086d314ca04441cd808b1472294c00e818f0b32055c2db8a290876121c4cd8a1702260274338831b00f61a3a0abc0211f0a05b43898072822304ec013800d0042294c539809713da0e04088862d147104ee013802b004e04ae0c7831b022b1d447c688bd1e91044604b800d004229cc52989ed070205b43a881b323e6285a05cc36d24a6000c361808784320a12040c5bd07bd009e851808106de11ac36b866304a21bd424d839b02b6009c27384e502220b3c2c784d105ba50840c984c48103063c23586bb057e0af415d815b21460454040812b010e22bc14f80b90cf2189a05cc15b031e198c2c780b9001d021e23586bb057e0af415d90a3010204ac08a815b0d82063c753866307e61cf42c780870326508416f813b079611b41eb810b242e1e1209dd0a31d4e1cf415e82bf08d61aec15d80810256056c3318115010e063c58282a082571a1419481830e9d020615f82bd0576428c08a815b031e3a9c1b7846b0cc612141cf90b1115e02dc1298329078a0b8c117844b0102057a08ad30f06d20e7a088c36f08d61ae427384df09ca009c014809b0b1d042e753836f03e6095429d822e804f009c00f812a805b00b40b641078fd600843e24103804204061bc8a0281c30aac3f5934281b7036c13640dd809612ca026c37f06f2013206cc2c704be514416640d38ea24d0a05ac38706f22dc2051c31f23360e5a04ac38d28de3454417407189be0e6c37a858d23e64dd4483855d0aae044406989be8043008416380b5012d008618a8020805f071c7994021805e03840518071058e063c04280210b6e02546e1831b01b2361c6c5939d09b2193441587a113b902561978003012a27d2010c2c700e2028c070802f010a063c37a807326d61664120832f00461a0c98782350cb61b4c22083a500423132042c10100e6137c36a80dd0b320904042830b261d040626f86d50dea0fcc00a85b70666153466584cb035100be0708315005e0b1c03880010aca0f02017c0a3003600bc37280a313c103ae2cc875b1cb100be18a80e1014601c416381011b86000c36a81030d960b1c4ca829d0ca61f44075802f14821f5c52188250cfa1bcc4bb81a682074b9c0c789e1147a0c6c1bf85991e761d047a24101862a03840388001058e0f02075c3612b4503869fd8315014603840c7858106ae2944500859902d63d12070c31507d502d618d818f062a0d8c2c0407180e2028e0c782c7062a0d8c05a407180e20b1c0518355019a268c331843f00e20b1c0e240a3858e063c18a80b4812b0d5c0a98379120901c618a807080ef00ac7a94071812a168c13d838700ee042c1fc88890eae221441286df0d961c1c2af80a300e2520204ac5a304f60e1c03b810b07f222243ab8885104a1b7c36587070abe028c03894650da60252051c2c7031e05a42e2815b097209f418d81ae80e30c54051807100ee0d549ba8107141a130452840a380e2004a03bc5a3203101c62d186df058e01c4001831500ee18a42d180a304fa052c1c3923c8147063c2d1936a80ef168c3968077062a1b2c148888b20de063c1638387020e40641dc868906aa0a4c18d816b04c901de18a85a300e2000c36a86f906aa4062038c6df0d961edc6e18157059201dc31480e08047040c0118c51062a01c462980a300560d8c0c78c490202313a051c103004627e2038cc4913f2)))) (q (q (ReplayFast.packedGroup 6 0x3a9c10b858f0e821ce439e80390ce200dc1d8818d03ca0e242498447021612441504037806e025a01ccea70e72198c1b782170dae001c05b9547045e0e2427183690b71008e00a8097001e008a01bc02d039e07442b286ad09b618845134029800e198c014803704321f2c043834f04ba07fc68394110ecd00de00a8097000e006c2ce803700420034235856500523dfc03f803f03cd00de52990e5140500a600a8097001e0dbc1b68023801a00845298a17140610e44cd4015800e0054008818f0b7616d40148f8500460054008800f251500a600a8011001e198c0ad836d2505008e1b6871b12e1005600a8037031e00541b7846b001e001c331815b00460a3c03f815f0a92028400e94df21460dbc003934b08d601fc027818f1d4e00fc00081d90e7e07ea011c15b031e00541b78007004600a401c8ee30b3216741ad8c3e8073063c007866306de0cdc235858f1d4e001c77693df0b721ce439e83b1031a124c09e82a10a76033c0f94029831e001c2dd89531dd9008e0c7801506de001c09a80230b76254c7bf8f530aca0d6c3c64023826a056c0c7800f002a198c1b78ea7000e1c2401180290aca3dfc12393df0e7a15249778432805302f4049814d0405008e00a815b031e003c331836f066e11ac2c78ea70b22008c2df8029004e14ec0eb810d09960da434c839f027e097a013c00f0cc60dbc235845b2312028497780d50add008e2c8815b031e198c1b7833708d6163c1238f4f25da0d6c0b2818b1cf21a0c1d8810d2312031200ac18f0046009c0ad803900763ba409a8021002900ee0038023004e00e42da800100b6001c010879c8073056c0c7802b001e001c7bf8eed0aea0a3c0ca92ed01420074a6f876e804f008c0c7802b001e001c1b68109004e3dfc7a9828f00fe39f427b8165264a3bb2013c00f0b9a0424389858f06da52240c780070cc616d4013868307620eb403c818d052e1cec0b182c301e603e2013c31b0b6a032405980011e81008e0c7802b001e198c2af802304320db42e69489004e052c043834f05860c6c0f683ad052e00e406484cb035d00e6015814f02a9009e00780230b9a0424389855f0056009c01c803b06e6001c2da818f0cc60c6c865815503da0e847a28ec3086a045c5b3852b247900ee0c7836d000e16d47a98f5f0636062201cc36d291217340c7866302c601e4014c6830996012a013c18f000e021c7768d0706363aac7708527022d008e0c7802b000e056c01d8eed007a3b8c1b1835b0b322daa007c007001e00a4013836f06da00940c7815b0072008c01e803b826a00842b284a08073009c1b6800f02b6063c012800712da00442da8eec804700e40118b6b172605342ce8eec807316647bf88371f09009e0c79375043a00a400780070072009c2b28dc3102a000c6178cdb02a20d6c246887717c9009e00393750aea3d3c007835b007200840138ea7043a198c01d93df0b7648ec01b84331eb61ce439e815b07560bb41d28247047e212a01dc46b000e3dfc2da825102b6062c1238441013646240c880dc8073001c9ba8575001e00ec020803906c63d3a020c03702b60134235803b000e4dd42ba821d001e091c04d918900820142026c03b000e4dd42ba800f0cc600ac36b846b1d4e428c01b93df0e721cf424782471eb6118405b822117522c5201dd375001e0874003803b0cc6016c7a980770b761b5c75380370e721cf424781351dc500ee10e836306b600e401d8561000630ea01dc21d000e342c6238251057602e468d4029801e001c014802b007600e40a18363031e01347a9805b8b3a1664685404d801e063c01d836d02b604d401eceeb0e363bc201dc0290da6003c0038021031e009c1b6815b0076163469583e1049e06d424b83010282145a01dc021031e001c10e857508c63df438d87e6804f063c007802b000e4dd410e857508c63dfc2da801502660c6c0648f40802b063c003815b1dd21674250400f800e003c010800d08d616340b38097214600dc00d86e3002a009c014803b143628dc519846508221fe430a867110e620e4204403b800e006c26d870f0dc60084006836f012e00ec0d291eb140100ee8f589fc8053428c235858d06de1b5c33192651e4606f49548bdb07b6081ca5e82150436485c37982eb0611009e62681b0802b008400686d7012e001c33180150362294420d875303c2293200ac59b0dc61d3494391cb007628dc40e8a690cfa0662007c097000e294c00a8a29001e11ac2c68026801f294c00a8a29000e025c00780279472059c01e816c801f1b542c6853314062bd400a86d5001e29cc2c6800702da000451491f30a66280c0138671016e00a404b818f00933d749ef82668053163436a84570f2a0bdc0b940278f0e294a00ac00f14e61a0c09984650396280c3388377002a0034013858d26ea02c41218a6502da12e43278144804f003415b8357000e291c04b8a530b26058451c4015801e29cc0998a03000e025c529846b0b1a28e40b391ea801f001c523809714a6164c395800f1452119433892d311062ed400a90a307850056395836d26ea519435a80b8801f001c5298dc9148d001e00386b5001e4b9c00a8750801f003c00a8027001a00845298a0302b6054c1d186b0802b009c0078015002f056c0068021012e063c5298a030b32054c77685b7030e) (q (ReplayFast.packedGroup 6 0x341b581e9001e264c01c898a8027001400389968013001400389a2800b0024002800313ea0cbc04b8027146d001600580190026001400b801a800b006400680210016291c009839b05820b0c00c8005001a00840668007063601ec011816d005a0a7467f930f052e00cc38b80de80470e6c7f0802d06724c3a002c00d0042002c003937506e205b4523807109be0ccc002401380320034010801314e5006600c801314e2006400989ef0fea0064009800b149227bc50284ed14da29cc02387a70d8e299a00cc0970016006400d8a3d06d6201c9ba8671017a032c522401987360acc25d80a30261004e009800d004200d40b640138e5600dc39580090046004c04b80190073133c0a5872b04fa063c4a380a4803300d44f54013812e0024003832f0006165c4fa94a7012a277a004c0090cc213ac00580070072370c01d8013003615d450e80530ce20a540c782ab1e5d004e01c8021001a004c04b8599007e00f400c8832807f002400980390076025c010800d005216643648dc323d620cc50089f32972110498785b702f61a0201ecdc3012e47ac12c8a04807700e4009809723762074412864d1a1e27aa01cc00b148e004c04b80090cc2001c0b68653011a0a74539830f1452110498780df01cd004e004800b147a294c010800d00263134014c6f50dae1984003836b057602441c1845f00ae0b5a009ca530d92370c52a8013041a278a004c00914a600840148c4c806f001c055402f800e1d4411c4009805e196426c80970072002401f803d008200ec02289ff006e171c60740459b8613ac1f2823529ca2bac5e38cff0cb63332020c03d0016006a01ec03d007100fe0178097007200fc275803d025100260178097007200fc01e804509b200ec02082351b8613ac5e392370cb60e7c2c8800921c2065a01dc03b02d901162758128808308d48bd403f8e561cd4302803d858e00a201cc00d004200e40b6403b898203aa01cc097005e130426c80ea806f13044918235025900ce0318fb4804f0d64013402f89d60a9c2c78a17153e08d40e48a18804f1664013402989d634dc006402786620342005c02f006e00cc013800b0a46001c0b68a53134200a414e8a170cc20dcc0c780ff06f23ccc3388a0324760ffa01bc59d012d00ce0178021001a1b5c04b8565004e002c291803306d600dc1b9818f02b6536c7bf8139064500de0008a0106ea27aa019c02700160dcc2918033209600fc12f4033812e002c0138565031e0604797402f805e002a013c00b004e00be1b981190c0a00bc0108c5b001900be0ba8a72804f148c0038613002a15f486c82ab00160dcc04b8027100e04042b2815b024a0c8a013c0072986184c86c800d00f600844d080cd0b01005600394408017001c00a80ab002a001c4cb800b012e148c5288001053a294c2b280391f9100560058523004e00bc019803b02da008400680150aea1634a138a0102b603ea00ac0270a46002c0178033007605b404b8565000e00dc00a80270a46002c0178033007605b4010800d012e1594003899f1f92071c4038a0106b2403438d90268077025c00380010076059c1c7858d053a3f2c003861321b23d7201dc0070076268414e80371f9100ee04b80070042003401c8fc9038e0a74403800f23d6263201cc007006f184c86c8f5a80670054013802f0016025c2918007131e285450b829d000200842b28fc9001a0aac3099169100e436402489f10e360d64806402f812e164c426913b104e00a491c816c80531dd404b40278ea2005600580150a46025c2c985bb2055005601380150016280c5ea884500f623c2013c015030a27b200ac00b012e148c00385652052412c0d1400f808a263a005c00b012e003c3558821109a204c3ab872b002a1584011c0c70e56001c044858d00d5005600a88a513d9005690c8096801f002c00380328017002c52a802314a6001c4cb8015012e063c2ce800f1f1900561ce80148047002c52a85230e821d0c0118a530042003436b8027073a09d40c7815b024e2eea013c0070765008e52987430e82001c4cb9343052a08c400ac9f90d4a278a005c00b002a29cc0a58021001a251c1f74015812e148c00a80230e821cec0c781530226276c09385408047005404b818f02a6276c08d81471405005604b8593073a063c00780070399003e0038741055600ba005c4db012e164c2c2913b104e208c3c580970fba48e44f64007831e002c011808f002a025c00780070cc6428c941800d06da008401b801a8017008c0478015012e003c0038663005211ac1b78ea704a2006c01b85650016285450680010e9a164c50386830a9206e4977841927be0992005c0290046005404b800f001629440e884c10d06009a005c015012e001c01482510036003c011808f006e0f3c5008153001500de5298a1702da164c26d8651098221fa014c015001a00540108a53012e001c523800f142e213440e87bf1f5a27b2011c015012e003c003802900460944006802102da291c5298775142d008e0ad80228017008400a800b001e11ac2c7836f0dc6025c00384bb14a228542bb859300aa298c40e8655124a203c2fd80fd018100a600a8023029600a401090a3001900a600a8007148e294c539817504dd008e00380290b76001c00a80290186006c2c8800f0cc6008c36b846b06de) (ReplayFast.packedGroup 5 0x125c38c87510d0a027a005c001001600140128631001a001477581f102e23b02006c015000e0aac38d84810e3e10540f1845922d1002e00482e70002005400380050ea2009454f84810e3e10548b494d308b216340fc8f4901be21ec7b181a101b5000600580d300164d0c00680090dae0014277833b1096003c00086f501da2fcc798400f800a0044003800f1e624c24021400f80121b5c00387390e7a004c79880650e2e0bac2c68546801b003400280070cf500360058f27001613bc9a1400b800a001c0788ef1002e003c00690e30016187a00bc1df0ea1003e00288ff1de100360038aab053a313a005d3df07563b92004c005000e063c0058009001a003c14683711dc603c419d400f800a003c9d8802b001a00240c78007002e1d448a481072a49005e002802b0012002c0c78074801f002400583050009003600382ab000a063c0158847022a001401580090016063c0039149051a0dc47a984fd2762100a004c00b000a063c003815b001a003c0088009002e0aac309884718e2067485986f50e3613ec0b78f42802f00240068005001e0044a3c815b031e005c10f868518e20e740ce90ef05121bd437983550e32076c9a583ff204205da00bc007020e00240c784ef001a001400780110016063c1e493e920ca42cc9ba891700850026006800f02b6001c88b80090355003e0158004801b0014015812a8017002c3a88007000a0034a11806900fa056454094e1295a4434005818f002200ac00780170c821cdc963844e802f0194034811d084a11bc057828f117e3fda007c007000a0034a11806728f24bd4007802b29c20f1c0df8105150250f46b0818f0686087c1728349059a07f406b805d15f90036005800d0ea1004e00380a7213a198422d400d8026003c002800700564524083800c8027001c6b0818f0c2652bc9bc8661003a111409080df0541003e002818f000e0a341b8815b05623b8c17e80f110960aac9bc87b1026e007c10282770d0a036405a81b6801b001c6b0818f1e6638e43488179020a3b7a005c005031e00ac005816d041e050a005c0050056001c00580090131002e01080050056001c6b0818f1f1a12bc42e800b0d0e0cac3738244801700bc087803080130084003911701c100160048005000e267a004c005000e002401089a08013001c0028989000e00144cb8097001a002c004801309d60e6c007835d0261004e0038005132e025c2cc80091342002c4c982351b8620cc01491eb12a90036004800b0dea00140038997012226340a990888017001400580071329002604b8009000a001c00683250bad00360098009000a001c4d0898d0042))) (q (ReplayFast.packedGroup 4 0x119c86b873b0a59002e0068007000200241b58005001e06741559375031e088c112888f0026002c49683c880170004111800906d64dd4003800d111e003c0058661130a0aeca11846d00d2107c8af84e91229004e006814b00121b5c000836b001e0014008819d001619849ba8003000e06ec30781dd0f890036005800900020dac9ba86d723f6003c2ba8007000a06740c792a3001a1cec3a08d61024e1d9a007c009172a0002006c0070556002c000800906d64dd4001818f000a0cec12381bb0ac20e52005c009000219841b593750dae47ec15d80070af6117c16b80f7291209a44478383008d00060c7815b000e0004155800b001e1a1400680d500250036000800b002e00140078011001a0054003861300121b5c17d84810032163417586bb0e720524a6981d68033002c0028001001a005417d8481048e005c38b800f0022001c30980090dae163c05f81d710761ce43a083f30a8a006406782a080331d5444b4017800a003c00382ab0d0a156454f400f80121b5c00287510e4647ec0cf88d8801b0024002800702be2efc3d8400b8002002c00a80090dae0014008821d02861d448f98a9f0176120438f851105de0b9c7c185e91e921c04a188f8e80170004003800500160094006871b03d608248f980ba801b001c1558005153e) (q (ReplayFast.packedGroup 3 0xe9c3438013085215ec023800f02fe00568be814902ba0a2a009c00b000234dc0044011801a002449d8000801b0024000836b0dae003431e8723000a002c69b82db08be1ce415d90a7069208943248007033a0e6c0ea818f221a24b4054806c801b0004004836b0576002c69b839b031e435c865800d010600441c1874108ce1c5ca8c4011800200241b5800521ae52240058d37031e0aec36b8007153e422c00791b70a02048c008817f00de1052007c00900020dac44c84c904020702006c00100120daca44800b1a6e0aec36b818d02b20b2c07480e502fa0702005c00900020dac36b866123f6003c1c1800d0016) (ReplayFast.packedGroup 2 0x24000836b0576002c001879f0bde4a8c1a8858f05b6117c39d92bc8007002c0008005000e000c2c78060800f004400683a7001a001c2da8013001a0162003c00100120dac008800729120d24006800b057610a42bd80472506003c0bf86370029004e00080110692003400482bb06d6001c2de85bb2912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37632 : (runProg 6 (evenMask 217) (s37632,get4 s37632 0) p37632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h64 h78 h91 h96 h109 h112 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s37632 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z4822 u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R (R Z5488 u91 91) u112 112),Z1808,Z1808⟩,⟨Z2670,Z6740,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,Z5067,Z1172,Z1172⟩,⟨Z1982,Z5671,Z1982,Z1982⟩,⟨(R u117 Z2845 117),(R (R Z7081 u16 16) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z459,(R Z4314 u91 91),Z459,Z459⟩,⟨Z1347,(R Z5200 u109 109),Z1347,Z1347⟩,⟨Z2169,(R (R Z5783 u120 120) u124 124),Z2169,Z2169⟩,⟨Z3072,Z7365,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4712 u120 120) u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1560 32),(R Z5369 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2308,(R Z6294 u16 16),Z2308,Z2308⟩,⟨Z3452,(R Z7481 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7781 u64 64),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R Z4852 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z5525 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z6825 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4014 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1202 32),(R Z5096 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2016,(R Z5695 u124 124),Z2016,Z2016⟩,⟨(R u57 Z2920 57),(R Z7151 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4406 u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5232 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2188,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2188,Z2188⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7414 u16 16),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4765 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5394 u109 109) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u15 Z2410 15),Z6358,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3530,Z7567,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R Z7836 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,(R Z4870 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1900 117),(R Z5552 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),(R Z6940 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4130 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5140 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2044,(R (R Z5729 u109 109) u124 124),Z2044,Z2044⟩,⟨(R u121 Z2944 121),(R (R Z7198 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4555,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,(R Z5281 u120 120),Z1479,Z1479⟩,⟨Z2224,(R (R Z5851 u112 112) u124 124),Z2224,Z2224⟩,⟨Z3247,(R Z7439 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z913,(R (R Z4784 u78 78) u91 91),Z913,Z913⟩,⟨(R u65 Z1689 65),(R Z5421 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6517 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3577,Z7641,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R Z4889 u78 78),Z1129,Z1129⟩,⟨Z1959,(R Z5577 u120 120),Z1959,Z1959⟩,⟨(R u126 (R u117 Z2787 117) 126),(R Z7035 u64 64),(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨Z387,Z4230,Z387,Z387⟩,⟨Z1320,(R (R Z5169 u109 109) u124 124),Z1320,Z1320⟩,⟨(R u121 Z2117 121),(R (R Z5761 u109 109) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3001 57),(R Z7296 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4650 u112 112),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1511 32),(R (R Z5320 u91 91) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2243,Z6130,Z2243,Z2243⟩,⟨Z3353,(R Z7459 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z970,(R (R Z4804 u78 78) u91 91),Z970,Z970⟩,⟨Z1755,(R (R Z5460 u91 91) u120 120),Z1755,Z1755⟩,⟨Z2607,(R Z6658 u46 46),Z2607,Z2607⟩,⟨Z3635,(R Z7693 u46 46),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7732 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4839 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R (R Z5493 u91 91) u112 112),Z1816,Z1816⟩,⟨Z2677,(R Z6781 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3885,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,Z5074,Z1177,Z1177⟩,⟨Z1998,Z5675,Z1998,Z1998⟩,⟨Z2878,(R Z7094 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z466,(R (R Z4338 u91 91) u109 109),Z466,Z466⟩,⟨Z1364,(R Z5208 u91 91),Z1364,Z1364⟩,⟨Z2175,(R (R Z5792 u109 109) u120 120),Z2175,Z2175⟩,⟨(R Z3077 u64 64),(R Z7387 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z4752 u78 78),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨Z1564,(R Z5375 u112 112),Z1564,Z1564⟩,⟨(R Z2320 u46 46),(R Z6306 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3465,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7790 u64 64),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z4856 u78 78) u124 124),Z1077,Z1077⟩,⟨(R u68 Z1857 68),(R Z5534 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6872,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,(R (R Z4024 u78 78) u112 112),Z281,Z281⟩,⟨(R Z1229 u96 96),Z5106,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2022,(R Z5704 u120 120),Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z7171 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4486 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1453,Z5249,Z1453,Z1453⟩,⟨Z2198,(R (R Z5825 u109 109) u124 124),Z2198,Z2198⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7425 u16 16),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z882,(R Z4770 u78 78),Z882,Z882⟩,⟨(R u32 Z1607 32),(R (R Z5399 u112 112) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u15 Z2414 15),(R Z6398 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3540,(R Z7587 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R Z7847 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z4875 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1913 117),(R (R Z5559 u109 109) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4164 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1291,(R Z5150 u112 112),Z1291,Z1291⟩,⟨Z2053,(R (R Z5735 u112 112) u124 124),Z2053,Z2053⟩,⟨(R u57 Z2949 57),Z7217,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z595,Z4571,Z595,Z595⟩,⟨Z1487,(R (R Z5289 u109 109) u124 124),Z1487,Z1487⟩,⟨Z2230,(R (R Z5863 u120 120) u124 124),Z2230,Z2230⟩,⟨(R Z3259 u125 125),(R (R Z7443 u16 16) u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z917,(R Z4789 u78 78),Z917,Z917⟩,⟨(R u65 Z1703 65),(R Z5425 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6529 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3593,Z7655,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R Z4894 u78 78) u120 120),Z1151,Z1151⟩,⟨Z1965,(R Z5585 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2807 53),(R Z7053 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4254 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5174 u112 112) u120 120),Z1328,Z1328⟩,⟨(R Z2131 u109 109),(R Z5767 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3011 57),(R Z7302 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,(R (R Z4664 u112 112) u124 124),Z669,Z669⟩,⟨Z1531,Z5331,Z1531,Z1531⟩,⟨Z2259,(R Z6174 u16 16),Z2259,Z2259⟩,⟨Z3372,(R Z7466 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4808 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1763,(R (R Z5466 u91 91) u112 112),Z1763,Z1763⟩,⟨Z2611,(R Z6674 u46 46),Z2611,Z2611⟩,⟨Z3644,Z7699,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R Z7747 u64 64),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z4843 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6785 u16 16),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z248,(R Z3984 u78 78),Z248,Z248⟩,⟨Z1181,(R Z5084 u120 120),Z1181,Z1181⟩,⟨Z2005,(R (R Z5680 u109 109) u112 112),Z2005,Z2005⟩,⟨(R Z2884 u64 64),(R Z7117 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4354 u91 91) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1398,(R Z5217 u91 91),Z1398,Z1398⟩,⟨Z2180,(R (R Z5799 u112 112) u124 124),Z2180,Z2180⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7400 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z4757 u78 78),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1568,Z5381,Z1568,Z1568⟩,⟨Z2401,(R Z6318 u16 16),Z2401,Z2401⟩,⟨Z3491,Z7502,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,Z7806,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z4861 u78 78) u112 112),Z1093,Z1093⟩,⟨(R u68 Z1863 68),(R Z5543 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2734 53),Z6912,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z317,(R (R Z4036 u78 78) u120 120),Z317,Z317⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5111 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2026,(R Z5714 u124 124),Z2026,Z2026⟩,⟨(R u121 Z2932 121),(R Z7189 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4515,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,(R Z5265 u124 124),Z1470,Z1470⟩,⟨Z2212,(R (R Z5836 u109 109) u124 124),Z2212,Z2212⟩,⟨(R Z3234 u64 64),(R (R Z7430 u16 16) u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z890,(R Z4775 u78 78),Z890,Z890⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5405 u124 124),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u15 Z2419 15),Z6449,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3564,(R Z7626 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R Z7852 u64 64),(R u4 Z157 4)⟩,⟨Z1120,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1120,Z1120⟩,⟨(R Z1945 u46 46),(R (R Z5563 u109 109) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),Z7004,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4186,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,Z5156,Z1302,Z1302⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5743 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2956 57),Z7260,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z609,(R Z4594 u112 112),Z609,Z609⟩,⟨(R Z1498 u125 125),(R (R Z5307 u120 120) u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2235,(R Z5970 u16 16),Z2235,Z2235⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z7449 u16 16) u46 46),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z941,(R Z4793 u78 78),Z941,Z941⟩,⟨Z1734,(R Z5444 u91 91),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6562,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3613,Z7676,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R (R Z4900 u78 78) u120 120),Z1160,Z1160⟩,⟨Z1970,(R Z5659 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R Z7072 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4282 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,(R Z5179 u120 120),Z1335,Z1335⟩,⟨Z2145,(R (R Z5771 u112 112) u124 124),Z2145,Z2145⟩,⟨(R u57 Z3015 57),(R (R Z7306 u16 16) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4690,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5339,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2270,Z6222,Z2270,Z2270⟩,⟨Z3378,(R (R Z7473 u16 16) u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z987 4),(R Z4814 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,(R Z5472 u91 91),Z1787,Z1787⟩,⟨Z2635,(R Z6686 u64 64),Z2635,Z2635⟩,⟨Z3674,Z7703,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7759 u46 46),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R Z4848 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z5521,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6790 u16 16),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z254,(R Z3994 u78 78),Z254,Z254⟩,⟨(R u32 Z1187 32),(R Z5090 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2011,(R (R Z5690 u112 112) u124 124),Z2011,Z2011⟩,⟨(R u57 Z2916 57),(R Z7127 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,Z4374,Z493,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),Z5226,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2184,(R (R Z5811 u120 120) u124 124),Z2184,Z2184⟩,⟨(R u126 Z3199 126),(R Z7409 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4761 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1572 15),(R Z5387 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2405 15),(R (R Z6334 u16 16) u46 46),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3501,(R Z7518 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R Z7831 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,(R (R Z4865 u78 78) u124 124),Z1102,Z1102⟩,⟨(R u53 Z1879 53),(R Z5547 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),(R Z6934 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,(R Z4046 u78 78),Z330,Z330⟩,⟨(R u57 Z1248 57),(R Z5131 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,(R Z5721 u120 120),Z2030,Z2030⟩,⟨(R u121 Z2937 121),(R Z7193 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4526 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,Z5271,Z1474,Z1474⟩,⟨Z2220,(R (R Z5843 u112 112) u120 120),Z2220,Z2220⟩,⟨Z3243,(R Z7434 u16 16),Z3243,Z3243⟩⟩,⟨⟨Z901,(R Z4779 u78 78),Z901,Z901⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5412 u120 120) u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z6493,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3570,Z7635,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3831,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z4884 u78 78) u112 112),Z1125,Z1125⟩,⟨Z1952,(R (R Z5568 u112 112) u120 120),Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R Z7026 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4209,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1315,(R Z5161 u120 120),Z1315,Z1315⟩,⟨(R u57 Z2089 57),(R Z5754 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2980 121),(R Z7287 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4626 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1502 32),(R Z5316 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2239,(R Z6042 u16 16),Z2239,Z2239⟩,⟨Z3339,(R Z7455 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z966,(R Z4798 u78 78),Z966,Z966⟩,⟨Z1743,(R Z5448 u91 91),Z1743,Z1743⟩,⟨Z2581,Z6630,Z2581,Z2581⟩,⟨Z3617,(R Z7687 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3866,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1165,Z5063,Z1165,Z1165⟩,⟨Z1974,(R Z5665 u112 112),Z1974,Z1974⟩,⟨(R u53 Z2821 53),(R Z7077 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z436,(R Z4298 u120 120),Z436,Z436⟩,⟨Z1339,(R (R Z5187 u120 120) u124 124),Z1339,Z1339⟩,⟨(R Z2161 u46 46),(R Z5776 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3060,(R Z7349 u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z720 15),(R Z4698 u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5356 u112 112),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6234 u16 16),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3417,(R Z7477 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R (R Z5482 u91 91) u109 109),Z1799,Z1799⟩,⟨Z2665,(R Z6710 u64 64),Z2665,Z2665⟩,⟨Z3684,Z7718,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R Z7728 u46 46),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R (R Z4823 u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R (R Z5489 u91 91) u112 112),Z1813,Z1813⟩,⟨Z2671,(R Z6749 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1174,Z5068,Z1174,Z1174⟩,⟨Z1984,(R Z5672 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z7084,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z461,(R Z4322 u91 91),Z461,Z461⟩,⟨Z1349,(R Z5201 u112 112),Z1349,Z1349⟩,⟨Z2171,(R Z5785 u120 120),Z2171,Z2171⟩,⟨(R Z3073 u64 64),Z7367,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4718 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5370 u124 124),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R Z2316 u46 46),(R Z6298 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3456,(R (R Z7482 u16 16) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7782,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4853 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5527,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6827,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z277,(R (R Z4018 u78 78) u109 109),Z277,Z277⟩,⟨Z1205,(R (R Z5098 u91 91) u120 120),Z1205,Z1205⟩,⟨Z2018,(R Z5698 u120 120),Z2018,Z2018⟩,⟨(R u57 Z2921 57),(R Z7157 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4410 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5234,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2189,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2189,Z2189⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7422 u16 16) u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4767 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5396 u109 109),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u15 Z2411 15),Z6362,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3531,Z7576,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R Z7838 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R Z4871 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1903 117),Z5553,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),(R Z6941 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4134,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z5142,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2046,(R Z5731 u109 109),Z2046,Z2046⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7199 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4558 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,(R Z5282 u124 124),Z1481,Z1481⟩,⟨Z2225,(R Z5853 u120 120),Z2225,Z2225⟩,⟨Z3256,(R (R Z7440 u16 16) u46 46),Z3256,Z3256⟩⟩,⟨⟨Z914,(R Z4785 u78 78),Z914,Z914⟩,⟨(R u65 Z1692 65),(R Z5422 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6518 u46 46),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3585,(R Z7642 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R (R Z4890 u78 78) u120 120),Z1134,Z1134⟩,⟨Z1961,(R Z5578 u124 124),Z1961,Z1961⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z7036 u64 64),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4238 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5171 u109 109),Z1322,Z1322⟩,⟨(R u121 Z2119 121),(R Z5762 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3002 57),(R Z7297 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z657,(R Z4654 u112 112),Z657,Z657⟩,⟨(R u32 Z1512 32),(R (R Z5323 u91 91) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2245,(R Z6154 u46 46),Z2245,Z2245⟩,⟨Z3355,(R (R Z7460 u16 16) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1760,(R (R Z5461 u91 91) u124 124),Z1760,Z1760⟩,⟨Z2608,Z6662,Z2608,Z2608⟩,⟨Z3639,Z7694,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,Z7735,(R u1 Z15 1)⟩,⟨Z1018,(R Z4840 u78 78),Z1018,Z1018⟩,⟨Z1818,(R (R Z5495 u91 91) u120 120),Z1818,Z1818⟩,⟨Z2678,(R Z6782 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,Z5078,Z1178,Z1178⟩,⟨Z2001,(R Z5676 u120 120),Z2001,Z2001⟩,⟨(R Z2880 u64 64),Z7107,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z469,(R (R Z4340 u91 91) u109 109),Z469,Z469⟩,⟨Z1366,(R Z5213 u91 91),Z1366,Z1366⟩,⟨Z2176,(R (R Z5793 u109 109) u124 124),Z2176,Z2176⟩,⟨(R Z3078 u64 64),(R Z7391 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4753 u78 78) u91 91),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1565 15),Z5376,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2321,(R Z6307 u16 16),Z2321,Z2321⟩,⟨Z3467,(R Z7486 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,(R Z7795 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z4858 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1859 68),(R Z5535 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6883 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4026 u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5107 u109 109),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2023,(R Z5709 u109 109),Z2023,Z2023⟩,⟨(R u57 Z2928 57),(R Z7173 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4490,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1455,(R Z5251 u112 112),Z1455,Z1455⟩,⟨Z2199,(R (R Z5828 u109 109) u120 120),Z2199,Z2199⟩,⟨Z3211,(R Z7426 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z885,(R Z4772 u78 78),Z885,Z885⟩,⟨(R u32 Z1608 32),(R (R Z5400 u112 112) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2415,Z6402,Z2415,Z2415⟩,⟨Z3543,Z7588,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R Z7848 u64 64),(R u4 Z152 4)⟩,⟨Z1117,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1117,Z1117⟩,⟨(R Z1919 u109 109),(R Z5560 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6970 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z361 68),Z4166,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,Z5151,Z1296,Z1296⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5737 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2950 57),Z7220,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,(R Z4574 u120 120),Z599,Z599⟩,⟨(R Z1495 u125 125),(R Z5292 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2232,(R Z5865 u120 120),Z2232,Z2232⟩,⟨(R Z3260 u125 125),(R Z7444 u16 16),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z935,(R Z4790 u78 78),Z935,Z935⟩,⟨Z1706,(R (R Z5427 u91 91) u120 120),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3594,(R Z7656 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R (R Z4895 u78 78) u124 124),Z1153,Z1153⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R Z7068 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4258,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,(R (R Z5175 u112 112) u124 124),Z1329,Z1329⟩,⟨Z2136,(R Z5768 u112 112),Z2136,Z2136⟩,⟨(R u57 Z3012 57),(R (R Z7303 u16 16) u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4674,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u126 Z1533 126),(R Z5332 u109 109),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2261,Z6206,Z2261,Z2261⟩,⟨Z3373,(R (R Z7467 u16 16) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1764,(R Z5467 u91 91),Z1764,Z1764⟩,⟨Z2613,Z6678,Z2613,Z2613⟩,⟨Z3645,Z7700,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7754,(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z4844 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6787 u16 16),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z249,(R Z3988 u78 78),Z249,Z249⟩,⟨Z1182,(R Z5085 u124 124),Z1182,Z1182⟩,⟨Z2007,(R (R Z5683 u109 109) u120 120),Z2007,Z2007⟩,⟨(R Z2885 u64 64),Z7118,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4356 u91 91) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1401 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2181,(R Z5801 u112 112),Z2181,Z2181⟩,⟨(R u126 Z3196 126),(R Z7401 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4758 u78 78),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u15 Z1569 15),(R Z5382 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2402,(R Z6322 u16 16),Z2402,Z2402⟩,⟨Z3493,Z7510,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3764,(R Z7817 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R Z4862 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1864 68),(R Z5544 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),(R Z6917 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z323,(R (R Z4038 u78 78) u124 124),Z323,Z323⟩,⟨Z1235,Z5128,Z1235,Z1235⟩,⟨Z2027,(R Z5718 u112 112),Z2027,Z2027⟩,⟨(R u121 Z2933 121),(R Z7190 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4518,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z5268,Z1471,Z1471⟩,⟨Z2216,(R Z5838 u112 112),Z2216,Z2216⟩,⟨(R Z3235 u64 64),(R Z7431 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z895,(R (R Z4776 u78 78) u109 109),Z895,Z895⟩,⟨(R (R u32 Z1628 32) u64 64),Z5407,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u15 Z2420 15),(R Z6478 u46 46),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3566,(R Z7631 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1122,Z1122⟩,⟨(R Z1948 u46 46),(R Z5565 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2757 53),(R Z7008 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4190,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R Z5157 u109 109),Z1305,Z1305⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5744 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2977 121) 126),(R Z7264 u64 64),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4606 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1499 u125 125),(R Z5309 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨Z3323,(R Z7450 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z950,(R Z4794 u78 78),Z950,Z950⟩,⟨Z1735,(R Z5445 u91 91),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3614,(R Z7681 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z175,Z3862,Z175,Z175⟩,⟨Z1161,(R (R Z4902 u78 78) u124 124),Z1161,Z1161⟩,⟨Z1971,(R Z5660 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2818 53),(R Z7073 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4284 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R Z5180 u124 124),Z1336,Z1336⟩,⟨Z2151,(R Z5773 u112 112),Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z7334,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4692,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨Z2272,Z6226,Z2272,Z2272⟩,⟨Z3382,(R Z7474 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z989 4),(R Z4815 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,(R (R Z5477 u91 91) u120 120),Z1790,Z1790⟩,⟨Z2658,(R Z6690 u46 46),Z2658,Z2658⟩,⟨Z3675,(R Z7704 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R (R Z7765 u46 46) u64 64),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),(R Z4849 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),Z5522,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6791 u16 16),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z264,(R Z3996 u78 78),Z264,Z264⟩,⟨(R u32 Z1191 32),(R Z5092 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2012,(R Z5692 u112 112),Z2012,Z2012⟩,⟨(R u57 Z2917 57),(R Z7133 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4382,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5227 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2185,(R Z5815 u124 124),Z2185,Z2185⟩,⟨(R u126 Z3200 126),(R (R Z7410 u16 16) u64 64),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4762 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1573 15),(R (R Z5390 u109 109) u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2406,(R Z6338 u16 16),Z2406,Z2406⟩,⟨Z3505,Z7520,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R Z7833 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R Z4867 u78 78),Z1103,Z1103⟩,⟨(R u53 Z1885 53),(R Z5548 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z6935 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4047 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),Z5132,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2032,(R Z5722 u124 124),Z2032,Z2032⟩,⟨(R u121 Z2938 121),(R Z7194 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4538 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,(R Z5273 u120 120),Z1475,Z1475⟩,⟨Z2221,(R (R Z5844 u112 112) u124 124),Z2221,Z2221⟩,⟨Z3244,(R Z7435 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z903,(R (R Z4780 u78 78) u120 120),Z903,Z903⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5414 u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),Z6494,(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3572,Z7638,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3832,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1126,Z1126⟩,⟨Z1954,(R (R Z5569 u112 112) u124 124),Z1954,Z1954⟩,⟨(R u126 (R u117 Z2784 117) 126),(R Z7030 u64 64),(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨(R u68 Z378 68),Z4211,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R (R Z5165 u109 109) u112 112),Z1316,Z1316⟩,⟨(R u57 Z2095 57),Z5755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R (R Z7289 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4634 u109 109) u120 120),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1503 32),(R Z5317 u91 91),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2240,(R Z6110 u16 16),Z2240,Z2240⟩,⟨Z3341,(R Z7456 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4799 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1744,(R (R Z5450 u91 91) u120 120),Z1744,Z1744⟩,⟨Z2582,Z6634,Z2582,Z2582⟩,⟨Z3619,Z7688,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3868,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1166,Z5064,Z1166,Z1166⟩,⟨Z1975,Z5666,Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R (R Z7078 u16 16) u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z440,(R Z4302 u124 124),Z440,Z440⟩,⟨Z1340,(R Z5189 u120 120),Z1340,Z1340⟩,⟨Z2163,Z5778,Z2163,Z2163⟩,⟨Z3066,Z7350,Z3066,Z3066⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4709 u120 120) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 Z1557 32),(R Z5359 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2292 u124 124),(R Z6277 u46 46),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3418,(R (R Z7478 u16 16) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4819 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1802,Z1802⟩,⟨Z2666,(R Z6716 u16 16),Z2666,Z2666⟩,⟨Z3688,(R Z7722 u64 64),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R (R Z7729 u46 46) u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z4825 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1814,Z1814⟩,⟨Z2672,(R Z6764 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1175,(R Z5070 u124 124),Z1175,Z1175⟩,⟨Z1986,(R Z5673 u112 112),Z1986,Z1986⟩,⟨(R u117 Z2847 117),Z7085,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z462,(R Z4330 u91 91),Z462,Z462⟩,⟨Z1358,(R Z5204 u120 120),Z1358,Z1358⟩,⟨Z2173,(R Z5787 u124 124),Z2173,Z2173⟩,⟨(R Z3074 u64 64),Z7383,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4726 u124 124),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u32 Z1562 32),Z5373,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2318 u46 46),(R Z6302 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3458,(R (R Z7483 u16 16) u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7785,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z4854 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z5528 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6831,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4020 u78 78) u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1209,Z5103,Z1209,Z1209⟩,⟨Z2020,(R Z5699 u124 124),Z2020,Z2020⟩,⟨(R u57 Z2922 57),(R Z7163 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4418,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1447,Z5247,Z1447,Z1447⟩,⟨Z2194,(R (R Z5822 u109 109) u112 112),Z2194,Z2194⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7423 u16 16),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z864,(R Z4768 u78 78),Z864,Z864⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5397 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2412,(R Z6386 u46 46),Z2412,Z2412⟩,⟨Z3536,Z7578,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R (R Z7839 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R (R Z4872 u78 78) u120 120),Z1113,Z1113⟩,⟨(R u117 Z1907 117),(R Z5555 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),(R (R Z6942 u16 16) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4150,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),Z5148,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2047,(R Z5732 u112 112),Z2047,Z2047⟩,⟨Z2946,(R Z7200 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),(R Z4564 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R (R Z5285 u109 109) u112 112),Z1484,Z1484⟩,⟨Z2226,(R Z5854 u124 124),Z2226,Z2226⟩,⟨Z3257,(R Z7441 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z915,(R Z4787 u78 78),Z915,Z915⟩,⟨(R u65 Z1698 65),(R (R Z5423 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6519 u46 46),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3589,Z7643,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z4891 u78 78) u124 124),Z1135,Z1135⟩,⟨Z1963,(R (R Z5581 u120 120) u124 124),Z1963,Z1963⟩,⟨(R u117 Z2789 117),(R Z7038 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4242 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,(R Z5172 u112 112),Z1325,Z1325⟩,⟨(R u121 Z2123 121),(R (R Z5764 u109 109) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3003 57),(R Z7298 u16 16),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z658,(R (R Z4658 u112 112) u120 120),Z658,Z658⟩,⟨(R u32 Z1514 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2248,Z6162,Z2248,Z2248⟩,⟨Z3357,(R Z7462 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z5464 u91 91),Z1761,Z1761⟩,⟨Z2609,Z6666,Z2609,Z2609⟩,⟨Z3641,Z7695,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7736,(R u1 Z18 1)⟩,⟨Z1023,(R (R Z4841 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,(R Z6783 u16 16),Z2683,Z2683⟩⟩,⟨⟨Z225,(R Z3980 u78 78),Z225,Z225⟩,⟨Z1179,(R Z5080 u109 109),Z1179,Z1179⟩,⟨Z2003,(R Z5677 u124 124),Z2003,Z2003⟩,⟨(R Z2881 u64 64),Z7108,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z476,(R (R Z4342 u91 91) u112 112),Z476,Z476⟩,⟨Z1394,(R (R Z5214 u91 91) u109 109),Z1394,Z1394⟩,⟨Z2177,(R Z5795 u109 109),Z2177,Z2177⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7392 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4754 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1566,(R Z5378 u120 120),Z1566,Z1566⟩,⟨(R u126 Z2391 126),(R Z6310 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,(R (R Z7487 u16 16) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,(R Z7796 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z4859 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1860 68),(R Z5538 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z6886 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,(R Z4028 u78 78),Z304,Z304⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5108 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2024,(R Z5710 u112 112),Z2024,Z2024⟩,⟨(R u57 Z2929 57),Z7183,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4498 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1464,(R Z5255 u124 124),Z1464,Z1464⟩,⟨Z2207,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2207,Z2207⟩,⟨(R Z3232 u64 64),(R Z7428 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z887,(R Z4773 u78 78),Z887,Z887⟩,⟨(R u32 Z1611 32),(R Z5402 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2416 15),Z6442,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3550,(R Z7604 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R (R Z7850 u46 46) u64 64),(R u4 Z154 4)⟩,⟨Z1118,(R (R Z4877 u78 78) u109 109),Z1118,Z1118⟩,⟨Z1924,(R Z5561 u109 109),Z1924,Z1924⟩,⟨Z2753,Z6976,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R Z4174 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R Z5153 u120 120),Z1299,Z1299⟩,⟨(R Z2079 u120 120),(R Z5739 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2954 57),Z7238,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4578 u124 124),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R Z1496 u125 125),(R (R Z5294 u112 112) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2233,(R (R Z5870 u120 120) u124 124),Z2233,Z2233⟩,⟨(R Z3261 u125 125),(R Z7447 u16 16),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z938,(R (R Z4791 u78 78) u109 109),Z938,Z938⟩,⟨Z1712,(R (R Z5428 u91 91) u124 124),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6531 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3595,(R Z7659 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,(R Z4897 u78 78),Z1157,Z1157⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨(R u53 Z2809 53),(R Z7070 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4266,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,(R Z5177 u112 112),Z1330,Z1330⟩,⟨Z2138,(R Z5769 u112 112),Z2138,Z2138⟩,⟨(R u57 Z3013 57),(R Z7304 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4678 u120 120),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5333 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2264,Z6214,Z2264,Z2264⟩,⟨Z3375,(R Z7468 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R Z5469 u91 91) u120 120),Z1765,Z1765⟩,⟨Z2623,Z6682,Z2623,Z2623⟩,⟨Z3671,(R Z7701 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,Z7756,(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),(R (R Z4845 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R (R Z5505 u91 91) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u120 120),(R Z6788 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z250,(R (R Z3990 u78 78) u91 91),Z250,Z250⟩,⟨(R u32 Z1184 32),Z5087,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2008,(R Z5687 u112 112),Z2008,Z2008⟩,⟨(R u57 Z2914 57),(R Z7124 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4358 u91 91) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1407 32),(R (R Z5219 u91 91) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2182,(R Z5807 u120 120),Z2182,Z2182⟩,⟨(R u126 Z3197 126),(R Z7403 u16 16),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4759 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u15 Z1570 15),(R Z5383 u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2403,(R Z6326 u16 16),Z2403,Z2403⟩,⟨Z3495,Z7512,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,Z7821,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R Z4863 u78 78),Z1100,Z1100⟩,⟨Z1871,Z5545,Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z6927,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4040 u78 78) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1239 57),Z5129,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2028,Z5719,Z2028,Z2028⟩,⟨(R u121 Z2934 121),(R Z7191 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4520,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,(R Z5269 u109 109),Z1472,Z1472⟩,⟨Z2217,(R (R Z5839 u112 112) u120 120),Z2217,Z2217⟩,⟨Z3237,(R Z7432 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z897,(R (R Z4777 u78 78) u112 112),Z897,Z897⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5408 u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u15 Z2421 15),Z6486,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3568,Z7633,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R (R Z4882 u78 78) u109 109),Z1123,Z1123⟩,⟨(R Z1949 u46 46),(R Z5566 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),Z7019,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4194 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R Z5158 u112 112),Z1310,Z1310⟩,⟨Z2083,(R (R Z5747 u120 120) u124 124),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2978 121) 126),Z7278,(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩⟩,⟨⟨Z618,(R Z4610 u124 124),Z618,Z618⟩,⟨Z1500,(R Z5311 u124 124),Z1500,Z1500⟩,⟨Z2237,(R Z6014 u46 46),Z2237,Z2237⟩,⟨Z3331,(R Z7451 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z956,(R (R Z4795 u78 78) u120 120),Z956,Z956⟩,⟨Z1736,(R (R Z5446 u91 91) u109 109),Z1736,Z1736⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3615,(R Z7682 u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3863,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,Z5057,Z1163,Z1163⟩,⟨Z1972,Z5663,Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R Z7074 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4288 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5182,Z1337,Z1337⟩,⟨(R Z2157 u46 46),Z5774,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7339 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4694 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1554 32),Z5354,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6230 u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3413,(R (R Z7475 u16 16) u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z990 4),(R Z4816 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1796,(R (R Z5478 u91 91) u124 124),Z1796,Z1796⟩,⟨Z2660,(R Z6694 u46 46),Z2660,Z2660⟩,⟨Z3677,(R Z7708 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7768 u64 64),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z4850 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z5523,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z270,(R Z4006 u78 78),Z270,Z270⟩,⟨(R u32 Z1197 32),(R (R Z5094 u91 91) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,Z5693,Z2013,Z2013⟩,⟨(R u57 Z2918 57),Z7134,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,Z4386,Z517,Z517⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5228 u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2186,(R (R Z5817 u109 109) u112 112),Z2186,Z2186⟩,⟨(R u126 Z3203 126),(R Z7411 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4763 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,(R Z5391 u109 109),Z1594,Z1594⟩,⟨(R u15 Z2408 15),(R Z6342 u16 16),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3527,(R Z7521 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,Z7834,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,(R (R Z4868 u78 78) u109 109),Z1104,Z1104⟩,⟨(R u53 Z1888 53),Z5550,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),(R Z6936 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4122,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),(R Z5134 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,(R (R Z5725 u109 109) u112 112),Z2033,Z2033⟩,⟨(R u121 Z2942 121),(R Z7196 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4540 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,(R Z5274 u124 124),Z1476,Z1476⟩,⟨Z2222,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2222,Z2222⟩,⟨Z3245,(R Z7436 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z908,(R (R Z4781 u78 78) u124 124),Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5416 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z6502,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3574,(R Z7639 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1127,Z1127⟩,⟨Z1955,(R Z5571 u112 112),Z1955,Z1955⟩,⟨(R u117 Z2785 117),(R Z7031 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4214,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R Z5166 u109 109),Z1317,Z1317⟩,⟨(R u57 Z2100 57),(R Z5757 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2982 121),(R Z7292 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4636 u109 109) u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1506,(R Z5318 u91 91),Z1506,Z1506⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨Z3351,(R (R Z7457 u16 16) u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4802 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1746,(R (R Z5456 u91 91) u109 109),Z1746,Z1746⟩,⟨Z2585,Z6642,Z2585,Z2585⟩,⟨Z3620,Z7689,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3875,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,(R Z5065 u109 109),Z1167,Z1167⟩,⟨Z1976,(R Z5668 u120 120),Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R Z7079 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z447,(R Z4304 u124 124),Z447,Z447⟩,⟨Z1344,(R Z5193 u91 91),Z1344,Z1344⟩,⟨Z2164,(R Z5779 u120 120),Z2164,Z2164⟩,⟨Z3067,(R Z7352 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4710 u120 120) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1558 32),(R Z5360 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6278 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3422,(R (R Z7479 u16 16) u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4820 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1803,Z1803⟩,⟨Z2667,(R Z6733 u16 16),Z2667,Z2667⟩,⟨Z3689,(R Z7723 u46 46),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R Z7731 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z4838 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1815,Z1815⟩,⟨Z2675,(R Z6779 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,Z5072,Z1176,Z1176⟩,⟨Z1995,Z5674,Z1995,Z1995⟩,⟨(R u117 Z2848 117),(R Z7091 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z464,(R Z4334 u91 91),Z464,Z464⟩,⟨Z1363,(R Z5205 u124 124),Z1363,Z1363⟩,⟨Z2174,(R (R Z5789 u109 109) u112 112),Z2174,Z2174⟩,⟨(R Z3075 u64 64),Z7385,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4751 u78 78),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5374 u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R Z2319 u46 46),(R Z6305 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3462,(R (R Z7484 u16 16) u46 46),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R Z7787 u46 46),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z4855 u78 78) u120 120),Z1076,Z1076⟩,⟨(R u68 Z1854 68),Z5532,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),(R Z6835 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4022 u78 78) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1211,Z5105,Z1211,Z1211⟩,⟨Z2021,(R (R Z5702 u120 120) u124 124),Z2021,Z2021⟩,⟨(R u57 Z2926 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4482 u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1450,Z5248,Z1450,Z1450⟩,⟨Z2196,(R (R Z5824 u109 109) u120 120),Z2196,Z2196⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7424 u16 16),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z873,(R (R Z4769 u78 78) u91 91),Z873,Z873⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5398 u112 112),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2413,Z6394,Z2413,Z2413⟩,⟨Z3539,Z7586,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R Z7842 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R Z4873 u78 78) u124 124),Z1114,Z1114⟩,⟨(R u117 Z1909 117),(R Z5556 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),(R Z6943 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4151,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z5149 u109 109),Z1288,Z1288⟩,⟨Z2050,(R (R Z5734 u112 112) u120 120),Z2050,Z2050⟩,⟨(R u57 Z2948 57),(R (R Z7201 u16 16) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4566,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R (R Z5288 u109 109) u120 120),Z1485,Z1485⟩,⟨Z2228,(R Z5859 u120 120),Z2228,Z2228⟩,⟨(R Z3258 u125 125),(R Z7442 u16 16),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z916,(R Z4788 u78 78),Z916,Z916⟩,⟨(R u65 Z1700 65),(R (R Z5424 u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6526,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3591,Z7650,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z4893 u78 78),Z1137,Z1137⟩,⟨Z1964,(R Z5583 u120 120),Z1964,Z1964⟩,⟨Z2806,(R Z7052 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),Z4250,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,(R Z5173 u112 112),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R (R Z5765 u109 109) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),(R Z7301 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z660,(R (R Z4662 u112 112) u124 124),Z660,Z660⟩,⟨Z1517,(R Z5326 u91 91),Z1517,Z1517⟩,⟨Z2254,(R Z6166 u64 64),Z2254,Z2254⟩,⟨Z3359,(R (R Z7464 u16 16) u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4807 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1762,(R (R Z5465 u91 91) u109 109),Z1762,Z1762⟩,⟨Z2610,(R Z6670 u64 64),Z2610,Z2610⟩,⟨Z3642,(R Z7696 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7744 u46 46),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z4842 u78 78) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R (R Z5499 u91 91) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2696,(R Z6784 u16 16),Z2696,Z2696⟩⟩,⟨⟨Z228,(R Z3982 u78 78),Z228,Z228⟩,⟨Z1180,(R Z5081 u112 112),Z1180,Z1180⟩,⟨Z2004,Z5679,Z2004,Z2004⟩,⟨(R Z2883 u64 64),(R Z7114 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z482,(R Z4346 u91 91),Z482,Z482⟩,⟨(R u32 Z1395 32),(R (R Z5215 u91 91) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2178,(R (R Z5798 u112 112) u120 120),Z2178,Z2178⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7396 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z4756 u78 78),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u15 Z1567 15),(R Z5379 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6314 u16 16),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3489,(R (R Z7488 u16 16) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,Z7801,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z4860 u78 78) u109 109),Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z5542,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R Z6902 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z311,(R (R Z4034 u78 78) u120 120),Z311,Z311⟩,⟨(R (R Z1233 u96 96) u120 120),Z5109,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2025,(R Z5713 u120 120),Z2025,Z2025⟩,⟨(R u121 Z2930 121),(R Z7184 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4502 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R Z5261 u112 112),Z1469,Z1469⟩,⟨Z2210,(R (R Z5834 u109 109) u120 120),Z2210,Z2210⟩,⟨(R Z3233 u64 64),(R Z7429 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z888,(R Z4774 u78 78),Z888,Z888⟩,⟨(R u32 Z1617 32),Z5403,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u15 Z2417 15),(R Z6446 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3563,(R Z7617 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,(R (R Z7851 u46 46) u64 64),(R u4 Z156 4)⟩,⟨Z1119,(R (R Z4878 u78 78) u109 109),Z1119,Z1119⟩,⟨Z1937,(R (R Z5562 u109 109) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R Z6991 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4178 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R Z5154 u124 124),Z1300,Z1300⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5740 u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),Z7248,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z603 15),Z4586,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R Z1497 u125 125),(R (R Z5295 u112 112) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2234,(R Z5895 u16 16),Z2234,Z2234⟩,⟨(R Z3263 u125 125),(R Z7448 u16 16),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z940,(R (R Z4792 u78 78) u112 112),Z940,Z940⟩,⟨Z1729,(R Z5430 u91 91),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6554 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3596,(R Z7672 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1158,Z1158⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨(R u53 Z2810 53),(R Z7071 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4274,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,Z5178,Z1331,Z1331⟩,⟨Z2140,(R (R Z5770 u112 112) u120 120),Z2140,Z2140⟩,⟨(R u57 Z3014 57),(R Z7305 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4682 u124 124),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5337 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2266,(R Z6218 u46 46),Z2266,Z2266⟩,⟨Z3376,(R Z7472 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4812 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R (R Z5470 u91 91) u124 124),Z1782,Z1782⟩,⟨Z2634,(R Z6685 u64 64),Z2634,Z2634⟩,⟨Z3672,Z7702,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,Z7757,(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R Z4846 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2716 u124 124),(R (R Z6789 u16 16) u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z251,(R (R Z3992 u78 78) u91 91),Z251,Z251⟩,⟨Z1186,(R Z5088 u91 91),Z1186,Z1186⟩,⟨Z2010,(R (R Z5689 u112 112) u120 120),Z2010,Z2010⟩,⟨(R u57 Z2915 57),Z7126,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4366 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1418,Z5225,Z1418,Z1418⟩,⟨Z2183,(R Z5808 u124 124),Z2183,Z2183⟩,⟨(R u126 Z3198 126),(R Z7405 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4760 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,(R Z5386 u120 120),Z1571,Z1571⟩,⟨Z2404,(R Z6330 u16 16),Z2404,Z2404⟩,⟨Z3498,Z7514,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R Z7826 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R Z4864 u78 78) u120 120),Z1101,Z1101⟩,⟨(R u53 Z1874 53),Z5546,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R Z6928 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4045 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),(R Z5130 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2029,Z5720,Z2029,Z2029⟩,⟨(R u121 Z2936 121),(R Z7192 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4522 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R Z5270 u112 112),Z1473,Z1473⟩,⟨Z2219,(R Z5842 u112 112),Z2219,Z2219⟩,⟨Z3242,(R (R Z7433 u16 16) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z899,(R Z4778 u78 78),Z899,Z899⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5409 u124 124),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2444,(R Z6490 u64 64),Z2444,Z2444⟩,⟨Z3569,Z7634,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R Z4883 u78 78) u112 112),Z1124,Z1124⟩,⟨Z1951,(R Z5567 u112 112),Z1951,Z1951⟩,⟨(R u53 Z2760 53),(R Z7021 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4198,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,Z5159,Z1311,Z1311⟩,⟨(R u57 Z2086 57),(R Z5753 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z7286 u64 64),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4622 u109 109) u112 112),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1501 32),(R Z5315 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨Z3337,(R (R Z7452 u16 16) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4796 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1739,(R (R Z5447 u91 91) u112 112),Z1739,Z1739⟩,⟨Z2576,(R Z6614 u46 46),Z2576,Z2576⟩,⟨Z3616,(R (R Z7684 u46 46) u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3864,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,Z5061,Z1164,Z1164⟩,⟨Z1973,(R Z5664 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z7076 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5183 u120 120),Z1338,Z1338⟩,⟨(R Z2159 u46 46),(R Z5775 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3039 121),Z7340,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4695 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1555 32),(R Z5355 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2290 u112 112),(R Z6233 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3415,(R Z7476 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z999 68),(R Z4817 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1797,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1797,Z1797⟩,⟨Z2661,Z6702,Z2661,Z2661⟩,⟨Z3682,(R Z7711 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,Z7770,(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R Z5524 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6821,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4008 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1200 32),(R (R Z5095 u91 91) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2014,(R Z5694 u120 120),Z2014,Z2014⟩,⟨(R u57 Z2919 57),Z7139,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z523,Z4398,Z523,Z523⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5231 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2187,(R (R Z5818 u109 109) u112 112),Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z7412 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4764 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5393 u109 109) u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2409,(R (R Z6346 u16 16) u64 64),Z2409,Z2409⟩,⟨Z3528,Z7528,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,Z7835,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R (R Z4869 u78 78) u112 112),Z1105,Z1105⟩,⟨(R u53 Z1891 53),(R Z5551 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),(R Z6937 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,⟨(R u121 Z1271 121),Z5138,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2038,(R (R Z5728 u109 109) u120 120),Z2038,Z2038⟩,⟨(R u121 Z2943 121),(R Z7197 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4542 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1478,Z5280,Z1478,Z1478⟩,⟨Z2223,(R (R Z5849 u112 112) u120 120),Z2223,Z2223⟩,⟨Z3246,(R Z7438 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z911,(R Z4783 u78 78),Z911,Z911⟩,⟨(R u1 Z1666 1),(R Z5419 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6513,Z2459,Z2459⟩,⟨Z3575,Z7640,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R Z4888 u78 78) u112 112),Z1128,Z1128⟩,⟨Z1957,(R Z5573 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2786 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z384,(R Z4222 u109 109),Z384,Z384⟩,⟨Z1319,(R (R Z5168 u109 109) u120 120),Z1319,Z1319⟩,⟨(R u121 Z2112 121),(R Z5758 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3000 57),(R Z7295 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4638 u109 109) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1508,(R (R Z5319 u91 91) u109 109),Z1508,Z1508⟩,⟨Z2242,Z6126,Z2242,Z2242⟩,⟨Z3352,(R Z7458 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4803 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1749,(R (R Z5457 u91 91) u112 112),Z1749,Z1749⟩,⟨Z2602,Z6646,Z2602,Z2602⟩,⟨Z3633,Z7692,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R Z5066 u112 112),Z1169,Z1169⟩,⟨Z1977,(R Z5669 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R Z7080 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z456,Z4310,Z456,Z456⟩,⟨Z1346,Z5198,Z1346,Z1346⟩,⟨Z2166,(R Z5780 u124 124),Z2166,Z2166⟩,⟨Z3068,Z7364,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4711 u120 120) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5366 u112 112),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6286,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3451,(R Z7480 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4821 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R (R Z5487 u91 91) u109 109),Z1805,Z1805⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3691,Z7724,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37632 ok37632)
